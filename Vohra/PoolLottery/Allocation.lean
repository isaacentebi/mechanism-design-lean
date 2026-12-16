module

public import Vohra.BudgetLimit.Basic
public import Vohra.Continuous.Auction
public import Vohra.Border.Score

@[expose] public section

/-! Section 6.3.1, equation (6.30). Cap every bid at the pooling cutoff
and subtract the reserve before splitting the highest nonnegative score. -/

namespace Vohra.BudgetLimit.PoolLottery
open Set Function
open Vohra.Optimal (Rule offers share winners mem_winners)
noncomputable section

def allocation (I : Type) [Fintype I] [DecidableEq I] (r c : ℝ) : Rule I ℝ :=
  Border.sale I (fun t => min t c - r)

variable {I : Type} [Fintype I] [DecidableEq I] {r c t : ℝ}

/-- For any finite set of bidders and real cutoffs, capping bids at the pooling cutoff and sharing
equally among the highest capped bids that meet the reserve defines a measurable anonymous lottery
assigning at most one item at every bid profile in [0,1]. -/
theorem allocation_feasible (I : Type) [Fintype I] [DecidableEq I] (r c : ℝ) :
    Continuous.Feasible 0 1 (allocation I r c) ∧ Border.Anonymous (allocation I r c) := by
  refine ⟨Continuous.share_feasible (s := fun z i => min (z i) c - r) ?_,
    Border.anonymous_sale (I := I) (fun t : ℝ => min t c - r)⟩
  exact fun i => ((measurable_pi_apply i).min measurable_const).sub measurable_const

/-- At every finite bid profile, a bid strictly below the reserve gets nothing. -/
theorem below_reserve (z : I → ℝ) (i : I) (h : z i < r) : allocation I r c z i = 0 := by
  have hn : i ∉ winners (fun j => min (z j) c - r) := fun hi =>
    (sub_neg.mpr ((min_le_left (z i) c).trans_lt h)).not_ge (mem_winners.mp hi).1
  exact ite_eq_right hn

omit [DecidableEq I] in
private theorem top_winners (le : r ≤ c) (z : I → ℝ) (hit : ∃ k, c ≤ z k) :
    winners (fun j => min (z j) c - r) = Finset.univ.filter (fun j => c ≤ z j) := by
  obtain ⟨k,hk⟩ := hit
  ext i
  simp only [mem_winners, Finset.mem_filter, Finset.mem_univ, true_and, sub_nonneg,
    sub_le_sub_iff_right]
  constructor
  · intro h
    exact (min_eq_right hk).symm.trans_le ((h.2 k).trans (min_le_left _ _))
  intro hi
  rw [min_eq_right hi]
  exact ⟨le, fun _ => min_le_right _ _⟩

/-- With ordered cutoffs and at least one bid at or above the upper cutoff, exactly those
bidders share the object equally. -/
theorem allocation_top (le : r ≤ c) (z : I → ℝ) (hit : ∃ k, c ≤ z k) (i : I) :
    allocation I r c z i =
      if c ≤ z i then 1 / ((Finset.univ.filter fun k => c ≤ z k).card : ℝ) else 0 := by
  simp only [allocation, Border.sale, Optimal.award, share, top_winners le z hit,
    Finset.mem_filter, Finset.mem_univ, true_and]

/-- At any finite profile with ordered cutoffs, bidders in the pool receive a total share of
one if any bid reaches the upper cutoff and zero otherwise. -/
theorem pool_filled (le : r ≤ c) (z : I → ℝ) :
    ∑ i, (Ici c).indicator (1 : ℝ → ℝ) (z i) * allocation I r c z i =
      (univ.pi (fun _ : I => Iio c))ᶜ.indicator (1 : (I → ℝ) → ℝ) z := by
  by_cases hit : ∃ k, c ≤ z k
  · obtain ⟨k,hk⟩ := hit
    have hm : z ∉ univ.pi (fun _ : I => Iio c) :=
      fun h => hk.not_gt (mem_univ_pi.mp h k)
    have hn : (winners (fun j => min (z j) c - r)).Nonempty := by
      rw [top_winners le z ⟨k,hk⟩]
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    rw [indicator_of_mem (mem_compl hm), Pi.one_apply, ← Optimal.share_sum _ hn]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : c ≤ z i
    · rw [indicator_of_mem (mem_Ici.mpr hi), Pi.one_apply, one_mul]
      rfl
    simp only [share, top_winners le z ⟨k,hk⟩, Finset.mem_filter, hi, and_false,
      ↓reduceIte, indicator_of_notMem (show z i ∉ Ici c from hi), zero_mul]
  push Not at hit
  rw [indicator_of_notMem (notMem_compl_iff.mpr (mem_univ_pi.mpr hit))]
  exact Finset.sum_eq_zero fun i _ => by
    rw [indicator_of_notMem (show z i ∉ Ici c from (hit i).not_ge), zero_mul]

/-- At a finite profile whose highest bid meets the reserve and is strictly below the upper
cutoff, exactly the highest bidders share the object equally. -/
theorem allocation_middle (z : I → ℝ) (k : I) (maximal : ∀ j, z j ≤ z k)
    (low : r ≤ z k) (high : z k < c) (i : I) :
    allocation I r c z i =
      if z i = z k then 1 / ((Finset.univ.filter fun j => z j = z k).card : ℝ) else 0 := by
  have hw : winners (fun j => min (z j) c - r) = Finset.univ.filter (fun j => z j = z k) := by
    ext j
    simp only [mem_winners, Finset.mem_filter, Finset.mem_univ, true_and, sub_nonneg,
      sub_le_sub_iff_right, fun j => min_eq_left ((maximal j).trans high.le)]
    exact ⟨fun h => le_antisymm (maximal j) (h.2 k), fun h => h.symm ▸ ⟨low, maximal⟩⟩
  simp only [allocation, Border.sale, Optimal.award, share, hw, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- A bid at least as high as the reserve and no higher than the pooling cutoff wins outright
if every rival bids strictly less. -/
theorem wins_alone (i : I) (z : I → ℝ) (low : r ≤ t) (high : t ≤ c)
    (others : ∀ j, j ≠ i → z j < t) : offers (allocation I r c) i z t = 1 := by
  let s := fun j => min (update z i t j) c - r
  have self : s i = t - r := by simp [s, min_eq_left high]
  have lt (j : I) (hj : j ≠ i) : s j < s i := by
    rw [self]
    simp only [s, update_of_ne hj]
    exact sub_lt_sub_right ((min_le_left _ _).trans_lt (others j hj)) _
  have hw : winners s = {i} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨mem_winners.mpr ⟨by rw [self]; exact sub_nonneg.mpr low, fun j => ?_⟩, ?_⟩
    · by_cases hj : j = i
      · rw [hj]
      exact (lt j hj).le
    exact fun j hj => Classical.byContradiction fun h => (lt j h).not_ge ((mem_winners.mp hj).2 i)
  change share s i = 1
  simp [share, hw]

/-- A bid strictly below the pooling cutoff loses whenever any rival bids strictly more. -/
theorem loses_to_higher (i : I) (z : I → ℝ) (high : t < c)
    (beat : ∃ j, j ≠ i ∧ t < z j) : offers (allocation I r c) i z t = 0 := by
  obtain ⟨j,hj,h⟩ := beat
  have hn : i ∉ winners (fun k => min (update z i t k) c - r) := by
    intro hi
    have le := (mem_winners.mp hi).2 j
    rw [update_self, update_of_ne hj, min_eq_left high.le, sub_le_sub_iff_right] at le
    exact (lt_min h high).not_ge le
  exact ite_eq_right hn

/-- With rival bids fixed, every bid at or above the pooling cutoff gives the same winning
chance as bidding exactly the cutoff. -/
theorem same_offer_top (i : I) (z : I → ℝ) (high : c ≤ t) :
    offers (allocation I r c) i z t = offers (allocation I r c) i z c := by
  refine Optimal.award_equal (fun _ x => min x c - r) i z (s := t) (t := c) ?_
  simp [min_eq_right high]

end
end Vohra.BudgetLimit.PoolLottery
