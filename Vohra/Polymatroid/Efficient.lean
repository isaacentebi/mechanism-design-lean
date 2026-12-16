module

public import Vohra.Polymatroid.Rank

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border Optimal
noncomputable section

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [LinearOrder T]
    {F : Prior I T} {f w : T → ℝ}

def cdf (f : T → ℝ) (t : T) := ∑ u with u ≤ t, f u
def before (f : T → ℝ) (t : T) := ∑ u with u < t, f u

/-- For real weights on finitely many ordered types, the total through a type equals its own weight
plus the total strictly below it. -/
theorem cdf_step (f : T → ℝ) (t : T) : cdf f t = f t + before f t := by
  have eq : univ.filter (fun u => u ≤ t) = insert t (univ.filter (fun u => u < t)) := by
    ext u
    simp [le_iff_eq_or_lt]
  rw [cdf, eq, sum_insert (by simp)]
  rfl

/-- All types are eligible and their priorities increase strictly with type. -/
def typeScore (t : T) : ℝ := (univ.filter (fun u => u ≤ t)).card

/-- On a finite linearly ordered type set, the number of types at or below a given type increases
strictly with that type. -/
theorem typeScore_strict : StrictMono (typeScore (T := T)) := by
  intro t u lt
  apply Nat.cast_lt.mpr
  apply card_lt_card
  have incl : univ.filter (fun i => i ≤ t) ⊆ univ.filter (fun i => i ≤ u) :=
    fun _ h => mem_filter.mpr ⟨mem_univ _, le_trans (mem_filter.mp h).2 lt.le⟩
  exact ⟨incl, fun rev => lt.not_ge (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ _, le_rfl⟩))).2⟩

/-- At every finite profile the efficient lottery gives a highest type the reciprocal of its
multiplicity and every lower type zero. -/
theorem efficient_share (r : I → T) (i : I) :
    sale I typeScore r i =
      if ∀ j, r j ≤ r i then (1 : ℝ) / (univ.filter fun j => r j = r i).card else 0 := by
  let z := typeScore ∘ r
  have win (j : I) : j ∈ winners z ↔ ∀ k, r k ≤ r j := by
    rw [mem_winners]
    exact ⟨fun h k => typeScore_strict.le_iff_le.mp (h.2 k),
      fun h => ⟨Nat.cast_nonneg _, fun k => typeScore_strict.monotone (h k)⟩⟩
  change share z i = _
  rw [share, if_congr (win i) rfl rfl]
  split
  · rename_i hi
    have e : winners z = univ.filter fun j => r j = r i := by
      ext j
      simp only [win, mem_filter, mem_univ, true_and]
      exact ⟨fun h => le_antisymm (hi j) (h i), fun h k => (hi k).trans_eq h.symm⟩
    rw [e]
  · rfl

/-- With i.i.d. full-support bidders and strictly increasing scores, the interim chance at each
eligible type equals the jump in the CDF of the maximum divided by the expected count of that type.
-/
theorem strict_chance (law : Common F f) (i : I) (hw : StrictMono w) {t : T} (pos : 0 ≤ w t) :
    chances F w i t =
      (cdf f t ^ Fintype.card I - before f t ^ Fintype.card I) /
        ((Fintype.card I : ℝ) * f t) := by
  have lo : (atLeast w (w t))ᶜ = univ.filter (fun u => u < t) := by
    ext u
    simp [atLeast, hw.le_iff_le]
  have hi : (above w (w t))ᶜ = univ.filter (fun u => u ≤ t) := by
    ext u
    simp [above, hw.lt_iff_lt]
  have one : block w t = {t} := by
    ext u
    simp [block, hw.injective.eq_iff]
  rw [block_chance law i t pos, outside, outside, lo, hi, one, sum_singleton]
  rfl

/-- For n ≥ 1 bidders drawing independently from one finite ordered type distribution with positive
probabilities, awarding one object anonymously with equal chances among the highest types gives
interim chances that never fall with type and equal the probability that the highest draw equals
that type divided by its expected bidder count (Example 14). -/
theorem example14 (law : Common F f) (i : I) :
    Feasible (sale I (typeScore (T := T))) ∧ Anonymous (sale I (typeScore (T := T))) ∧
    Monotone (chances F typeScore i) ∧
    ∀ t, chances F typeScore i t =
      (cdf f t ^ Fintype.card I - before f t ^ Fintype.card I) /
        ((Fintype.card I : ℝ) * f t) :=
  ⟨award_feasible _, anonymous_sale _, chances_monotone F typeScore_strict.monotone i,
    fun _ => strict_chance law i typeScore_strict (Nat.cast_nonneg _)⟩

/-- With positive i.i.d. masses the efficient interim chance is the average of all products of the
two neighboring CDF powers whose exponents add to one less than the bidder count. -/
theorem example14_geometric (law : Common F f) (i : I) (t : T) :
    chances F typeScore i t =
      (∑ k ∈ range (Fintype.card I), cdf f t ^ k * before f t ^ (Fintype.card I - 1 - k)) /
        (Fintype.card I : ℝ) := by
  let : Nonempty I := ⟨i⟩
  rw [(example14 law i).2.2.2 t, ← geom_sum₂_mul,
    show cdf f t - before f t = f t by rw [cdf_step, add_sub_cancel_right],
    mul_div_mul_right _ _ (law.positive t).ne']

end
end Vohra.Polymatroid
