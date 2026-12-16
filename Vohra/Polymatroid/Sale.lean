module

public import Vohra.Polymatroid.Corners
public import Vohra.Polymatroid.Efficient
public import Vohra.Polymatroid.Decomposition

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border Optimal
noncomputable section

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [LinearOrder T]
    {F : Prior I T} {f w : T → ℝ}

/-- For finite ordered types and real weights, the Border rank increment at a type is the difference
of the nth powers of cumulative weights through and strictly below it, divided by n, with value zero
for n = 0. -/
theorem marginal_cdf (n : ℕ) (f : T → ℝ) (t : T) :
    marginal (rank n f) t = (cdf f t ^ n - before f t ^ n) / n := by
  have hi : ((tail t).erase t)ᶜ = univ.filter (fun u => u ≤ t) := by
    ext u
    simp only [mem_compl, mem_erase, mem_tail, mem_filter, mem_univ, true_and]
    exact ⟨fun h => le_of_not_gt fun e => h ⟨e.ne', e.le⟩,
      fun h k => k.1 (le_antisymm h k.2)⟩
  have lo : (tail t)ᶜ = univ.filter (fun u => u < t) := by
    ext u
    simp
  rw [marginal, rank, rank, ← sub_div, sub_sub_sub_cancel_left, outside, outside, hi, lo]
  rfl

/-- For nonempty i.i.d. full-support bidders, each mass-weighted winning chance under strictly
increasing priorities is the corresponding rank gain if eligible and zero otherwise. -/
theorem sale_gains (law : Common F f) (i : I) (hw : StrictMono w) :
    scaled f (chances F w i) =
      select (rank (Fintype.card I) f) (univ.filter fun t => 0 ≤ w t) := by
  let : Nonempty I := ⟨i⟩
  funext t
  simp only [scaled, select, mem_filter, mem_univ, true_and]
  split
  · rename_i h
    rw [strict_chance law i hw h, marginal_cdf, mul_comm, ← div_div,
      div_mul_cancel₀ _ (law.positive t).ne']
  · rename_i h
    rw [none_below F i (lt_of_not_ge h), mul_zero]

/-- Break score ties in increasing type order, keeping the nonnegative cutoff. -/
def reserveScore (w : T → ℝ) (t : T) :=
  if 0 ≤ w t then typeScore t else typeScore t - (Fintype.card T + 1 : ℝ)

/-- For arbitrary scores on a finite ordered type set, the modified rank used for the reserve is
nonnegative exactly when the original score is nonnegative. -/
theorem reserve_sign (w : T → ℝ) (t : T) : 0 ≤ reserveScore w t ↔ 0 ≤ w t := by
  have nn : 0 ≤ typeScore t := Nat.cast_nonneg _
  have bound : typeScore t ≤ (Fintype.card T : ℝ) := Nat.cast_le.mpr (card_le_univ _)
  unfold reserveScore
  split <;> constructor <;> intro <;> linarith

/-- For nondecreasing scores on a finite ordered type set, ranking types by their position and
lowering negative-score ranks by one more than the number of types yields strictly increasing
scores. -/
theorem reserve_sorted (hw : Monotone w) : StrictMono (reserveScore w) := by
  intro i j ij
  have lt := typeScore_strict ij
  have le := hw ij.le
  unfold reserveScore
  split_ifs <;> linarith

/-- For n ≥ 1 bidders drawing independently from one finite ordered type distribution with positive
probabilities and common nondecreasing scores, awarding one object at the highest nonnegative score,
favoring higher types then sharing equally and withholding if none qualify, gives a nondecreasing
extreme optimum for expected score whose probability-weighted chances remain an extreme optimum
without monotonicity. -/
theorem regular_greedy (law : Common F f) (i : I) (hw : Monotone w) :
    let n := Fintype.card I
    let a := chances F (reserveScore w) i
    a ∈ (region n f).extremePoints ℝ ∧ scaled f a ∈ (poly (rank n f)).extremePoints ℝ ∧
      (∀ x ∈ poly (rank n f), ∑ t, w t * x t ≤ ∑ t, w t * scaled f a t) ∧
      (∀ b ∈ region n f, payoff f w b ≤ payoff f w a) := by
  let : Nonempty I := ⟨i⟩
  intro n a
  let d := univ.filter (fun t => 0 ≤ w t)
  have eligibility (t : T) : t ∈ d ↔ 0 ≤ w t := by simp [d]
  have up : Upper d := fun j hj k jk => (eligibility _).mpr (((eligibility _).mp hj).trans (hw jk))
  have rankOK := border_rank (fun t => (law.positive t).le) law.normalized n
  have eq : scaled f a = select (rank n f) d := by
    have e : univ.filter (fun t => 0 ≤ reserveScore w t) = d := by
      ext t
      simp [reserve_sign, eligibility]
    exact (sale_gains law i (reserve_sorted hw)).trans (by rw [e])
  have best (x : T → ℝ) (hx : x ∈ poly (rank n f)) :
      ∑ t, w t * x t ≤ ∑ t, w t * scaled f a t := by
    rw [eq]
    refine compare_scores hw hx.1 ?_ ?_
    · intro t h
      exact ite_eq_right (mt (eligibility t).mp h.not_ge)
    · intro r hr
      rw [select_tight rankOK up ((eligibility r).mpr hr.1.le)]
      exact hx.2 _
  refine ⟨(extreme_iff law i).mpr (quasi_chances law i (reserve_sorted hw).monotone),
    eq.symm ▸ select_extreme rankOK up, best, ?_⟩
  intro b hb
  have mem := (scaled_iff law.positive Fintype.card_pos b (n := Fintype.card I)).mpr
    ⟨hb.1.1, (tails_iff (fun j => (law.positive j).le) law.normalized hb.2 n).mpr hb.1.2⟩
  have val (z : T → ℝ) : payoff f w z = ∑ t, w t * scaled f z t := by
    exact sum_congr rfl fun t _ => by unfold scaled; ring
  rw [val, val]
  exact best _ mem

end
end Vohra.Polymatroid
