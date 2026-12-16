module

public import Vohra.LotteryValues.Interim
public import Vohra.Border.Optimal

@[expose] public section

namespace Vohra.LotteryValues.Program
open Optimal IC Finset LotteryValues Border
noncomputable section

/-- For finitely many ordered types with fixed expected values, a lowest dummy with zero own value
and price, and nonnegative weights positive on real types, unrestricted prices maximizing revenue
under both neighbor checks for expected value minus price make each higher type indifferent to
reporting one step lower, including the step to the dummy (OPT1, 6.2.4). -/
theorem opt1_binding {T : Type} [Fintype T] [LinearOrder T]
    {U : Table T ℝ} {p f : T → ℝ} {b : T} (bottom : ∀ s, b ≤ s)
    (dummy : U b b = 0) (zero : p b = 0) (ok : Adjacent U p)
    (nn : ∀ t, 0 ≤ f t) (positive : ∀ t, b < t → 0 < f t)
    (opt : ∀ z, z b = 0 → Adjacent U z → ∑ t, f t * z t ≤ ∑ t, f t * p t) :
    ∀ t, p (nextType t) - p t = U (nextType t) (nextType t) - U (nextType t) t := by
  have base : prices U b = 0 := (prices_bottom U bottom).trans dummy
  have ub (t : T) : p t ≤ prices U t := by
    have h := price_gap_mono (fun s => (ok s).1) (bottom t)
    dsimp only at h
    linarith
  have eq : p = prices U := by
    funext t
    rcases (bottom t).eq_or_lt with rfl | lt
    · exact zero.trans base.symm
    apply (ub t).eq_or_lt.resolve_right
    intro low
    have h := opt _ base (prices_adjacent ok)
    apply (not_lt.mpr h)
    exact sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (ub s) (nn s))
      ⟨t,mem_univ _,mul_lt_mul_of_pos_left low (positive t lt)⟩
  rw [eq]
  exact prices_step U

/-- A single nonnegative variable with weight and objective coefficient 1 and tail bound −1 has
nonincreasing bounds and nondecreasing return per unit of weight but no feasible value under the
three printed hypotheses of Theorem 6.2.7. -/
theorem three_hypotheses :
    ∃ a b c : Fin 1 → ℝ, Antitone b ∧ (∀ t, 0 < a t) ∧
      Monotone (fun t => c t / a t) ∧ (∀ t, 0 < c t) ∧ ¬∃ x, Chain a b x :=
  ⟨fun _ => 1, fun _ => -1, fun _ => 1, antitone_const, fun _ => zero_lt_one,
   monotone_const, fun _ => zero_lt_one, negative_capacity⟩

end
end Vohra.LotteryValues.Program
