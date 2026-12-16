module

public import Vohra.FiniteBargain.Grid

@[expose] public section

/-! On the uniform grid, the sum of the signed virtual scores at index i
is 4i + 3 - 3m. Both interim probabilities for strict trade are i/m.
The sign of the resulting quadratic sum changes after five types. -/

namespace Vohra.FiniteBargain.Grid
open Exchange Optimal Finset
noncomputable section

private theorem score_sum (m : ℕ) (u : ℝ) :
    ∑ i : Fin m, (4 * (i.val : ℝ) + u) * i.val =
      (m : ℝ) * (m - 1 : ℝ) * (8 * m - 4 + 3*u) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring

variable (m : ℕ) [NeZero m]

/-- On independent uniform costs and values from 1 through m, maximal efficient revenue under Bayesian truth and interim participation is (m−1)(5−m)/(6m). -/
theorem strict_net :
    efficientRevenue (uniform m) (uniform m) (cost m) (value m) =
      ((m : ℝ) - 1) * (5 - m) / (6 * m) := by
  change net (uniform m) (uniform m) (cost m) (value m) (strict m) = _
  rw [net,(strict_probabilities m).1,(strict_probabilities m).2,virtualGain,surplus,
    ← sum_add_distrib]
  calc
    _ = ∑ i : Fin m, (4 * (i.val : ℝ) + (3 - 3 * m)) * i.val / (m : ℝ)^2 := by
      apply sum_congr rfl
      intro i _
      rw [(virtual_scores m i).1,(virtual_scores m i).2]
      simp only [uniform,cost,value]
      ring
    _ = _ := by
      rw [← sum_div,score_sum]
      have hm := (size_pos m).ne'
      field_simp
      ring

/-- Under independent uniform costs and values from 1 through m, the optimal efficient expected broker revenue is attained, even when other mechanisms may randomize on ties. -/
theorem maximum :
    IsGreatest {r : ℝ | ∃ x p q, Efficient (cost m) (value m) x ∧
      Bayesian (uniform m) (uniform m) (cost m) (value m) x x p q ∧
      Participation (uniform m) (uniform m) (cost m) (value m) x x p q ∧
      r = revenue (uniform m) (uniform m) p q}
      (((m : ℝ) - 1) * (5 - m) / (6 * m)) := by
  rw [← strict_net]
  exact efficient_maximum _ _ (cost_order m) (value_order m)

/-- The greatest efficient expected revenue on the common uniform grid is nonnegative exactly up to five types on each side. -/
theorem nonnegative_iff :
    0 ≤ efficientRevenue (uniform m) (uniform m) (cost m) (value m) ↔ m ≤ 5 := by
  rw [strict_net]
  have hm := size_pos m
  have pos : 0 < 6 * (m : ℝ) := by positivity
  rw [le_div_iff₀ pos,zero_mul]
  constructor
  · intro h
    by_contra! gt
    have big : (5 : ℝ) < m := by exact_mod_cast gt
    exact h.not_gt (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  intro h
  have lo : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hi : (m : ℝ) ≤ 5 := by exact_mod_cast h
  exact mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)

/-- On independent uniform costs and values from 1 through m, some efficient Bayesian truthful interim-voluntary rule avoids expected subsidy exactly when m is at most five. -/
theorem funding_iff :
    (∃ x, Efficient (cost m) (value m) x ∧
      Funded (uniform m) (uniform m) (cost m) (value m) x) ↔ m ≤ 5 :=
  (efficient_funding _ _ (cost_order m) (value_order m)).trans (nonnegative_iff m)

/-- On independent uniform costs and values from 1 through m, efficient Bayesian truthful interim-voluntary trade can balance the budget in every state exactly when m is at most five. -/
theorem balance_iff :
    (∃ x, Efficient (cost m) (value m) x ∧
      Balanced (uniform m) (uniform m) (cost m) (value m) x) ↔ m ≤ 5 :=
  (efficient_balance _ _ (cost_order m) (value_order m)).trans (nonnegative_iff m)

/-- On independent uniform costs and values from 1 through m with m at least six, any Bayesian truthful interim-voluntary rule with no expected subsidy misses a strict gain with positive probability. -/
theorem missed_trade (h : 6 ≤ m) {x : Sheet (Fin m) (Fin m)}
    (hx : Funded (uniform m) (uniform m) (cost m) (value m) x) :
    ∃ s b, cost m s < value m b ∧ 0 < (uniform m).mass s * (uniform m).mass b * (1 - x s b) := by
  have loss : efficientRevenue (uniform m) (uniform m) (cost m) (value m) < 0 :=
    lt_of_not_ge (fun ge => by have := (nonnegative_iff m).mp ge; omega)
  obtain ⟨s,b,hg,miss⟩ := misses_gain _ _ (cost_order m) (value_order m) loss hx
  exact ⟨s,b,hg,mul_pos (mul_pos ((uniform m).pos _) ((uniform m).pos _)) (sub_pos.mpr miss)⟩

end
end Vohra.FiniteBargain.Grid
