module

public import Vohra.Budget.Diagnostics

@[expose] public section

/-! Why the distinction between interim and ex-post participation on
page 135 matters even for the actual optimum in a small regular example. -/

namespace Vohra.Budget
open Finset Optimal Border IC
noncomputable section

section
variable {T I : Type} [Fintype I] [DecidableEq I] [Fintype T]
  {F : Prior I T} {v : T → ℝ} {x p : Rule I T} {b : ℝ} {t : T}

theorem HardBudget.at_cap (cap : HardBudget b p) (i : I) (bind : F.interim p i t = b)
    (r : I → T) (h : r i = t) : p r i = b := by
  have eq : ∑ s, F.prob s * offers p i s t = ∑ s, F.prob s * b := by
    rw [← sum_mul, F.prob_sum, one_mul]
    exact bind
  have e := (sum_eq_sum_iff_of_le (fun s (_ : s ∈ univ) =>
    mul_le_mul_of_nonneg_left (cap (Function.update s i t) i) (F.prob_pos s).le)).mp eq r
      (mem_univ r)
  apply mul_left_cancel₀ (F.prob_pos r).ne'
  simpa only [offers, ← h, Function.update_eq_self] using e

/-- When finitely many bidders independently draw from a finite set of types with full support and
each pays the common cap on average at the same nonnegative value, no one-item auction respecting
that cap at every profile can guarantee everyone nonnegative value won minus payment at every
profile if their combined budgets exceed that value. -/
theorem ex_post_impossible (cap : HardBudget b p) (bind : ∀ i, F.interim p i t = b)
    (val : 0 ≤ v t) (expensive : v t < (Fintype.card I : ℝ) * b) (hx : Feasible x) :
    ¬ExPostIR (fun _ => v) x p := by
  intro ir
  let r : I → T := fun _ => t
  have hi (i : I) : b ≤ v t * x r i := by
    have e := ir i r (r i)
    simp only [table, linear, offers, Function.update_eq_self, cap.at_cap i (bind i) r rfl] at e
    exact sub_nonneg.mp e
  have le : (Fintype.card I : ℝ) * b ≤ v t * ∑ i, x r i := by
    simpa only [sum_const, nsmul_eq_mul, card_univ, ← mul_sum] using
      sum_le_sum (s := univ) (fun i _ => hi i)
  exact expensive.not_ge (le.trans (mul_le_of_le_one_right val (hx.2 r)))

end

namespace Three

def prior : Prior Bool T := ⟨fun _ => f, fun _ => positive, fun _ => total⟩

/-- For two bidders independently drawing values 1, 2 and 3 with probabilities 2/5, 7/20 and 1/4 and
a hard budget of 13/10 each, an anonymous one-item auction earns the maximum 41/25 under Bayesian
truthfulness and nonnegative interim payoffs, yet no budget-feasible auction charging each bidder
13/10 on average at value 2 can guarantee nonnegative payoffs at every profile. -/
theorem actual_auction :
    (∃ x : Rule Bool T, Anonymous x ∧ prior.interim x = (fun _ => lower (13/10)) ∧
      Maximizes prior v (13/10) x (collect Bool v (lower (13/10))) ∧
      prior.expected (collect Bool v (lower (13/10))) = 41/25 ∧
      (∀ i, prior.interim (collect Bool v (lower (13/10))) i 1 = 13/10)) ∧
    ∀ x p : Rule Bool T, Feasible x → HardBudget (13/10) p →
      (∀ i, prior.interim p i 1 = 13/10) → ¬ExPostIR (fun _ => v) x p := by
  have law : Common prior f := fun _ => rfl
  have opt : Solves (Fintype.card Bool) f v (13/10) (lower (13/10)) := by
    rw [Fintype.card_bool]
    exact (lower_unique (by norm_num) (by norm_num) _).mpr rfl
  obtain ⟨x, anon, eq, best, earned⟩ := optimal_auction law inc pos (by norm_num) opt
  refine ⟨⟨x, anon, eq, best, ?_, ?_⟩, ?_⟩
  · rw [earned, revenue]
    norm_num [lower]
  · intro i
    rw [collect_interim, (charges _).2.1]
    norm_num [lower]
  · exact fun _ _ h cap bind => ex_post_impossible cap bind (pos 1).le (by norm_num [v]) h

/-- With one bidder of values 1, 2, 3, giving only the highest report the object for a charge of 2 is truthful, voluntary and within budget 2, yet the normalized price on that fixed allocation is 3. -/
theorem fixed_rule_fails :
    let a : T → ℝ := ![0, 0, 1]
    let p : T → ℝ := ![0, 0, 2]
    Honest (table (linear v) a) p ∧ IR (table (linear v) a) p ∧
      (∀ t, p t ≤ 2) ∧ price v a 2 = 3 ∧ ¬(∀ t, price v a t ≤ 2) := by
  intro a p
  have top : price v a 2 = 3 := by rw [(charges _).2.2]; norm_num [a]
  refine ⟨?_, ?_, ?_, top, fun cap => by linarith [cap 2]⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [table, linear, v, p, a]
  · intro i
    fin_cases i <;> norm_num [table, linear, v, p, a]
  · intro i
    fin_cases i <;> norm_num [p]

end Three
end
end Vohra.Budget
