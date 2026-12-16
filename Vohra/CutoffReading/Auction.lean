module

public import Vohra.CutoffReading.Reading
public import Vohra.Budget.Participation

@[expose] public section

/-! Page 135 permits charging by own report even after a loss.  The
auction here ranks bids 3 and 4 equally, then 2, and never sells to 1.
For the converse we allow arbitrary feasible allocations and payments,
including different treatment of the two bidders. -/

namespace Vohra.CutoffReading
open Finset Optimal Border Budget IC
noncomputable section

def allocation : Rule Bool T := sale Bool (score f value (1/20) 2)
def payment : Rule Bool T := collect Bool value q

private theorem law : Common prior f := fun _ => rfl

private theorem chances_eq : prior.interim allocation = fun _ => q := by
  rw [allocation, repaired.2]
  funext i t
  change chances prior ![-1/9, 1, 5/2, 5/2] i t = q t
  fin_cases t
  · exact (none_below prior i (by norm_num : (![-1/9, 1, 5/2, 5/2] : T → ℝ) 0 < 0))
  all_goals
    rw [block_chance law _ _ (by norm_num), outside_eq regular.2.1, outside_eq regular.2.1]
    norm_num [above, atLeast, block, sum_filter, Fin.sum_univ_four, f, q]

/-- With two independent bidders drawing values 1 through 4 with probabilities 9, 5, 4 and 2
divided by 20 and a hard budget of 79/40, sharing one item among bids of 3 or 4 and otherwise
among bids of 2 with charges fixed by own report maximizes revenue at 44/25 under Bayesian
truthfulness and nonnegative interim payoffs. -/
theorem actual_auction :
    Anonymous allocation ∧ prior.interim allocation = (fun _ => q) ∧
    Maximizes prior value budget allocation payment ∧ prior.expected payment = 44/25 := by
  have opt : Solves (Fintype.card Bool) f value budget q := by
    rw [Fintype.card_bool]
    exact (unique q).mpr rfl
  have cap : 0 ≤ budget := by norm_num [budget]
  have adm : Admissible prior value budget allocation payment := by
    refine ⟨award_feasible _, ?_, ?_, fun _ _ => opt.1.cap _⟩
    · intro i
      rw [payment, collect_interim, chances_eq]
      exact price_IC values_strict opt.1.mono
    · intro i
      rw [payment, collect_interim, chances_eq]
      exact price_IR values_strict opt.1.relaxed.1
  refine ⟨anonymous_sale _, chances_eq, ⟨adm, ?_⟩, ?_⟩
  · intro x p h
    obtain ⟨a, ha, bound⟩ := reduce law values_strict values_positive cap h
    rw [payment, expected_collect law]
    exact bound.trans (mul_le_mul_of_nonneg_left (opt.2 _ ha) (Nat.cast_nonneg _))
  · rw [payment, expected_collect law, menu.2.2.2.2.2]
    norm_num

-- The envelope may exceed the cap on a fixed allocation.  If its top
-- charge is too high, the lost revenue on value 4 alone costs 1/10 per
-- unit, whereas the supporting multiplier credits only 1/20 per unit.
private theorem mean_unique {a z : T → ℝ} (rel : Relaxed 2 f a) (mono : Monotone a)
    (upper : ∀ t, z t ≤ price value a t) (cap : z 3 ≤ budget)
    (earned : 22/25 ≤ ∑ t, f t * z t) :
    a = q ∧ z = price value q := by
  have bound : (∑ t, f t * z t) + (price value a 3 - z 3)/10 ≤ payoff f (virtual f value) a := by
    rw [payoff, ← virtual_identity regular.1]
    norm_num [Fin.sum_univ_four, f]
    linarith [upper 0, upper 1, upper 2]
  have best := ((support_iff (1/20)).mpr (by norm_num)).best a rel mono
  have top : ∀ i : T, i ≤ 3 := by decide
  rw [adjusted, adjusted, bill_eq _ _ top, bill_eq _ _ top, menu.1, menu.2.2.2.2.2] at best
  have good : price value a 3 ≤ budget := by
    norm_num at best
    linarith
  have opt : Solves 2 f value budget a := by
    refine ⟨⟨rel, mono, (bill_iff values_positive values_strict mono).mp ?_⟩, ?_⟩
    · rwa [bill_eq _ _ top]
    · intro y hy
      apply (((unique q).mpr rfl).2 y hy).trans
      rw [menu.2.2.2.2.2]
      linarith [upper 3]
  have eq := (unique a).mp opt
  subst a
  have upper' (t : T) (_ : t ∈ univ) : f t * z t ≤ f t * price value q t :=
    mul_le_mul_of_nonneg_left (upper t) (regular.1 t).le
  have same : ∑ t, f t * z t = ∑ t, f t * price value q t := by
    apply le_antisymm (sum_le_sum upper')
    rw [virtual_identity regular.1]
    exact menu.2.2.2.2.2.trans_le earned
  exact ⟨rfl, funext fun t => mul_left_cancel₀ (regular.1 t).ne'
    ((sum_eq_sum_iff_of_le upper').mp same t (mem_univ t))⟩

variable {x p : Rule Bool T}

/-- With two independent bidders drawing values 1 through 4 with probabilities 9, 5, 4 and 2
divided by 20 and hard budget 79/40, every revenue-maximizing one-item auction under Bayesian
truthfulness and interim participation has the same winning chances and charges averaged across
bidders at each report, even when the bidders are treated differently. -/
theorem optimal_means (h : Maximizes prior value budget x p) :
    mean (prior.interim x) = q ∧ mean (prior.interim p) = price value q := by
  have same : ∀ i, prior.mass i = f := law
  have cuts := independent_iff.mp
    (show Reduced prior (prior.interim x) from ⟨x, h.1.feasible, rfl⟩)
  have mono := (bic_monotone (fun _ : Bool => values_strict (m := 4))).mp
    (show ∃ z, BIC prior (fun _ => value) x z from ⟨p, h.1.truthful⟩)
  apply mean_unique
  · refine ⟨fun t => div_nonneg (sum_nonneg fun i _ => cuts.1 i t) (Nat.cast_nonneg _), ?_⟩
    intro t
    rw [← Fintype.card_bool, mass_mean]
    simpa only [same, prod_const, card_univ] using cuts.2 (fun _ => tail t)
  · intro s t st
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => mono i st) (Nat.cast_nonneg _)
  · intro t
    rw [price_mean]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
      charge_upper (h.1.truthful i) (h.1.voluntary i) t) (Nat.cast_nonneg _)
  · norm_num [mean, Fintype.sum_bool]
    linarith [h.1.budget.interim prior true 3, h.1.budget.interim prior false 3]
  · have earned := h.2 _ _ actual_auction.2.2.1.1
    rw [actual_auction.2.2.2, prior.expected_eq] at earned
    simp only [same] at earned
    change _ ≤ ∑ i, mass f (prior.interim p i) univ at earned
    rw [← mass_mean, Fintype.card_bool] at earned
    norm_num [mass] at earned
    linarith

private theorem pair {a : Bool → T → ℝ} {w : T → ℝ} (eq : mean a = w) (i : Bool) (t : T) :
    a i t + a (!i) t = 2 * w t := by
  have e := congrFun eq t
  norm_num [mean, Fintype.sum_bool] at e
  cases i <;> norm_num <;> linarith

-- Use the Border cut for reports of at least 2 by this bidder and at
-- least 3 by the other.  All supply for the common upper pool is taken.
private theorem middle_bound (h : Maximizes prior value budget x p) (i : Bool) :
    prior.interim x i 1 ≤ 7/10 := by
  have same : ∀ i, prior.mass i = f := law
  have cut := (independent_iff.mp
    (show Reduced prior (prior.interim x) from ⟨x, h.1.feasible, rfl⟩)).2
    (fun j => if j = i then tail 1 else tail 2)
  simp only [same, Fintype.sum_bool, Fintype.prod_bool, outside_eq regular.2.1] at cut
  have a := pair (optimal_means h).1 true 2
  have b := pair (optimal_means h).1 true 3
  norm_num [q] at a b
  cases i <;>
    norm_num [mass, tail, sum_filter, Fin.sum_univ_four, Fin.le_def, f] at cut <;> linarith

/-- With two independent bidders drawing values 1 through 4 with probabilities 9, 5, 4 and 2
divided by 20 and a hard budget of 79/40, every revenue-maximizing one-item auction under Bayesian
truthfulness and interim participation gives each bidder a positive chance starting at 2 and
charges the full budget on average starting at 3, even with asymmetric treatment. -/
theorem every_optimum (h : Maximizes prior value budget x p) (i : Bool) :
    (9/20 ≤ prior.interim x i 1 ∧ prior.interim x i 1 ≤ 7/10) ∧
    (∀ t, 0 < prior.interim x i t ↔ 1 ≤ t) ∧
    (∀ t, prior.interim p i t = budget ↔ 2 ≤ t) ∧
    (∀ r, r i = 0 → x r i = 0) ∧ (∀ r, 2 ≤ r i → p r i = budget) := by
  obtain ⟨xa, pa⟩ := optimal_means h
  have nn := prior.interim_nonneg h.1.feasible.1
  have mono := (h.1.truthful i).monotone (linear_dd values_strict)
  have zero : prior.interim x i 0 = 0 := by
    have eq := pair xa i 0
    norm_num [q] at eq
    linarith [nn i 0, nn (!i) 0]
  have lower : 9/20 ≤ prior.interim x i 1 := by
    have eq := pair xa i 1
    norm_num [q] at eq
    linarith [middle_bound h (!i)]
  have high (t : T) (ht : 2 ≤ t) : prior.interim p i t = budget := by
    have eq := pair pa i t
    have charge : price value q t = budget := by
      rw [menu.1]
      fin_cases t <;> norm_num [Fin.le_def] at ht <;> rfl
    rw [charge] at eq
    linarith [h.1.budget.interim prior i t, h.1.budget.interim prior (!i) t]
  refine ⟨⟨lower, middle_bound h i⟩, ?_, ?_, ?_, ?_⟩
  · intro t
    constructor
    · intro pos
      by_contra! lt
      have e : t = 0 := (show ∀ j : T, j < 1 → j = 0 by decide) t lt
      exact pos.ne' (e ▸ zero)
    · intro le
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 9/20) (lower.trans (mono le))
  · intro t
    refine ⟨fun eq => ?_, high t⟩
    by_contra! lt
    have le : t ≤ 1 := (show ∀ j : T, j < 2 → j ≤ 1 by decide) t lt
    have small := h.1.voluntary i 1
    norm_num [table, linear, value] at small
    have cmp := payments_mono values_positive mono (h.1.truthful i) le
    unfold budget at eq
    linarith [middle_bound h i]
  · intro r hr
    have cmp : prior.prob r * offers x i r (r i) ≤ prior.interim x i (r i) :=
      single_le_sum (f := fun s => prior.prob s * offers x i s (r i))
        (fun s _ => mul_nonneg (prior.prob_pos s).le (h.1.feasible.1 _ _)) (mem_univ r)
    rw [offers, Function.update_eq_self, hr, zero] at cmp
    exact le_antisymm (nonpos_of_mul_nonpos_right cmp (prior.prob_pos r)) (h.1.feasible.1 r i)
  · exact fun r hr => h.1.budget.at_cap i (high (r i) hr) r rfl

end
end Vohra.CutoffReading
