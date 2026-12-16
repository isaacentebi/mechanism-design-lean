module

public import Vohra.BudgetLimit.Program
public import Vohra.PoolFeasible.All
public import Vohra.BudgetBridge.All

@[expose] public section

/-! Section 6.3.1, pp. 139–140. A direct proof of the conjectured
allocation in the regular case, without an infinite-dimensional
duality theorem. Rivals need not have the same cutoffs. -/

namespace Vohra.BudgetLimit
open MeasureTheory Set
noncomputable section

variable {F : Law} {r c b u : ℝ} {n : ℕ} {A : ℝ → ℝ}

/-- For at least one bidder and a positive continuous nonincreasing
density with strictly increasing virtual values on the unit interval,
any cutoffs meeting the reserve and budget equations give a feasible
allocation maximizing virtual revenue less bottom utility among all
nonnegative monotone schedules satisfying the tail and net budget bounds. -/
theorem optimal (h : Regular F) (hn : 0 < n) (cut : Cutoffs F n b r c) :
    Feasible F n b (chance F n r c) ∧
    ∀ B u, 0 ≤ u → Feasible F n (b + u) B →
      revenue F B - u ≤ revenue F (chance F n r c) := by
  obtain ⟨feas,price_eq,tight⟩ := PoolFeasible.candidate h hn cut
  exact ⟨feas, fun _ _ hu alt => bound h hn cut feas.mono price_eq tight hu alt⟩

/-- Under the regular density assumptions with positive bidder count,
any cutoffs meeting the reserve and binding budget equations solve the
printed LR program, including comparisons with every other cutoff pair. -/
theorem solves_LR (h : Regular F) (hn : 0 < n) (cut : Cutoffs F n b r c)
    (bind : price F n r c = b) :
    LR F n b r c (chance F n r c) ∧
    ∀ r' c' B, LR F n b r' c' B →
      objective F r' c' B ≤ objective F r c (chance F n r c) := by
  obtain ⟨feas,compare⟩ := optimal h hn cut
  have candidate : LR F n b r c (chance F n r c) := by
    refine ⟨cut.low,cut.le,cut.high,feas.mono,feas.nn,?_,?_,?_,?_⟩
    · intro t ht
      rw [chance, ite_eq_left ht.2]
    · intro t ht
      simp only [chance, ite_eq_right (not_lt.mpr (cut.le.trans ht.1)),
        ite_eq_right (not_lt.mpr ht.1), ite_eq_right (not_lt.mpr cut.le), lt_self_iff_false,
        ite_false]
    · have eq : (Ioo r c).EqOn (chance F n r c) (fun t => F.cdf t ^ (n-1)) := by
        intro t ht
        rw [chance, ite_eq_right (not_lt.mpr ht.1.le), ite_eq_left ht.2]
      rw [intervalIntegral.integral_congr_Ioo_of_le cut.le eq]
      simpa only [chance, ite_eq_right (not_lt.mpr cut.le), lt_self_iff_false, ite_false, price]
        using bind
    · exact fun _ ht => feas.tails _ (Icc_subset_Icc cut.low le_rfl ht)
  refine ⟨candidate,fun r' c' B rival => ?_⟩
  rw [← rival.revenue_eq h, ← candidate.revenue_eq h]
  simpa only [sub_zero] using compare B 0 le_rfl (by rw [add_zero]; exact rival.feasible)

/-- The corrected rule (6.30) solves LR for every positive bidder count
and every budget from zero to the unbudgeted top charge when the density
on [0,1] is continuous, positive and nonincreasing and virtual values
strictly increase. -/
theorem conjecture (h : Regular F) (hn : 0 < n) (hb : 0 ≤ b)
    (hu : b ≤ price F n (CutoffExistence.reserve h 1) 1) :
    ∃ r c, Cutoffs F n b r c ∧ LR F n b r c (chance F n r c) ∧
      ∀ r' c' B, LR F n b r' c' B →
        objective F r' c' B ≤ objective F r c (chance F n r c) := by
  obtain ⟨r,c,cut,bind⟩ := CutoffExistence.binding_cutoffs h hn hb hu
  exact ⟨r,c,cut,solves_LR h hn cut bind⟩

open Vohra.Optimal Vohra.Continuous

/-- For nonempty finite i.i.d. risk-neutral bidders with linear private
values, regular density on [0,1], one item and quasilinear payoffs, no
feasible Bayesian truthful interim-voluntary auction with integrable
charges under the same hard budget earns more than the proposed revenue,
including asymmetric rivals and subsidies. -/
theorem auction_bound {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (h : Regular F) (cut : Cutoffs F (Fintype.card I) b r c)
    {x p : Rule I ℝ} (hx : Continuous.Feasible 0 1 x)
    (hp : IntegrablePayments (fun _ => F) p) (hic : BIC (fun _ => F) x p)
    (hir : InterimIR (fun _ => F) x p) (cap : ∀ t, InBox 0 1 t → ∀ i, p t i ≤ b) :
    expected (fun _ : I => F) p ≤
      (Fintype.card I : ℝ) * revenue F (chance F (Fintype.card I) r c) := by
  obtain ⟨B,u,hu,feas,eq⟩ := BudgetBridge.reduce h hx hp hic hir cap
  rw [eq]
  exact mul_le_mul_of_nonneg_left ((optimal h Fintype.card_pos cut).2 B u hu feas)
    (Nat.cast_nonneg _)

end
end Vohra.BudgetLimit
