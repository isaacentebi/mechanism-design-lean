module

public import Vohra.Voluntary.Answer

@[expose] public section

/-! Any real schedule satisfying the incentive inequalities obeys the
bound from every walk. In particular it obeys the exact rational bound
from each recorded Floyd walk. -/

namespace Vohra.Checker
open IC Floyd Network
attribute [local instance] Network.complete
variable {n : ℕ} {U : Input n} {q : Fin n → ℝ} {p : Fin n → ℚ}

theorem real_ir (h : IR U p) : IR (realTable U) (fun i => (p i : ℝ)) := by
  intro i
  simpa [realTable] using (Rat.cast_nonneg (K := ℝ)).mpr (h i)

/-- On a finite rational value table, any truthful real schedule has price differences bounded by the recorded Floyd weights. -/
theorem payment_difference (h : Honest (realTable U) q) (j i : Fin n) :
    q i - q j ≤ ((paths (arc U) j i).weight : ℝ) := by
  obtain ⟨r,_,hr⟩ := valid_paths (arc U) j i
  rw [← real_arc] at hr
  exact ((honest_iff.mp h).bound r).trans_eq hr

/-- A truthful real schedule forces every final diagonal entry of Floyd's matrix to be nonnegative. -/
theorem regular_of_honest (h : Honest (realTable U) q) : Regular (paths (arc U)) := by
  intro i
  exact (Rat.cast_nonneg (K := ℝ)).mp (by simpa using payment_difference h i i)

/-- For finite rational private values and quasilinear payoffs, unrestricted real charges can implement the allocation exactly when the final Floyd diagonal is nonnegative. -/
theorem regular_iff_implementable (U : Input n) :
    Regular (paths (arc U)) ↔ Implementable (realTable U) :=
  ⟨fun h => ⟨_,real_honest (highest_honest U h)⟩,fun ⟨_,h⟩ => regular_of_honest h⟩

/-- The finite checker reports payments exactly when the final Floyd diagonal is nonnegative. -/
theorem regular_iff_payments (U : Input n) :
    Regular (paths (arc U)) ↔ ∃ p, solve U = .payments p := by
  constructor
  · intro h
    have none : (List.finRange n).find? (fun i => decide ((paths (arc U) i i).weight < 0))
        = none := List.find?_eq_none.mpr fun i _ hneg => (h i).not_gt (of_decide_eq_true hneg)
    exact ⟨price (paths (arc U)),by rw [solve]; dsimp only; rw [none]⟩
  rintro ⟨p,hp⟩
  have hh := solve_correct U
  rw [hp] at hh
  exact regular_of_honest hh.2

/-- For a fixed finite table of rational private values, any real charges that make honesty
maximize value minus charge and give each type at least zero payoff charge no type more than the
checker’s highest schedule. -/
theorem highest_dominates (h : Honest (realTable U) q) (hir : IR (realTable U) q) (i : Fin n) :
    q i ≤ (highest U i : ℝ) := by
  obtain ⟨j,hj⟩ := highest_attained U i
  rw [hj,Rat.cast_add]
  have hv : 0 ≤ (U j j : ℝ) - q j := hir j
  linarith [payment_difference h j i]

/-- For a fixed finite table of rational private values with no negative entry on the final
diagonal of Floyd’s matrix, the computed rational charges are the highest for each type among all
real charges that make honesty maximize value minus charge and leave every type at least zero
payoff. -/
theorem highest_greatest (h : Regular (paths (arc U))) :
    IsGreatest {q : Fin n → ℝ | Honest (realTable U) q ∧ IR (realTable U) q}
      (fun i => (highest U i : ℝ)) :=
  ⟨⟨real_honest (highest_honest U h),real_ir (highest_ir U)⟩,
    fun _ hq => highest_dominates hq.1 hq.2⟩

/-- For any finite table of rational private values, even an empty one, the checker returns prices
exactly when some real charges make honesty maximize value minus charge and leave every type at
least the outside option of zero. -/
theorem payments_iff_voluntary (U : Input n) :
    (∃ p, solve U = .payments p) ↔
      ∃ q : Fin n → ℝ, Honest (realTable U) q ∧ IR (realTable U) q := by
  rw [← regular_iff_payments]
  exact ⟨fun h => ⟨_,(highest_greatest h).1⟩,fun ⟨_,hq,_⟩ => regular_of_honest hq⟩

/-- When the checker finds prices for a fixed finite table of rational private values, its highest
rational charges make honesty maximize value minus charge and leave every type at least zero
payoff, and no real schedule meeting both conditions can charge any type more (page 111). -/
theorem highest_of_solve (h : solve U = .payments p) :
    Honest U (highest U) ∧ IR U (highest U) ∧
    IsGreatest {q : Fin n → ℝ | Honest (realTable U) q ∧ IR (realTable U) q}
      (fun i => (highest U i : ℝ)) := by
  have hr := (regular_iff_payments U).mpr ⟨p,h⟩
  exact ⟨highest_honest U hr,highest_ir U,highest_greatest hr⟩

/-- On every successful finite check the computed highest prices pass both the profitable-deviation audit and the zero outside-option check. -/
theorem audit_highest (h : solve U = .payments p) :
    audit U (highest U) = none ∧ optOut U (highest U) = none :=
  ⟨(audit_iff _ _).mpr (highest_of_solve h).1,(optOut_iff _ _).mpr (highest_ir U)⟩

end Vohra.Checker
