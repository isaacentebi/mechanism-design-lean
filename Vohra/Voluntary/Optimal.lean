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

/-- Every truthful real schedule with a zero outside option on a finite rational table charges each type at most the computed minimum over sources. -/
theorem highest_dominates (h : Honest (realTable U) q) (hir : IR (realTable U) q) (i : Fin n) :
    q i ≤ (highest U i : ℝ) := by
  obtain ⟨j,hj⟩ := highest_attained U i
  rw [hj,Rat.cast_add]
  have hv : 0 ≤ (U j j : ℝ) - q j := hir j
  linarith [payment_difference h j i]

/-- For any finite rational value table with nonnegative final Floyd diagonal, the computed rational charges are the greatest truthful voluntary schedule in the componentwise order on real schedules. -/
theorem highest_greatest (h : Regular (paths (arc U))) :
    IsGreatest {q : Fin n → ℝ | Honest (realTable U) q ∧ IR (realTable U) q}
      (fun i => (highest U i : ℝ)) :=
  ⟨⟨real_honest (highest_honest U h),real_ir (highest_ir U)⟩,
    fun _ hq => highest_dominates hq.1 hq.2⟩

/-- With finite rational private values the checker succeeds exactly when truthful voluntary real charges exist, even for an empty type table. -/
theorem payments_iff_voluntary (U : Input n) :
    (∃ p, solve U = .payments p) ↔
      ∃ q : Fin n → ℝ, Honest (realTable U) q ∧ IR (realTable U) q := by
  rw [← regular_iff_payments]
  exact ⟨fun h => ⟨_,(highest_greatest h).1⟩,fun ⟨_,hq,_⟩ => regular_of_honest hq⟩

/-- On every successful finite check, the new prices are truthful and voluntary in exact rational arithmetic and dominate every truthful voluntary real payment schedule. -/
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
