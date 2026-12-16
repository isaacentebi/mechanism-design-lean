module

public import Vohra.IC.Checker

@[expose] public section

/-! Chapters 4 and 6. With a zero outside option each source type j
can pay at most U j j. A walk from j to i bounds the extra charge
at i. Taking the tightest of these bounds keeps all comparisons. -/

namespace Vohra.Checker
open IC Floyd Finset
variable {n : ℕ}

/-- The minimum over all source types, using an already computed path matrix.
The destination itself witnesses nonemptiness whenever a price is requested. -/
def highestFrom (U : Input n) (M : Matrix n) (i : Fin n) : ℚ :=
  univ.inf' ⟨i,mem_univ i⟩ fun j => U j j + (M j i).weight

/-- Componentwise highest truthful voluntary charges when the checker succeeds. -/
def highest (U : Input n) : Fin n → ℚ :=
  highestFrom U (paths (arc U))

theorem highest_le (U : Input n) (j i : Fin n) :
    highest U i ≤ U j j + (paths (arc U) j i).weight :=
  inf'_le (fun j => U j j + (paths (arc U) j i).weight) (mem_univ j)

theorem highest_attained (U : Input n) (i : Fin n) :
    ∃ j, highest U i = U j j + (paths (arc U) j i).weight := by
  obtain ⟨j,_,h⟩ := exists_mem_eq_inf' (s := univ) ⟨i,mem_univ i⟩
    (fun j => U j j + (paths (arc U) j i).weight)
  exact ⟨j,h⟩

theorem diagonal_le (U : Input n) (i : Fin n) : (paths (arc U) i i).weight ≤ 0 := by
  simpa [paths,start,arc] using visit_le (start (arc U)) (List.finRange n) i i

/-- For every finite table of rational private values, taking the smallest sum of a starting
type’s assigned value and its recorded walk cost to each report gives every truthful type at least
zero value minus charge. -/
theorem highest_ir (U : Input n) : IR U (highest U) := by
  intro i
  exact sub_nonneg.mpr ((highest_le U i i).trans (add_le_of_nonpos_right (diagonal_le U i)))

/-- For a finite table of rational private values with no negative entry on the final diagonal of
Floyd’s matrix, charging each type the smallest sum of a starting type’s assigned value and the
recorded walk cost from there makes honesty maximize value minus charge. -/
theorem highest_honest (U : Input n) (h : Regular (paths (arc U))) :
    Honest U (highest U) := by
  intro t s
  obtain ⟨j,hj⟩ := highest_attained U s
  have hr := row_feasible (arc U) h j s t
  have ht := highest_le U j t
  unfold arc at hr ht hj
  linarith

end Vohra.Checker
