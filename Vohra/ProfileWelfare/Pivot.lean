module

public import Vohra.ProfileWelfare.Efficiency

@[expose] public section

/-! Section 5.1, pp. 80–81. The other bidders' optimum ranges over
every declared outcome, including ones the submitted rule never selects.
An actual outcome seeds the maximum, so negative values are allowed. -/

namespace Vohra.Profiles
open Efficiency Finset Function
variable {m n k : ℕ} (M : Market m n k)

/-- Welfare of all bidders except i at the specified outcome. -/
def otherTotal (i : Fin m) (r : Profile m n) (a : Fin k) : ℚ :=
  ∑ j ∈ univ.erase i, M.value j (r j) a

/-- An outcome maximizing everyone else's total reported value. -/
def pivotAlternative (i : Fin m) (r : Profile m n) : Fin k :=
  Welfare.pick (otherTotal M i r) (M.give r)

def pivotLevel : Charges m n :=
  fun i r => otherTotal M i r (pivotAlternative M i r)

/-- The Clarke pivot charge is the loss imposed on other bidders. -/
def pivot : Charges m n :=
  fun i r => pivotLevel M i r - otherTotal M i r (M.give r)

theorem otherTotal_real (i : Fin m) (r : Profile m n) (a : Fin k) :
    (otherTotal M i r a : ℝ) = others M.realValue i r a := by
  simp [otherTotal, others, Market.realValue]

/-- At every profile of any finite rational market, the computed pivot
level is the greatest real welfare the other bidders can attain. -/
theorem pivot_level : Pivot M.realValue (realCharges (pivotLevel M)) := by
  intro i r
  refine ⟨⟨pivotAlternative M i r, (otherTotal_real M i r _).symm⟩, ?_⟩
  rintro _ ⟨a,rfl⟩
  rw [← otherTotal_real, realCharges, Rat.cast_le]
  exact Welfare.pick_max _ _ _

/-- In a finite rational private-value market, changing one's own report
cannot affect the computed pivot level even if it changes the chosen outcome. -/
theorem pivot_independent (i : Fin m) (r : Profile m n) (t : Fin n) :
    pivotLevel M i (update r i t) = pivotLevel M i r :=
  (Rat.cast_injective (α := ℝ)) ((pivot_level M).independent i r t)

/-- For finite rational private values and any submitted allocation, the
real interpretation of the computed payments is the Clarke pivot formula. -/
theorem pivot_real :
    realCharges (pivot M) = groves M.realValue M.give (realCharges (pivotLevel M)) := by
  funext i r
  simp [realCharges, pivot, groves, otherTotal_real]

/-- A rational payment table on a finite market equals the computed one
exactly when it represents Groves payments at a real Clarke pivot level. -/
theorem pivot_iff (p : Charges m n) :
    p = pivot M ↔ ∃ H, Pivot M.realValue H ∧
      realCharges p = groves M.realValue M.give H := by
  constructor
  · rintro rfl
    exact ⟨_, pivot_level M, pivot_real M⟩
  rintro ⟨H,hH,hp⟩
  have eq : H = realCharges (pivotLevel M) := by
    funext i r
    exact (hH i r).unique (pivot_level M i r)
  rw [eq, ← pivot_real] at hp
  funext i r
  exact (Rat.cast_injective (α := ℝ)) (congrFun (congrFun hp i) r)

/-- In every finite rational market, even for signed values or an inefficient
choice, each computed pivot charge is nonnegative. -/
theorem pivot_nonnegative (i : Fin m) (r : Profile m n) : 0 ≤ pivot M i r :=
  sub_nonneg.mpr (Welfare.pick_max (otherTotal M i r) (M.give r) _)

/-- For any finite rational private-value market, a successful efficiency
check makes the computed pivot payments dominant-strategy truthful for
quasilinear bidders. -/
theorem pivot_truthful (h : inefficient M = none) :
    IC.DSIC M.realValue M.give (realCharges (pivot M)) := by
  rw [pivot_real]
  exact (vcg ((inefficient_iff M).mp h) (pivot_level M)).1

/-- With finite rational private values and an efficient submitted choice,
each truthful quasilinear payoff is the maximum total welfare minus the
maximum welfare available to everyone else, in exact rational arithmetic. -/
theorem marginal_product (h : inefficient M = none) (i : Fin m) (r : Profile m n) :
    M.value i (r i) (M.give r) - pivot M i r = total M r (M.give r) - pivotLevel M i r := by
  have eq := ((vcg ((inefficient_iff M).mp h) (pivot_level M)).2 i r).2
  rw [← pivot_real, ← total_real] at eq
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_sub, Rat.cast_sub]
  exact eq

/-- For nonnegative finite rational private values, zero outside option
and quasilinear payoffs, a successful efficiency check makes the computed
pivot payments voluntary at every profile. -/
theorem pivot_participates (h : inefficient M = none) (hv : ∀ i t a, 0 ≤ M.value i t a) :
    Participates M (realCharges (pivot M)) := by
  rw [pivot_real]
  exact vcg_IR ((inefficient_iff M).mp h) (pivot_level M)
    fun i t a => (Rat.cast_nonneg (K := ℝ)).mpr (hv i t a)

end Vohra.Profiles
