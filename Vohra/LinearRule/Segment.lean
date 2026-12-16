module

public import Vohra.LinearRule.Matrix
public import Vohra.DomainChecks.Lotteries
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Page 70. Two lotteries at the endpoints of a segment pin down a unique
ambient matrix even though only one direction of type variation is relevant. -/

namespace Vohra.LinearRule.Segment
open IC IC.Geometry Matrix Set Module DomainChecks
noncomputable section

abbrev Vec := Fin 2 → ℝ

def types : Set Vec := {t | t 0 = 1 ∧ t 1 ∈ Icc 0 (1/5)}

def M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -5], ![0, 5]]

def charge (r : Vec) : ℝ := 1 - 5 * r 1 + 5 / 2 * r 1 ^ 2

/-- The private values (1,t) with t between zero and one fifth form a convex set. -/
theorem convex : Convex ℝ types := by
  intro s hs t ht a b ha hb e
  constructor
  · simp [hs.1, ht.1, e]
  · exact convex_Icc (0 : ℝ) (1/5) hs.2 ht.2 ha hb e

/-- The private values (1,t) with t between zero and one fifth have affine dimension one. -/
theorem dimension : finrank ℝ (vectorSpan ℝ types) = 1 := by
  let a : Vec := ![1, 0]
  let b : Vec := ![1, 1/5]
  have ha : a ∈ types := by norm_num [types, a]
  have hb : b ∈ types := by norm_num [types, b]
  have eq : vectorSpan ℝ types = Submodule.span ℝ ({b - a} : Set Vec) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr <| singleton_subset_iff.mpr
      (vsub_mem_vectorSpan ℝ hb ha))
    rw [vectorSpan_eq_span_vsub_set_right ℝ ha, Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨5 * t 1, ?_⟩
    funext i
    fin_cases i <;> norm_num [a, b, ht.1]
    ring
  rw [eq]
  apply finrank_span_singleton
  intro h
  have k := congrFun h 1
  norm_num [a,b] at k

/-- At each report (1,r) with r between zero and one fifth, the matrix assigns the valid
two-outcome lottery (1−5r,5r). -/
theorem lottery {r : Vec} (hr : r ∈ types) :
    M *ᵥ r = ![1 - 5 * r 1, 5 * r 1] ∧ IsLottery (M *ᵥ r) := by
  have e : M *ᵥ r = ![1 - 5 * r 1, 5 * r 1] := by
    funext i
    fin_cases i <;> norm_num [M, mulVec, dotProduct, Fin.sum_univ_two, hr.1]
    ring
  refine ⟨e, ?_⟩
  rw [e]
  constructor
  · intro i
    fin_cases i <;> norm_num <;> linarith [hr.2.1, hr.2.2]
  · simp [Fin.sum_univ_two]

/-- At any private type (1,t) and report (1,r) on this segment, the buyer's expected value
minus the charge is 5tr minus five halves of r squared. -/
theorem payoff {t r : Vec} (ht : t ∈ types) (hr : r ∈ types) :
    dot t (M *ᵥ r) - charge r = 5 * t 1 * r 1 - 5 / 2 * r 1 ^ 2 := by
  rw [(lottery hr).1]
  simp [dot, dotProduct, Fin.sum_univ_two, ht.1, charge]
  ring

/-- For a risk-neutral buyer with private values (1,t) between (1,0) and (1,1/5), reporting
(1,r) instead of the truth lowers expected value net of the stated charge by 5(t−r)²/2. -/
theorem loss {t r : Vec} (ht : t ∈ types) (hr : r ∈ types) :
    dot t (M *ᵥ t) - charge t - (dot t (M *ᵥ r) - charge r) =
      5 / 2 * (t 1 - r 1) ^ 2 := by
  rw [payoff ht ht, payoff ht hr]
  ring

/-- For a risk-neutral buyer with private values (1,t) between (1,0) and (1,1/5), the stated
charge is nonnegative and truthful expected value net of the charge is nonnegative. -/
theorem voluntary {t : Vec} (ht : t ∈ types) :
    0 ≤ charge t ∧ 0 ≤ dot t (M *ᵥ t) - charge t := by
  rw [payoff ht ht]
  unfold charge
  constructor <;> nlinarith [ht.2.2, sq_nonneg (t 1)]

/-- Any real two-by-two matrix agreeing with the assigned lotteries at every report (1,r)
for r between zero and one fifth equals the displayed matrix. -/
theorem unique {N : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ t ∈ types, N *ᵥ t = M *ᵥ t) : N = M := by
  ext i j
  have a := congrFun (h ![1, 0] (by norm_num [types])) i
  have b := congrFun (h ![1, 1/5] (by norm_num [types])) i
  norm_num [mulVec, dotProduct, Fin.sum_univ_two] at a b
  fin_cases j <;> norm_num <;> linarith

/-- For a risk-neutral buyer with private values (1,t) between (1,0) and (1,1/5), the linear
lottery rule admits truthful charges and passes every pair test despite its nonsymmetric
matrix having a negative quadratic value in direction (2,1). -/
theorem counterexample :
    Convex ℝ types ∧ finrank ℝ (vectorSpan ℝ types) = 1 ∧
    (∀ t ∈ types, IsLottery (M *ᵥ t)) ∧ Obeys types dot (fun r => M *ᵥ r) charge ∧
    Implementable (restricted types dot (fun r => M *ᵥ r)) ∧
    Pairwise types dot (fun r => M *ᵥ r) ∧ ¬M.IsSymm ∧
    ![2, 1] ⬝ᵥ M *ᵥ ![2, 1] = -1 ∧ ¬((1/2 : ℝ) • (M + Mᵀ)).PosSemidef := by
  have hp : Obeys types dot (fun r => M *ᵥ r) charge := by
    intro t ht r hr
    apply sub_nonneg.mp
    rw [loss ht hr]
    positivity
  have neg : ![2, 1] ⬝ᵥ M *ᵥ ![2, 1] = -1 := by
    norm_num [M, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨convex, dimension, fun _ ht => (lottery ht).2, hp,
    implements_iff.mpr ⟨_, hp⟩, hp.pairwise, ?_, neg, ?_⟩
  · intro h
    have e := h.apply 0 1
    norm_num [M] at e
  · intro h
    have k := h.dotProduct_mulVec_nonneg ![2, 1]
    rw [star_trivial, symmetric_part, neg] at k
    norm_num at k

end
end Vohra.LinearRule.Segment
