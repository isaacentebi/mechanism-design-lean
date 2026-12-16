module

public import Vohra.PriceTree.Tree
public import Vohra.IC.Bayesian

@[expose] public section

/-! Page 111. An arc runs from report to true type. The source report costs zero.
A zero source column gives the outside option, while a zero source row rules out subsidies
if the source is itself required to tell the truth. -/

namespace Vohra.PriceTree
open Network IC
attribute [local instance] Network.complete
noncomputable section

variable {T S : Type} {s : T} {U : Table T ℝ} {E : T → T → Prop} {L : T → ℕ}

def charge (U : Table T ℝ) (s : T) : T → ℝ := dist (arc U) s

/-- In any real interim value table with charges given by the source distance formula,
an arc from report to true type is tight exactly when the report and the truth give that type
equal expected value minus charge. -/
theorem tight_iff_binding (U : Table T ℝ) (s i j : T) :
    Tight (arc U) s i j ↔ U j i - charge U s i = U j j - charge U s j := by
  unfold Tight charge arc
  constructor <;> intro h <;> linarith

/-- In a real interim value table with no negative cycle and a rooted tree of tight arcs
from each level to the next, any real charges starting at zero and deterring the selected
misreports are bounded above by the source distances at every type. -/
theorem Tree.bound (tree : Tree (arc U) s E L) (h : NoNegative (arc U))
    {p : T → ℝ} (hz : p s = 0)
    (hp : ∀ i j, E i j → U j i - p i ≤ U j j - p j) : p ≤ charge U s := by
  intro j
  induction j using WellFounded.induction (measure L).wf with
  | h j ih =>
    by_cases hj : j = s
    · subst j
      rw [hz, charge, dist_self h]
    obtain ⟨i, he, _⟩ := tree.parent j hj
    have lt : L i < L j := by rw [tree.step _ _ he]; exact Nat.lt_succ_self _
    have bind := (tight_iff_binding U s i j).mp (tree.tight i j he)
    linarith [hp i j he, ih i lt]

/-- For a real interim value table without negative cycles and a rooted tree of tight arcs
from each level to the next, charges starting at zero equal the source distances exactly
when every selected comparison gives equal expected payoffs. -/
theorem Tree.charges_iff (tree : Tree (arc U) s E L) (h : NoNegative (arc U))
    {p : T → ℝ} (hz : p s = 0) :
    p = charge U s ↔ ∀ i j, E i j → U j i - p i = U j j - p j := by
  constructor
  · rintro rfl i j he
    exact (tight_iff_binding _ _ _ _).mp (tree.tight i j he)
  · intro hp
    funext j
    induction j using WellFounded.induction (measure L).wf with
    | h j ih =>
      by_cases hj : j = s
      · subst j
        rw [hz, charge, dist_self h]
      obtain ⟨i, he, _⟩ := tree.parent j hj
      have lt : L i < L j := by rw [tree.step _ _ he]; exact Nat.lt_succ_self _
      have bind := (tight_iff_binding U s i j).mp (tree.tight i j he)
      linarith [hp i j he, ih i lt]

/-- For a finite real interim value table with no negative cycle and a zero dummy row
and column, source distances give nonnegative truthful charges with zero dummy charge and
nonnegative truthful payoffs, dominating every real schedule normalized at the dummy that
makes honesty and participation optimal for the other types. -/
theorem highest [Fintype T] (h : NoNegative (arc U)) (row : ∀ i, U s i = 0)
    (col : ∀ i, U i s = 0) :
    charge U s s = 0 ∧ Honest U (charge U s) ∧ IR U (charge U s) ∧
    (∀ i, 0 ≤ charge U s i) ∧
    ∀ p : T → ℝ, p s = 0 → (∀ j, j ≠ s → 0 ≤ U j j - p j) →
      (∀ j, j ≠ s → ∀ i, i ≠ s → U j i - p i ≤ U j j - p j) → p ≤ charge U s := by
  have zero : charge U s s = 0 := dist_self h s
  have hp : Honest U (charge U s) :=
    honest_iff.mpr (h.dist_potential (connected_complete T) s)
  refine ⟨zero, hp, fun j => ?_, fun i => ?_, ?_⟩
  · simpa only [col, zero, sub_zero] using hp j s
  · simpa only [row, zero, sub_zero, zero_sub, neg_nonpos] using hp s i
  · intro p hz hir hic
    obtain ⟨E, L, tree, _⟩ := exists_tree h s
    apply tree.bound h hz
    intro i j he
    have hj : j ≠ s := fun hj => tree.root i (hj ▸ he)
    by_cases hi : i = s
    · simpa only [hi, col, hz, sub_zero] using hir j hj
    · exact hic j hj i hi

variable [Fintype S] {μ : S → ℝ} {V : T → T → S → ℝ}

/-- For any real values over finitely many opponent states with common weights summing to
one, charging interim source distances makes an arc tight exactly when its corresponding
misreport ties the truth in weighted expected payoff. -/
theorem interim_binding (hm : ∑ x, μ x = 1) (V : T → T → S → ℝ) (s i j : T) :
    Tight (arc (interim μ V)) s i j ↔
      ∑ x, μ x * (V j i x - charge (interim μ V) s i) =
      ∑ x, μ x * (V j j x - charge (interim μ V) s j) := by
  simpa only [interim, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm, one_mul]
    using tight_iff_binding (interim μ V) s i j

/-- For a risk-neutral agent with quasilinear payoffs, a fixed allocation, finitely many
types and opponent states, an opponent law independent of own type, a zero dummy row and
column in interim values and no negative cycle, charging distances from the dummy gives
Bayesian truth, nonnegative interim payoffs and zero dummy charge and maximizes revenue
for all nonnegative type weights among Bayesian truthful real charges with zero expected
dummy charge. -/
theorem revenue [Fintype T] (_hμ : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (h : NoNegative (arc (interim μ V))) (row : ∀ i, interim μ V s i = 0)
    (col : ∀ i, interim μ V i s = 0) :
    Bayesian μ V (fun i _ => charge (interim μ V) s i) ∧
    IR (interim μ V) (charge (interim μ V) s) ∧ charge (interim μ V) s s = 0 ∧
    ∀ f : T → ℝ, (∀ i, 0 ≤ f i) → ∀ P : T → S → ℝ, Bayesian μ V P →
      expectedPay μ P s = 0 →
      ∑ i, f i * expectedPay μ P i ≤ ∑ i, f i * charge (interim μ V) s i := by
  obtain ⟨hz, honest, ir, _, bound⟩ := highest h row col
  refine ⟨(bayesian_interim _ _ _).mpr ?_, ir, hz, ?_⟩
  · simpa only [Honest, expectedPay, ← Finset.sum_mul, hm, one_mul] using honest
  · intro f hf P hp h0
    have honestP := (bayesian_interim _ _ _).mp hp
    have le := bound _ h0 (fun j _ => by simpa only [col, h0, sub_zero] using honestP j s)
      (fun j _ i _ => honestP j i)
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (hf i)

end
end Vohra.PriceTree
