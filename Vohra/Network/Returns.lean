module

public import Vohra.Network.Duality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Page 32, Example 3. Holding cash has gross factor one.
All gross factors used on the path must be strictly positive. -/
namespace Vohra.Network.Returns
open Quiver Flow
noncomputable section

variable {V : Type} [Quiver.{0} V] {s t : V} {f : V → V → ℝ}

def charge (f : V → V → ℝ) (i j : V) := -Real.log (f i j)

/-- For strictly positive gross factors on all arcs, the compounded
factor on any finite walk is the exponential of minus its additive cost. -/
theorem compound (pos : ∀ ⦃i j⦄, (i ⟶ j) → 0 < f i j) (p : Path s t) :
    p.weightOfEPs f = Real.exp (-(cost (charge f) p)) := by
  induction p with
  | nil => simp [Path.weightOfEPs_nil]
  | cons p e ih =>
    rw [Path.weightOfEPs_cons, cost_cons, charge, neg_add, neg_neg,
      Real.exp_add, Real.exp_log (pos e), ih]

/-- Page 32. Exponentiating the length gives the reciprocal return,
assuming strictly positive gross factors on each arc. -/
theorem reciprocal (pos : ∀ ⦃i j⦄, (i ⟶ j) → 0 < f i j) (p : Path s t) :
    Real.exp (cost (charge f) p) = (p.weightOfEPs f)⁻¹ := by
  rw [compound pos, Real.exp_neg, inv_inv]

/-- A zero-interest arc has length zero but reciprocal return one. -/
theorem cash_counterexample : |-(Real.log 1)| ≠ (1:ℝ)⁻¹ := by simp

/-- For positive gross factors, a longer route under negative log costs
has a weakly smaller return, and conversely. -/
theorem cost_iff (pos : ∀ ⦃i j⦄, (i ⟶ j) → 0 < f i j) (p q : Path s t) :
    cost (charge f) p ≤ cost (charge f) q ↔ q.weightOfEPs f ≤ p.weightOfEPs f := by
  rw [compound pos p, compound pos q, Real.exp_le_exp, neg_le_neg_iff]

private theorem advances {time : V → ℕ} (forward : ∀ ⦃i j⦄, (i ⟶ j) → time i < time j)
    (p : Path s t) : time s ≤ time t := by
  induction p with
  | nil => exact le_rfl
  | cons _ e ih => exact ih.trans (forward e).le

theorem acyclic {time : V → ℕ} (forward : ∀ ⦃i j⦄, (i ⟶ j) → time i < time j)
    (w : V → V → ℝ) : NoNegative w := by
  intro i p
  cases p with
  | nil => simp
  | cons p e => exact ((forward e).not_ge (advances forward p)).elim

/-- Example 3. In a finite network of strictly later maturities with
positive gross factors and a route to the horizon, a single simple
maximum-return strategy attains minimum uncapacitated unit-flow cost. -/
theorem best_strategy [Fintype V] [DecidableEq V] {time : V → ℕ}
    (forward : ∀ ⦃i j⦄, (i ⟶ j) → time i < time j)
    (pos : ∀ ⦃i j⦄, (i ⟶ j) → 0 < f i j) (route : Nonempty (Path s t)) :
    ∃ p : Path s t, p.vertices.Nodup ∧ (∀ q : Path s t, q.weightOfEPs f ≤ p.weightOfEPs f) ∧
      incidence (forget p) ∈ unitPoly (arcs V) s t ∧
      ∀ x ∈ unitPoly (arcs V) s t, expense (charge f) (incidence (forget p)) ≤ expense (charge f) x := by
  obtain ⟨p, _, nd, hu, feasible, tight, price, best, _⟩ :=
    strong_duality (acyclic forward (charge f)) route
  refine ⟨p, nd, fun q => (cost_iff pos p q).mp (tight.trans_le (hu.bound q)),
    feasible, fun x hx => price.trans_le (best x hx)⟩

end
end Vohra.Network.Returns
