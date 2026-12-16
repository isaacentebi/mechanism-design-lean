module

public import Vohra.AffineLemmas.Gaps
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Algebra.Group.Pointwise

@[expose] public section

/-! Pages 57–58. The existing shifted thresholds give the supporting
hyperplane directly. Different comparison sets may include different
parts of their boundary. All interiors below are ordinary interiors in
the full space of gap vectors. -/

namespace Vohra.Roberts
open Set
open scoped Pointwise
noncomputable section

variable {I T A : Type} [Fintype I] {w x y z : I → ℝ} {S T' : Set (I → ℝ)} {r s : ℝ}

def Feasible (w : I → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

theorem Feasible.dot_const (hw : Feasible w) (t : ℝ) :
    w ⬝ᵥ (t • (1 : I → ℝ)) = t := by
  rw [dotProduct_smul, dotProduct_one, hw.2, smul_eq_mul, mul_one]

/-- Every point of S is on or above the hyperplane and every point strictly
above it belongs to S. -/
structure Supports (w : I → ℝ) (r : ℝ) (S : Set (I → ℝ)) : Prop where
  bound : ∀ ⦃x⦄, x ∈ S → r ≤ w ⬝ᵥ x
  above : ∀ ⦃x⦄, r < w ⬝ᵥ x → x ∈ S

private theorem dot_continuous (w : I → ℝ) : Continuous (dotProduct w) := by
  unfold dotProduct
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

private theorem interior_down (hx : x ∈ interior S) :
    ∃ ε : ℝ, 0 < ε ∧ x - ε • (1 : I → ℝ) ∈ S := by
  obtain ⟨δ, pos, ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨δ / 2, half_pos pos, ball (Metric.mem_ball.mpr ((dist_pi_lt_iff pos).mpr ?_))⟩
  intro i
  simp only [Real.dist_eq, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
    mul_one, abs_lt]
  constructor <;> linarith

/-- With finitely many nonnegative weights summing to one, if a set of real vectors contains
all vectors whose weighted sum exceeds a threshold and none below it, its interior consists
exactly of the vectors strictly above that threshold. -/
theorem Supports.interior_eq (hs : Supports w r S) (hw : Feasible w) :
    interior S = {x | r < w ⬝ᵥ x} := by
  apply Subset.antisymm _ (interior_maximal (fun _ hx => hs.above hx)
    (isOpen_lt continuous_const (dot_continuous w)))
  intro x hx
  obtain ⟨ε, pos, down⟩ := interior_down hx
  have le := hs.bound down
  rw [dotProduct_sub, hw.dot_const] at le
  change r < w ⬝ᵥ x
  linarith

/-- With finitely many nonnegative weights summing to one, if a set of real vectors contains
all vectors whose weighted sum exceeds a threshold and none below it, its closure consists
exactly of vectors at or above that threshold. -/
theorem Supports.closure_eq (hs : Supports w r S) (hw : Feasible w) :
    closure S = {x | r ≤ w ⬝ᵥ x} := by
  apply Subset.antisymm (closure_minimal (fun _ hx => hs.bound hx)
    (isClosed_le continuous_const (dot_continuous w)))
  intro x hx
  change r ≤ w ⬝ᵥ x at hx
  apply Metric.mem_closure_iff.mpr
  intro δ pos
  refine ⟨x + (δ / 2) • (1 : I → ℝ), hs.above ?_, (dist_pi_lt_iff pos).mpr ?_⟩
  · rw [dotProduct_add, hw.dot_const]
    linarith
  intro i
  simp only [Real.dist_eq, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
    mul_one, abs_lt]
  constructor <;> linarith

theorem Supports.add (hs : Supports w r S) (ht : Supports w s T') (hw : Feasible w) :
    Supports w (r + s) (S + T') := by
  constructor
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hz
    rw [dotProduct_add]
    exact add_le_add (hs.bound hx) (ht.bound hy)
  · intro z hz
    obtain ⟨q, lo, hi⟩ := exists_between (show r < w ⬝ᵥ z - s by linarith)
    refine Set.mem_add.mpr ⟨q • 1, hs.above ?_, z - q • 1, ht.above ?_, add_sub_cancel _ _⟩
    · rwa [hw.dot_const]
    rw [dotProduct_sub, hw.dot_const]
    linarith

/-- If two sets of real vectors use the same finite nonnegative weights summing to one and
each contains all vectors with weighted sum above its own threshold and none below, the
interior of their sum is the sum of their interiors. -/
theorem Supports.interior_add (hs : Supports w r S) (ht : Supports w s T') (hw : Feasible w) :
    interior (S + T') = interior S + interior T' := by
  have inside {p : ℝ} {D : Set (I → ℝ)} (h : Supports w p D) :
      Supports w p (interior D) := by
    rw [h.interior_eq hw]
    exact ⟨fun _ hx => le_of_lt hx, fun _ hx => hx⟩
  apply Subset.antisymm _ subset_interior_add
  rw [(hs.add ht hw).interior_eq hw]
  exact fun _ hx => ((inside hs).add (inside ht) hw).above hx

variable [DecidableEq I] [Nonempty I] {v : I → T → A → ℝ} {g : (I → T) → A}
    {a b c d : A}

/-- With a finite nonempty set of agents, at least three outcomes, unrestricted
differences and an onto rule satisfying unilateral two-cycle inequalities, a
single feasible weight vector places every distinct pair's winning gaps on or
above its height and realizes every gap strictly above that height. -/
theorem Rule.support (h : Rule v g) (three : Arrow.Three A) :
    ∃ w, Feasible w ∧ ∀ a b, a ≠ b → Supports w (height v g a b) (U v g a b) := by
  obtain ⟨w, nn, one, eval⟩ := h.weights three
  refine ⟨w, ⟨nn, one⟩, fun a b ab => ?_⟩
  have formula (x : I → ℝ) : w ⬝ᵥ x = height v g a b - threshold v g b a x := by
    rw [h.height_eq_threshold ab]
    exact (eval b a ab.symm x).symm
  constructor
  · rintro _ ⟨r, hr, rfl⟩
    rw [formula]
    have le : threshold v g b a (gap v r b a) ≤ 0 :=
      h.won ab.symm hr fun _ => by simp
    linarith
  · intro x hx
    rw [formula] at hx
    obtain ⟨r, hr, better⟩ := h.below (show threshold v g b a x < 0 by linarith)
    exact h.U_upper ab (fun i => by simpa using (better i).le) ⟨r, hr, rfl⟩

/-- For a finite nonempty set of agents, unrestricted differences, at least
three outcomes and an onto rule satisfying unilateral two-cycle inequalities,
missing the interior of a distinct pair's winning gaps puts the opposite
vector in the closure of the reverse set. -/
theorem Rule.outside_interior_iff (h : Rule v g) (three : Arrow.Three A) (ab : a ≠ b) :
    x ∉ interior (U v g a b) ↔ -x ∈ closure (U v g b a) := by
  obtain ⟨w, hw, cut⟩ := h.support three
  rw [(cut a b ab).interior_eq hw, (cut b a ab.symm).closure_eq hw]
  simp only [mem_ofPred_eq, dotProduct_neg, not_lt]
  constructor <;> intro k <;> linarith [h.height_reverse a b]

/-- For a finite nonempty group with all private value vectors available up to a constant per agent
and at least three outcomes, if every outcome can win and swapping two types’ outcomes for one agent
with other reports fixed never raises their combined value, a winner’s gaps over a distinct rival
remain attainable after adding the winning gaps in both directions between that winner and any
outcome plus twice any common positive increment (Lemma 4.2.21). -/
theorem Rule.loop_U (h : Rule v g) (three : Arrow.Three A) (ab : a ≠ b)
    (hx : x ∈ U v g a b) (hy : y ∈ U v g b c) (hz : z ∈ U v g c b)
    {ε : ℝ} (pos : 0 < ε) : x + y + z + (2 * ε) • (1 : I → ℝ) ∈ U v g a b := by
  obtain ⟨w, hw, cut⟩ := h.support three
  have round : 0 ≤ w ⬝ᵥ y + w ⬝ᵥ z := by
    rcases eq_or_ne b c with rfl | bc
    · rw [h.U_self, mem_singleton_iff] at hy hz
      simp [hy, hz]
    linarith [(cut b c bc).bound hy, (cut c b bc.symm).bound hz, h.height_reverse b c]
  apply (cut a b ab).above
  rw [dotProduct_add, dotProduct_add, dotProduct_add, hw.dot_const]
  linarith [(cut a b ab).bound hx]

/-- For a finite nonempty group with all private value vectors available up to a constant per agent,
if every outcome can win and swapping two types’ outcomes for one agent with other reports fixed
never raises their combined value, for any two outcomes the sums of opposite winning gaps never
contain zero in their interior in the full space of gap vectors. -/
theorem Rule.zero_not_interior_sum (h : Rule v g) (a b : A) :
    (0 : I → ℝ) ∉ interior (U v g a b + U v g b a) := by
  intro zero
  obtain ⟨ε, pos, down⟩ := interior_down zero
  obtain ⟨x, hx, y, hy, eq⟩ := Set.mem_add.mp down
  rcases eq_or_ne a b with rfl | ab
  · rw [h.U_self, mem_singleton_iff] at hx hy
    obtain ⟨i⟩ := ‹Nonempty I›
    have e := congrFun eq i
    simp [hx, hy, pos.ne'] at e
  apply h.U_exclude ab pos _ hx
  have e : -x - ε • (1 : I → ℝ) = y := by
    rw [zero_sub] at eq
    rw [sub_eq_add_neg, ← eq, neg_add_cancel_left]
  rwa [e]

/-- For a finite nonempty group with all private value vectors available up to a constant per agent
and at least three outcomes, if every outcome can win and swapping two types’ outcomes for one agent
with other reports fixed never raises their combined value, all distinct pairs share one open
half-space as the interior of their sums of opposite winning gaps, where the same nonnegative
weights summing to one give a positive total. -/
theorem Rule.sum_geometry (h : Rule v g) (three : Arrow.Three A) :
    ∃ w, Feasible w ∧ ∀ a b, a ≠ b →
      interior (U v g a b + U v g b a) = {x | 0 < w ⬝ᵥ x} ∧
      closure (U v g a b + U v g b a) = {x | 0 ≤ w ⬝ᵥ x} ∧
      interior (U v g a b + U v g b a) = interior (U v g a b) + interior (U v g b a) := by
  obtain ⟨w, hw, cut⟩ := h.support three
  refine ⟨w, hw, fun a b ab => ?_⟩
  have sum := (cut a b ab).add (cut b a ab.symm) hw
  rw [h.height_reverse] at sum
  exact ⟨sum.interior_eq hw, sum.closure_eq hw, (cut a b ab).interior_add (cut b a ab.symm) hw⟩

/-- For a finite nonempty group with all private value vectors available up to a constant per agent
and at least three outcomes, if every outcome can win and swapping two types’ outcomes for one agent
with other reports fixed never raises their combined value, each pair’s sums of opposite winning
gaps have a convex interior in the full space of gap vectors, even for equal outcomes (Lemma
4.2.22). -/
theorem Rule.convex_interior_sum (h : Rule v g) (three : Arrow.Three A) (a b : A) :
    Convex ℝ (interior (U v g a b + U v g b a)) := by
  rcases eq_or_ne a b with rfl | ab
  · rw [h.U_self, singleton_add_singleton]
    exact (convex_singleton _).interior
  obtain ⟨w, _, same⟩ := h.sum_geometry three
  rw [(same a b ab).1]
  exact convex_halfSpace_gt ⟨dotProduct_add w, fun k x => dotProduct_smul k w x⟩ 0

/-- For a finite nonempty group with unrestricted value differences and an onto rule where
swapping one agent’s outcomes across two own reports never raises combined value, if at
least three outcomes are available, the sums of winning advantage vectors in opposite
directions have the same interior for every pair of distinct outcomes. -/
theorem Rule.interior_sum_eq (h : Rule v g) (three : Arrow.Three A) (ab : a ≠ b) (cd : c ≠ d) :
    interior (U v g a b + U v g b a) = interior (U v g c d + U v g d c) := by
  obtain ⟨_, _, same⟩ := h.sum_geometry three
  exact (same a b ab).1.trans (same c d cd).1.symm

end
end Vohra.Roberts
