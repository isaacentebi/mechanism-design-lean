module

public import Vohra.IC.Chords
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic

@[expose] public section

/-! Page 70. For a bilinear table the envelope gives price differences directly.
Only directions spanned by differences of possible types enter the tests. -/

namespace Vohra.LinearRule
open IC IC.Geometry Set MeasureTheory
open LinearMap (BilinForm)
noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℝ E] {S : Set E} {B : BilinForm ℝ E}
  {p : E → ℝ}

/-- The gross value to a true type of the assignment made at a given report. -/
def gross (B : BilinForm ℝ E) (t r : E) := B t r

/-- The charge for report t when reference type o pays zero. -/
def price (B : BilinForm ℝ E) (o t : E) := (B t t - B t o + B o t - B o o) / 2

private theorem scaled_difference (hS : Convex ℝ S) {x : E} (hx : x ∈ vectorSpan ℝ S) :
    x = 0 ∨ ∃ a : ℝ, 0 ≤ a ∧ ∃ s ∈ S, ∃ t ∈ S, x = a • (s - t) := by
  rw [vectorSpan_def] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, t, ht, rfl⟩ := hx
    exact .inr ⟨1, zero_le_one, s, hs, t, ht, (one_smul ℝ (s - t)).symm⟩
  | zero => exact .inl rfl
  | add x y _ _ hx hy =>
    rcases hx with rfl | ⟨a, ha, s, hs, t, ht, rfl⟩
    · simpa only [zero_add] using hy
    rcases hy with rfl | ⟨b, hb, u, hu, v, hv, rfl⟩
    · exact .inr ⟨a, ha, s, hs, t, ht, add_zero _⟩
    obtain ⟨w, hw, ew⟩ := hS.exists_mem_add_smul_eq hs hu ha hb
    obtain ⟨z, hz, ez⟩ := hS.exists_mem_add_smul_eq ht hv ha hb
    refine .inr ⟨a+b, add_nonneg ha hb, w, hw, z, hz, ?_⟩
    rw [smul_sub (a+b), ew, ez, smul_sub, smul_sub]
    abel
  | smul b x _ hx =>
    rcases hx with rfl | ⟨a, ha, s, hs, t, ht, rfl⟩
    · exact .inl (smul_zero _)
    rcases le_total 0 b with hb | hb
    · exact .inr ⟨b*a, mul_nonneg hb ha, s, hs, t, ht, smul_smul _ _ _⟩
    · refine .inr ⟨-(b*a), neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hb ha),
        t, ht, s, hs, ?_⟩
      rw [smul_smul, neg_smul, ← smul_neg, neg_sub]

/-- On any convex set of private types in a real vector space with bilinear gross value,
no two types gain in total by exchanging assignments exactly when the quadratic form is
nonnegative on the span of all type differences. -/
theorem pairwise_iff (hS : Convex ℝ S) :
    Pairwise S (gross B) id ↔ ∀ x ∈ vectorSpan ℝ S, 0 ≤ B x x := by
  constructor
  · intro h x hx
    rcases scaled_difference hS hx with rfl | ⟨a, _, s, hs, t, ht, rfl⟩
    · simp
    rw [BilinForm.smul_left, BilinForm.smul_right, ← mul_assoc, ← sq]
    apply mul_nonneg (sq_nonneg _)
    have k := h s hs t ht
    simp only [gross, id_eq] at k
    simp only [BilinForm.sub_left, BilinForm.sub_right]
    linarith
  · intro h s hs t ht
    have k := h (s-t) (vsub_mem_vectorSpan ℝ hs ht)
    simp only [BilinForm.sub_left, BilinForm.sub_right] at k
    simp only [gross, id_eq]
    linarith

private theorem affine (B : BilinForm ℝ E) : AffineValues S (gross B) := by
  intro s _ t _ a b _ _ _ z
  simp only [gross, BilinForm.add_left, BilinForm.smul_left]

private theorem integral_eq (B : BilinForm ℝ E) (s t : E) :
    IC.Geometry.integral (gross B) id s t = (B t t + B t s - B s t - B s s) / 2 := by
  let d := B t t - B t s - B s t + B s s
  let c := B t s - B s s
  have he : direction (gross B) id s t = fun r => r * d + c := by
    funext r
    simp only [direction, gross, id_eq, line, BilinForm.add_right, BilinForm.smul_right, d, c]
    ring
  have hi : IntervalIntegrable (fun r : ℝ => r * d) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  rw [IC.Geometry.integral, he, intervalIntegral.integral_add hi (intervalIntegrable_const (c := c)),
    intervalIntegral.integral_mul_const, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul, d, c]
  ring

/-- For quasilinear private payoffs with bilinear gross value on any convex set of types
in a real vector space, every truthful schedule has the displayed price differences. -/
theorem price_difference (hS : Convex ℝ S) (hp : Obeys S (gross B) id p)
    {s t : E} (hs : s ∈ S) (ht : t ∈ S) : p t - p s = price B s t := by
  have h := hp.envelope hS (affine B) hs ht
  rw [integral_eq] at h
  simp only [rent, gross, id_eq] at h
  unfold price
  linarith

private theorem symmetry (hS : Convex ℝ S) (hp : Obeys S (gross B) id p) :
    ∀ x ∈ vectorSpan ℝ S, ∀ y ∈ vectorSpan ℝ S, B x y = B y x := by
  intro x hx y hy
  rcases scaled_difference hS hx with rfl | ⟨a, _, s, hs, t, ht, rfl⟩
  · simp
  rcases scaled_difference hS hy with rfl | ⟨b, _, u, hu, v, hv, rfl⟩
  · simp
  have eq : B (s-t) (u-v) = B (u-v) (s-t) := by
    have hd := fun {i j : E} (hi : i ∈ S) (hj : j ∈ S) => price_difference hS hp hi hj
    unfold price at hd
    simp only [BilinForm.sub_left, BilinForm.sub_right]
    linarith only [hd hs hu, hd ht hv, hd hs hv, hd ht hu]
  rw [BilinForm.smul_left, BilinForm.smul_right, BilinForm.smul_left, BilinForm.smul_right, eq]
  ring

/-- On any set of private types with bilinear gross value symmetric and nonnegative on the
span of type differences, the displayed prices based at any allowed type make truth maximize
gross value minus payment. -/
theorem price_obeys (hsymm : ∀ x ∈ vectorSpan ℝ S, ∀ y ∈ vectorSpan ℝ S, B x y = B y x)
    (hpos : ∀ x ∈ vectorSpan ℝ S, 0 ≤ B x x) {o : E} (ho : o ∈ S) :
    Obeys S (gross B) id (price B o) := by
  intro t ht r hr
  have h := hsymm (t-o) (vsub_mem_vectorSpan ℝ ht ho) (r-o) (vsub_mem_vectorSpan ℝ hr ho)
  have k := hpos (t-r) (vsub_mem_vectorSpan ℝ ht hr)
  simp only [BilinForm.sub_left, BilinForm.sub_right] at h k
  simp only [gross, id_eq, price]
  linarith

/-- On a convex set of private types in any real vector space, real charges can make truth
maximize bilinear gross value minus payment exactly when the form is symmetric and positive
semidefinite on the span of all type differences. -/
theorem bilinear_iff (hS : Convex ℝ S) :
    Implementable (restricted S (gross B) id) ↔
      (∀ x ∈ vectorSpan ℝ S, ∀ y ∈ vectorSpan ℝ S, B x y = B y x) ∧
      (∀ x ∈ vectorSpan ℝ S, 0 ≤ B x x) := by
  rw [implements_iff]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨symmetry hS hp, (pairwise_iff hS).mp hp.pairwise⟩
  · rintro ⟨hsymm, hpos⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
    · exact ⟨0, by simp [Obeys]⟩
    exact ⟨_, price_obeys hsymm hpos ho⟩

end
end Vohra.LinearRule
