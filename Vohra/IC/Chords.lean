module

public import Vohra.IC.Envelope
public import Vohra.IC.Revenue
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-! Section 4.4. Along a segment, a valuation affine in type is a scalar
linear valuation plus an outcome-dependent constant. This lets us apply
the one-dimensional payment identity with no regularity assumption on g. -/

namespace Vohra.IC.Geometry
open Set MeasureTheory
noncomputable section

variable {E A : Type} [AddCommGroup E] [Module ℝ E]

def AffineValues (S : Set E) (v : E → A → ℝ) :=
  ∀ s ∈ S, ∀ t ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    ∀ z, v (a • s + b • t) z = a * v s z + b * v t z

def Obeys (S : Set E) (v : E → A → ℝ) (g : E → A) (p : E → ℝ) :=
  ∀ t ∈ S, ∀ s ∈ S, v t (g s) - p s ≤ v t (g t) - p t

def restricted (S : Set E) (v : E → A → ℝ) (g : E → A) : Table S ℝ :=
  fun t s => v t (g s)

def rent (v : E → A → ℝ) (g : E → A) (p : E → ℝ) (s : E) := v s (g s) - p s

def Pairwise (S : Set E) (v : E → A → ℝ) (g : E → A) :=
  ∀ s ∈ S, ∀ t ∈ S, v s (g t) + v t (g s) ≤ v s (g s) + v t (g t)

def Supports (S : Set E) (v : E → A → ℝ) (g : E → A) (u : E → ℝ) :=
  ∀ s ∈ S, ∀ t ∈ S, u s + (v t (g s) - v s (g s)) ≤ u t

def line (s t : E) (r : ℝ) := (1-r) • s + r • t

def direction (v : E → A → ℝ) (g : E → A) (s t : E) (r : ℝ) :=
  v t (g (line s t r)) - v s (g (line s t r))

def integral (v : E → A → ℝ) (g : E → A) (s t : E) :=
  ∫ r in (0 : ℝ)..1, direction v g s t r

def Potential (S : Set E) (v : E → A → ℝ) (g : E → A) :=
  ∃ u : E → ℝ, ∀ s ∈ S, ∀ t ∈ S, integral v g s t = u t - u s

variable {S : Set E} {v : E → A → ℝ} {g : E → A} {p q : E → ℝ} {s t : E}

omit [AddCommGroup E] [Module ℝ E] in
theorem implements_iff : Implementable (restricted S v g) ↔ ∃ p, Obeys S v g p := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨fun s => if h : s ∈ S then p ⟨s, h⟩ else 0, ?_⟩
    intro t ht s hs
    simpa only [restricted, dite_eq_left hs, dite_eq_left ht] using hp ⟨t, ht⟩ ⟨s, hs⟩
  · rintro ⟨p, hp⟩
    exact ⟨fun t => p t, fun t s => hp _ t.property _ s.property⟩

omit [AddCommGroup E] [Module ℝ E] in
theorem Obeys.pairwise (h : Obeys S v g p) : Pairwise S v g :=
  fun s hs t ht => by linarith [h s hs t ht, h t ht s hs]

omit [AddCommGroup E] [Module ℝ E] in
theorem supports_iff : Obeys S v g p ↔ Supports S v g (rent v g p) := by
  unfold Obeys Supports rent
  constructor <;> intro h a ha b hb <;> linarith [h b hb a ha]

theorem Supports.convex {u : E → ℝ} (h : Supports S v g u) (hS : Convex ℝ S)
    (hv : AffineValues S v) : ConvexOn ℝ S u := by
  refine ⟨hS, ?_⟩
  intro s hs t ht a b ha hb e
  let z := a • s + b • t
  have hz : z ∈ S := hS hs ht ha hb e
  have l := mul_le_mul_of_nonneg_left (h z hz s hs) ha
  have r := mul_le_mul_of_nonneg_left (h z hz t ht) hb
  have val : v z (g z) = a * v s (g z) + b * v t (g z) := hv s hs t ht a b ha hb e _
  simp only [smul_eq_mul]
  change u z ≤ _
  linarith [congrArg (fun c => c * u z) e, congrArg (fun c => c * v z (g z)) e]

@[simp] theorem line_zero (s t : E) : line s t 0 = s := by simp [line]
@[simp] theorem line_one (s t : E) : line s t 1 = t := by simp [line]

theorem line_mem (hS : Convex ℝ S) (hs : s ∈ S) (ht : t ∈ S) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : line s t r ∈ S :=
  hS hs ht (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)

theorem AffineValues.along (hv : AffineValues S v) (hs : s ∈ S) (ht : t ∈ S)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (z : A) :
    v (line s t r) z = (1-r) * v s z + r * v t z :=
  hv s hs t ht _ _ (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _) _

theorem Pairwise.monotone (h : Pairwise S v g) (hS : Convex ℝ S)
    (hv : AffineValues S v) (hs : s ∈ S) (ht : t ∈ S) :
    MonotoneOn (direction v g s t) (Icc 0 1) := by
  intro a ha b hb e
  rcases e.eq_or_lt with rfl | lt
  · exact le_rfl
  have k := h _ (line_mem hS hs ht ha) _ (line_mem hS hs ht hb)
  simp only [hv.along hs ht ha, hv.along hs ht hb] at k
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr lt)).mp
  unfold direction
  linarith

/-- On a convex set of types in a real vector space, if each outcome’s private value is affine in
type and honesty maximizes value minus charge, the change in truthful payoff along any segment
equals the integral of the assigned outcome’s directional value along that segment. -/
theorem Obeys.envelope (h : Obeys S v g p) (hS : Convex ℝ S)
    (hv : AffineValues S v) (hs : s ∈ S) (ht : t ∈ S) :
    integral v g s t = rent v g p t - rent v g p s := by
  let price (r : ℝ) := p (line s t r) - v s (g (line s t r))
  have honest : HonestOn (Icc 0 1) (direction v g s t) price := by
    intro a ha b hb
    have k := h _ (line_mem hS hs ht ha) _ (line_mem hS hs ht hb)
    simp only [hv.along hs ht ha] at k
    unfold direction price
    linarith
  have k := ((payment_formula ordConnected_Icc (left_mem_Icc.mpr zero_le_one)).mp
    honest).2 1 (right_mem_Icc.mpr zero_le_one)
  change price 1 = 1 * direction v g s t 1 - integral v g s t -
    (0 * direction v g s t 0 - price 0) at k
  simp only [price, direction, line_zero, line_one] at k
  unfold rent
  linarith

/-- For a fixed rule on a convex set of types in a real vector space, if each outcome’s private
value is affine in type, any two schedules making honesty maximize value minus charge differ by a
constant, even with infinitely many outcomes. -/
theorem chord_revenue (hS : Convex ℝ S) (hv : AffineValues S v) :
    RevenueEquivalent (restricted S v g) := by
  classical
  intro p q hp hq
  let lift (u : S → ℝ) (x : E) := if hx : x ∈ S then u ⟨x, hx⟩ else 0
  have ext (u : S → ℝ) (hu : Honest (restricted S v g) u) : Obeys S v g (lift u) := by
    intro t ht s hs
    simpa only [lift, restricted, dite_eq_left hs, dite_eq_left ht] using hu ⟨t, ht⟩ ⟨s, hs⟩
  rcases S.eq_empty_or_nonempty with e | ⟨s, hs⟩
  · exact ⟨0, fun t => (Set.not_nonempty_iff_eq_empty.mpr e ⟨_, t.property⟩).elim⟩
  refine ⟨p ⟨s, hs⟩ - q ⟨s, hs⟩, ?_⟩
  rintro ⟨t, ht⟩
  have k := ((ext _ hp).envelope hS hv hs ht).symm.trans ((ext _ hq).envelope hS hv hs ht)
  simp only [rent, lift, dite_eq_left hs, dite_eq_left ht] at k
  linarith

/-- On a convex set of types in a real vector space with affine private values, real charges can
make honesty maximize value minus charge exactly when no pair gains in total by swapping outcomes
and each segment integral equals the change in a single function of type (4.4.2). -/
theorem path_iff (hS : Convex ℝ S) (hv : AffineValues S v) :
    Implementable (restricted S v g) ↔ Pairwise S v g ∧ Potential S v g := by
  rw [implements_iff]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨hp.pairwise, rent v g p, fun _ hs _ ht => hp.envelope hS hv hs ht⟩
  · rintro ⟨h, u, hu⟩
    refine ⟨fun t => v t (g t) - u t, ?_⟩
    intro t ht s hs
    have k := integral_lower ordConnected_Icc (h.monotone hS hv hs ht)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    change (1-0) * direction v g s t 0 ≤ integral v g s t at k
    rw [hu s hs t ht, direction, line_zero] at k
    linarith

/-- With finitely many coordinates, valuing a fixed allocation by its dot product with type
makes that value affine in type on any subset of the type space. -/
theorem dot_affine {K : Type} [Fintype K] (S : Set (K → ℝ)) :
    AffineValues S (fun t a => t ⬝ᵥ a) := by
  intro s _ t _ a b _ _ _ z
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]

end
end Vohra.IC.Geometry
