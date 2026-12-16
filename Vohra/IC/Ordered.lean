module

public import Vohra.IC.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! Theorem 4.2.5. Ordered types and allocations need not be finite or form intervals.
A finite cycle can be priced on its own finite set of vertices. -/

namespace Vohra.IC
open Network Quiver Finset
attribute [local instance] Network.complete
variable {T A : Type} [LinearOrder T] [LinearOrder A] {v : T → A → ℝ} {g : T → A}

/-- A higher type values every strict increase in allocation strictly more. -/
def IncreasingDifferences (v : T → A → ℝ) : Prop :=
  ∀ ⦃s t : T⦄, s < t → ∀ ⦃a b : A⦄, a < b → v s b - v s a < v t b - v t a

theorem IncreasingDifferences.weak (h : IncreasingDifferences v) {s t : T} (hst : s ≤ t)
    {a b : A} (hab : a ≤ b) : v s b - v s a ≤ v t b - v t a := by
  rcases hst.eq_or_lt with rfl | hs
  · exact le_rfl
  rcases hab.eq_or_lt with rfl | ha
  · simp
  exact (h hs ha).le

theorem Honest.monotone (h : IncreasingDifferences v) {p : T → ℝ}
    (hp : Honest (table v g) p) : Monotone g := by
  intro s t hst
  rcases hst.eq_or_lt with rfl | hs
  · exact le_rfl
  by_contra! hgt
  have hh := hp.two_cycle s t
  unfold table at hh
  linarith [h hs hgt]

def OrderedBounds (U : Table T ℝ) :=
  ∀ a b c, a ≤ b → b ≤ c →
    arc U a b + arc U b c ≤ arc U a c ∧ arc U c b + arc U b a ≤ arc U c a

/-- On a finite subset, add types from low to high, setting each new price at
the largest increase compatible with the new type telling the truth. -/
theorem finite_prices {U : Table T ℝ} (pair : ∀ a b, U a b + U b a ≤ U a a + U b b)
    (bounds : OrderedBounds U) (S : Finset T) :
    ∃ p : T → ℝ, ∀ t ∈ S, ∀ s ∈ S, U t s - p s ≤ U t t - p t := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨p,hp⟩ := ih
    rcases S.eq_empty_or_nonempty with rfl | hn
    · exact ⟨p, by simp⟩
    let m := S.max' hn
    have hm : m ∈ S := S.max'_mem hn
    have lt : ∀ i ∈ S, i ≠ a := fun i hi => (ha i hi).ne
    let q := Function.update p a (p m + (U a a - U a m))
    have old (i : T) (hi : i ∈ S) : q i = p i := Function.update_of_ne (lt i hi) _ _
    have new : q a = p m + (U a a - U a m) := Function.update_self _ _ _
    refine ⟨q, ?_⟩
    intro t ht s hs
    rcases mem_insert.mp ht with rfl | hti <;> rcases mem_insert.mp hs with rfl | hsi
    · exact le_rfl
    · rw [new, old _ hsi]
      have hsm : s ≤ m := S.le_max' s hsi
      have k := (bounds s m t hsm (ha m hm).le).1
      unfold arc at k
      linarith [hp m hm s hsi]
    · rw [new, old _ hti]
      have k := (bounds t m s (S.le_max' t hti) (ha m hm).le).2
      unfold arc at k
      linarith [hp t hti m hm, pair m s]
    · rw [old _ hsi, old _ hti]
      exact hp t hti s hsi

omit [LinearOrder T] in
theorem local_bound {U : Table T ℝ} {p : T → ℝ} {s t : T} (r : Route s t)
    (hp : ∀ i ∈ r.vertices, ∀ j ∈ r.vertices, U i j - p j ≤ U i i - p i) :
    p t - p s ≤ cost (arc U) r := by
  induction r with
  | nil => simp
  | @cons i j r e ih =>
    have hsub : ∀ a ∈ r.vertices, a ∈ (r.cons e).vertices :=
      fun _ h => (Path.mem_vertices_cons _ _).mpr (.inl h)
    have h1 := ih fun a ha b hb => hp a (hsub a ha) b (hsub b hb)
    have h2 := hp j (r.cons e).end_mem_vertices i (hsub _ r.end_mem_vertices)
    rw [cost_cons]
    unfold arc at *
    linarith

/-- On any ordered type set, pairwise monotonicity and the property that
splitting an arc at an intermediate type cannot raise its cost give truthful
prices for the given table of private values and quasilinear payoffs. -/
theorem ordered_bounds_implement {U : Table T ℝ} (pair : ∀ a b, U a b + U b a ≤ U a a + U b b)
    (bounds : OrderedBounds U) : Implementable U := by
  apply (rochet _).mpr
  intro i r
  obtain ⟨p,hp⟩ := finite_prices pair bounds r.vertices.toFinset
  have hb := local_bound (U := U) (p := p) r
    (fun a ha b hb => hp a (List.mem_toFinset.mpr ha) b (List.mem_toFinset.mpr hb))
  simpa using hb

/-- With other reports fixed, linearly ordered private types and outcomes, and higher types
valuing each strict increase in allocation strictly more, real charges can make honesty maximize
value minus charge exactly when higher types never receive less (4.2.5). -/
theorem ordered_iff (h : IncreasingDifferences v) :
    Implementable (table v g) ↔ Monotone g := by
  constructor
  · rintro ⟨_,hp⟩
    exact hp.monotone h
  · intro hg
    apply ordered_bounds_implement
    · intro a b
      unfold table
      rcases le_total a b with k | k <;> linarith [h.weak k (hg k)]
    · intro a b c ab bc
      simp only [arc, table]
      constructor <;> linarith [h.weak bc (hg ab), h.weak ab (hg bc)]

theorem linear_increasing : IncreasingDifferences (fun t x : ℝ => t * x) := by
  intro s t hs a b hab
  nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hab)]

/-- For any real-valued private type and quantity, with utility type times quantity minus the charge, an allocation on the real line is implementable precisely when it never falls as the type rises. -/
theorem linear_iff (q : ℝ → ℝ) :
    Implementable (table (fun t x => t * x) q) ↔ Monotone q := ordered_iff linear_increasing

end Vohra.IC
