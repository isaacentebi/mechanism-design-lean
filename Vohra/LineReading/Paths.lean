module

public import Vohra.DomainChecks.Simplex

@[expose] public section

/-! Pages 52–54 distinguish two questions.  Is the whole type space a line,
or is each line priced separately?  A further distinction on page 53 is
between splitting in order and walking back and forth along a segment. -/

namespace Vohra.LineReading
open IC IC.Geometry Network Set Examples.Simplex
attribute [local instance] Network.complete
noncomputable section

/-- Every finite walk costs exactly as much as its direct arc, in either direction. -/
def Exact {T : Type} (U : Table T ℝ) : Prop :=
  ∀ s t : T, ∀ p : Route s t, cost (arc U) p = arc U s t

/-- With arbitrary private values and quasilinear payoffs, if every two-way swap preserves
total value, truthful charges exist exactly when every two-step walk costs the same as
the direct arc, which also makes all finite walks between fixed endpoints cost the same. -/
theorem triangle_test {T : Type} {U : Table T ℝ}
    (h : ∀ s t, arc U s t + arc U t s = 0) :
    (Implementable U ↔ ∀ s m t, arc U s m + arc U m t = arc U s t) ∧
    ((∀ s m t, arc U s m + arc U m t = arc U s t) ↔ Exact U) := by
  have forward : Implementable U → ∀ s m t, arc U s m + arc U m t = arc U s t := by
    rintro ⟨p,hp⟩
    have eq (s t) : arc U s t = p t - p s := by
      have e := h s t
      unfold arc at e ⊢
      linarith [hp s t,hp t s]
    intro s m t
    rw [eq,eq,eq]
    ring
  have paths : (∀ s m t, arc U s m + arc U m t = arc U s t) → Exact U := by
    intro add s t p
    induction p with
    | nil => simp [arc]
    | cons p _ ih => rw [cost_cons,ih,add]
  have prices : Exact U → Implementable U := by
    intro exactPaths
    apply (rochet _).mpr
    intro s p
    rw [exactPaths]
    simp [arc]
  exact ⟨⟨forward,prices ∘ paths⟩,⟨paths,forward ∘ prices⟩⟩

/-- On a convex set of private types lying on one line in a real vector space, if
splitting an arc between its endpoints cannot raise cost, truthful quasilinear charges
exist exactly when no pair gains in total by exchanging assignments. -/
theorem one_dimension {E A : Type} [AddCommGroup E] [Module ℝ E]
    {D : Set E} {w : E → A → ℝ} {g : E → A}
    (hD : Convex ℝ D) (col : CollinearTypes D) (dm : Decomposes D w g) :
    Implementable (restricted D w g) ↔ Geometry.Pairwise D w g := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := implements_iff.mp h
    exact hp.pairwise
  · intro pairs
    exact (dm.segment_prices hD pairs).lines (Subset.refl _) col

/-- With Example 11's printed values and each report used as its lottery, splitting in
order passes (4.12), yet going three quarters then one quarter of the way from x to y
before reaching y costs 35/16 against a direct cost of 2. -/
theorem printed_detour :
    let x := vertex 0
    let y := vertex 1
    let a := line x y (3/4)
    let b := line x y (1/4)
    let w := arc (table v id)
    Decomposes domain v id ∧ a ∈ openSegment ℝ x y ∧ b ∈ openSegment ℝ x y ∧
    a ≠ b ∧ w x a + w a b + w b y = 35/16 ∧ w x y = 2 := by
  refine ⟨line_counterexample.1, ⟨1-3/4,3/4,by norm_num,by norm_num,by norm_num,rfl⟩,
    ⟨1-1/4,1/4,by norm_num,by norm_num,by norm_num,rfl⟩,?_,?_,?_⟩
  · intro h
    have e := congrFun h 0
    norm_num [line,vertex] at e
  all_goals norm_num [arc,table,v,line,vertex]

end
end Vohra.LineReading
