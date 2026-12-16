module

public import Vohra.IC.Subdivision

@[expose] public section

/-! Section 4.2.2. Finite outcomes give local truthful menus by taking limits
of the pairwise inequalities. Triangle subdivision then gives a global menu. -/

namespace Vohra.IC.Geometry
open Set Filter Topology Metric Network Quiver
attribute [local instance] Network.complete
noncomputable section

variable {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v : E → A → ℝ} {g : E → A}

/-- With affine private values on a convex set of types in a real normed space, if no pair gains
in total by swapping outcomes, real charges can make honesty maximize value minus charge exactly
when each type has a neighborhood where every triangle of types has zero integral. -/
theorem Pairwise.local_iff (h : Pairwise S v g) (hS : Convex ℝ S) (hv : AffineValues S v) :
    Implementable (restricted S v g) ↔ LocalTriangles S (integral v g) := by
  rw [(polygon_iff hS hv h).1]
  constructor
  · intro tri x _
    exact ⟨univ, isOpen_univ, mem_univ _, by simpa using tri⟩
  · intro near
    exact near.global hS (fun _ ha _ hb => h.reverse hS hv ha hb)
      (fun a ha b hb => h.additive hS hv ha hb (midpoint_mem_segment a b))

variable [Finite A]

omit [NormedSpace ℝ E] in
theorem local_menu (h : Pairwise S v g) (cont : ∀ a, Continuous (fun t => v t a))
    {x : E} :
    ∃ r > 0, Obeys (S ∩ ball x r) v g (fun t => v x (g t)) := by
  let region (a : A) := {y | y ∈ S ∧ g y = a}
  have near : ∀ᶠ t in 𝓝 x, ∀ a, t ∈ region a → x ∈ closure (region a) := by
    apply eventually_all.mpr
    intro a
    by_cases k : x ∈ closure (region a)
    · exact Eventually.of_forall fun _ _ => k
    refine (show ∀ᶠ t in 𝓝 x, t ∈ (closure (region a))ᶜ from
      isClosed_closure.isOpen_compl.mem_nhds k).mono ?_
    exact fun _ ht ha => (ht (subset_closure ha)).elim
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨r, hr, ?_⟩
  intro t ht s hs
  have limit : x ∈ closure (region (g s)) := sub hs.2 _ ⟨hs.1, rfl⟩
  let W := {y | v t (g s) + v y (g t) ≤ v t (g t) + v y (g s)}
  have closed : IsClosed W := isClosed_le (continuous_const.add (cont _))
    (continuous_const.add (cont _))
  have ineq : region (g s) ⊆ W := by
    rintro y ⟨hy, eq⟩
    simpa only [W, mem_ofPred_eq, eq] using h t ht.1 y hy
  have key : v t (g s) + v x (g t) ≤ v t (g t) + v x (g s) :=
    closure_minimal ineq closed limit
  linarith

/-- For finitely many outcomes with private values continuous on a real normed space and affine on
its convex type set, real charges can make honesty maximize value minus charge exactly when no
pair of types gains in total by swapping outcomes (Saks–Yu, 4.2.7). -/
theorem saks_yu (hS : Convex ℝ S) (hv : AffineValues S v)
    (cont : ∀ a, Continuous (fun t => v t a)) :
    Implementable (restricted S v g) ↔ Pairwise S v g := by
  refine ⟨fun h => ((path_iff hS hv).mp h).1, ?_⟩
  intro h
  apply (h.local_iff hS hv).mpr
  intro x _
  obtain ⟨r, pos, ok⟩ := local_menu (x := x) h cont
  refine ⟨ball x r, isOpen_ball, mem_ball_self pos, ?_⟩
  have val : AffineValues (S ∩ ball x r) v := fun s hs t ht => hv s hs.1 t ht.1
  have impl : Implementable (restricted (S ∩ ball x r) v g) := implements_iff.mpr ⟨_, ok⟩
  exact ((polygon_iff (hS.inter (convex_ball x r)) val ok.pairwise).1).mp impl

/-- For a deterministic rule with finitely many outcomes on any convex set of real private value
vectors, real charges can make honesty maximize value minus charge exactly when no two types can
raise their combined value by swapping outcomes (Saks–Yu, 4.2.7). -/
theorem coordinate_iff {D : Set (A → ℝ)} {f : (A → ℝ) → A} (hD : Convex ℝ D) :
    Implementable (restricted D (fun t a => t a) f) ↔ Pairwise D (fun t a => t a) f := by
  let := Fintype.ofFinite A
  apply saks_yu hD
  · intro s _ t _ a b _ _ _ z
    rfl
  · exact continuous_apply

/-- For finitely many outcomes with private values continuous on a real normed space and affine on
its convex type set, real charges can make honesty maximize value minus charge throughout the set
exactly when each segment admits its own such charges (4.2.8). -/
theorem segments_iff (hS : Convex ℝ S) (hv : AffineValues S v)
    (cont : ∀ a, Continuous (fun t => v t a)) :
    Implementable (restricted S v g) ↔
      ∀ a ∈ S, ∀ b ∈ S, Implementable (restricted (segment ℝ a b) v g) := by
  rw [saks_yu hS hv cont]
  constructor
  · exact fun h _ ha _ hb => implements_iff.mpr (h.segment_prices hS hv ha hb)
  · intro h a ha b hb
    obtain ⟨_, hp⟩ := implements_iff.mp (h _ ha _ hb)
    exact hp.pairwise a (left_mem_segment _ _ _) b (right_mem_segment _ _ _)

end
end Vohra.IC.Geometry
