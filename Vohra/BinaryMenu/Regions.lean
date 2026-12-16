module

public import Vohra.BinaryMenu.Arcs

@[expose] public section

/-! Page 45, equation (4.10). The interior is taken in the ambient space
of value vectors. A cell compares only outcomes in the rule's range. -/

namespace Vohra.BinaryMenu
open Set IC
noncomputable section

variable {T A : Type} {v : T → A → ℝ} {g : T → A} {a b : A} {x : A → ℝ} {t : T}

/-- The book's Q for a, with no cell assigned to an unavailable outcome. -/
def cell (v : T → A → ℝ) (g : T → A) (a : A) : Set (A → ℝ) :=
  {x | a ∈ range g ∧ ∀ b ∈ range g \ {a}, outcomeArc v g b a ≤ x a - x b}

/-- For any real values and rule, an outcome that no report obtains has an empty cell. -/
theorem cell_empty (ha : a ∉ range g) : cell v g a = ∅ := by
  ext
  simp [cell, ha]

private theorem cell_eq (ha : a ∈ range g) :
    cell v g a = ⋂ b ∈ range g \ {a}, {x : A → ℝ | outcomeArc v g b a ≤ x a - x b} := by
  ext
  simp only [cell, mem_ofPred_eq, ha, true_and, mem_iInter]

/-- With finitely many attainable outcomes, the region for each attainable outcome a is a closed
convex polyhedron defined by requiring a’s value minus each attainable rival’s value to be at
least the cost of the step from that rival to a (4.10). -/
theorem polyhedron (hf : (range g).Finite) (ha : a ∈ range g) :
    (range g \ {a}).Finite ∧
    cell v g a = ⋂ b ∈ range g \ {a}, {x : A → ℝ | outcomeArc v g b a ≤ x a - x b} ∧
    IsClosed (cell v g a) ∧ Convex ℝ (cell v g a) := by
  refine ⟨hf.sdiff, cell_eq ha, ?_⟩
  rw [cell_eq ha]
  constructor
  · exact isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_apply a).sub (continuous_apply b))
  · exact convex_iInter₂ fun b _ => convex_halfSpace_ge
      (LinearMap.proj (R := ℝ) (φ := fun _ : A => ℝ) a - LinearMap.proj b).isLinear _

private theorem interior_halfspace (ba : b ≠ a) (c : ℝ) :
    interior {y : A → ℝ | c ≤ y a - y b} = {y | c < y a - y b} := by
  classical
  refine Subset.antisymm ?_ (interior_maximal (fun y h => (show c < y a - y b from h).le)
    (isOpen_lt continuous_const ((continuous_apply a).sub (continuous_apply b))))
  intro y hy
  let f (z : ℝ) := Function.update y a z
  have cont : Continuous f := continuous_const.update _ continuous_id
  have sub : f ⁻¹' {w : A → ℝ | c ≤ w a - w b} ⊆ Ici (c + y b) := by
    intro z hz
    simpa [f, Function.update_of_ne ba, le_sub_iff_add_le] using hz
  have mem : y a ∈ interior (Ici (c + y b)) := by
    apply interior_mono sub
    apply preimage_interior_subset_interior_preimage cont
    simpa [f] using hy
  simpa only [interior_Ici, mem_Ioi, mem_ofPred_eq, lt_sub_iff_add_lt] using mem

/-- With finitely many offered outcomes, a value vector lies in the ambient
interior of a cell exactly when the outcome is offered and every comparison
against another offered outcome is strict. -/
theorem interior_iff (hf : (range g).Finite) :
    x ∈ interior (cell v g a) ↔
      a ∈ range g ∧ ∀ b ∈ range g \ {a}, outcomeArc v g b a < x a - x b := by
  by_cases ha : a ∈ range g
  · rw [cell_eq ha, (hf.sdiff (t := {a})).interior_biInter]
    simp only [mem_iInter, ha, true_and]
    exact forall_congr' fun b => forall_congr' fun hb => by
      rw [interior_halfspace (show b ≠ a from hb.2)]
      rfl
  · simp [cell_empty ha, ha]

/-- Under the pairwise test for arbitrary real private values, each type's
value vector belongs to the cell of its assigned outcome. -/
theorem assigned_mem (h : Geometry.Pairwise univ v g) (ht : g t = a) : v t ∈ cell v g a :=
  ⟨⟨t, ht⟩, fun _ hb => (arc_bounds h hb.1 ht).1⟩

/-- For arbitrary real private values passing the pairwise test, the interior
of an outcome's cell is disjoint from every distinct outcome's whole cell. -/
theorem interior_disjoint (h : Geometry.Pairwise univ v g) (ba : b ≠ a) :
    Disjoint (interior (cell v g a)) (cell v g b) := by
  refine disjoint_left.mpr ?_
  intro y hy hz
  have ha := (interior_subset hy).1
  have sub : cell v g a ⊆ {w | outcomeArc v g b a ≤ w a - w b} :=
    fun _ hw => hw.2 b ⟨hz.1, ba⟩
  have strict := interior_mono sub hy
  rw [interior_halfspace ba, mem_ofPred_eq] at strict
  linarith [hz.2 a ⟨ha, ba.symm⟩, (pairwise_iff_arcs.mp h a ha b hz.1).2]

/-- For any private values passing the pairwise test and finitely many offered
outcomes, a cell has nonempty ambient interior exactly when its outcome is offered. -/
theorem interior_nonempty_iff (hf : (range g).Finite) (h : Geometry.Pairwise univ v g) :
    (interior (cell v g a)).Nonempty ↔ a ∈ range g := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    exact (interior_subset hx).1
  · rintro ⟨s, hs⟩
    refine ⟨Function.update (v s) a (v s a + 1), (interior_iff hf).mpr ⟨⟨s, hs⟩, ?_⟩⟩
    intro b hb
    rw [Function.update_self, Function.update_of_ne (show b ≠ a from hb.2)]
    linarith [(assigned_mem h hs).2 b hb]

/-- On any set of real private value vectors where no two types gain in total by swapping
outcomes, all types assigned an outcome lie in its region of value differences and every feasible
type in the region’s interior in the full vector space must receive that outcome (corrected 4.10). -/
theorem regions {S : Set (A → ℝ)} {f : (A → ℝ) → A}
    (h : Geometry.Pairwise S (fun y i => y i) f) (a : A) :
    let Q := cell (fun y : S => y.val) (S.domRestrict f) a
    {y | y ∈ S ∧ f y = a} ⊆ Q ∧ S ∩ interior Q ⊆ {y | y ∈ S ∧ f y = a} := by
  have pair : Geometry.Pairwise univ (fun y : S => y.val) (S.domRestrict f) :=
    fun s _ t _ => h _ s.property _ t.property
  constructor
  · rintro y ⟨hy, eq⟩
    exact assigned_mem (t := (⟨y, hy⟩ : S)) (a := a) pair eq
  · rintro y ⟨hy, inside⟩
    refine ⟨hy, ?_⟩
    by_contra ne
    exact disjoint_left.mp (interior_disjoint pair ne) inside
      (assigned_mem (t := (⟨y, hy⟩ : S)) (a := f y) pair rfl)

end
end Vohra.BinaryMenu
