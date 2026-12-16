module

public import Vohra.GraphChecks.Directed
public import Vohra.GraphChecks.Prices
public import Vohra.FlowFigures.Interpretations

@[expose] public section

/-! Section 3.4.1. A rope on a vertical line bounds the absolute distance
between its ends. The directed dual bounds only the rise in the arc's
direction. All claims below are about these two systems of inequalities. -/

namespace Vohra.GraphChecks
open Network Quiver FlowFigures
noncomputable section

variable {V : Type} [Quiver V] {w : V → V → ℝ} {u : V → ℝ}

def Rope (w : V → V → ℝ) (u : V → ℝ) :=
  ∀ ⦃i j : V⦄, (i ⟶ j) → |u j - u i| ≤ w i j

def ropeDrops (w : V → V → ℝ) (s t : V) :=
  {d | ∃ u, Rope w u ∧ u s = 0 ∧ u t = d}

/-- For real vertex positions on a line, if every arc has a reverse arc with the same real
bound, limiting the increase along each arc to its bound is equivalent to limiting the
absolute distance between its ends to that bound. -/
theorem rope_iff (symm : ∀ ⦃i j : V⦄, (i ⟶ j) → Nonempty (j ⟶ i) ∧ w j i = w i j) :
    Rope w u ↔ Potential w u := by
  constructor
  · intro h i j e
    exact (le_abs_self _).trans (h e)
  intro h i j e
  obtain ⟨⟨rev⟩,eq⟩ := symm e
  exact abs_le.mpr ⟨by linarith [h rev], h e⟩

namespace Figures
open Vertex

/-- All four arcs of Figure 3.3 have unit cost here. The entry for the
absent arc 1→3 is arbitrary and does not affect the dual constraints. -/
def unitCost (i j : Vertex) : ℝ := if i = one ∧ j = three then 0 else 1

def height (b c : ℝ) : Vertex → ℝ
  | one => 0
  | two => b
  | three => c
  | four => 0

/-- With only arcs 1→2, 2→3, 3→1 and 2→1 of unit length and vertex 1 fixed at zero, the
greatest drop to vertex 3 is one under absolute distance bounds and two under directed
bounds, where drops (0,1,2,0) minimize any fixed height minus the drop to vertex 3. -/
theorem rope_gap :
    IsGreatest (prices unitCost one three) 2 ∧
    IsGreatest (ropeDrops unitCost one three) 1 ∧
    ∀ h, leastEnergy unitCost one three h (height 1 2) := by
  have p : Potential unitCost (height 1 2) := by
    intro i j e
    cases e <;> norm_num [height,unitCost]
  have r : Rope unitCost (height 0 1) := by
    intro i j e
    cases e <;> norm_num [height,unitCost]
  have upper (u : Vertex → ℝ) (hu : Potential unitCost u) (hs : u one = 0) : u three ≤ 2 := by
    have le := hu.bound directed123
    norm_num [directed123, unitCost, hs] at le
    exact le
  refine ⟨⟨⟨_,p,rfl,rfl⟩, ?_⟩, ⟨⟨_,r,rfl,rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨u,hu,hs,rfl⟩
    exact upper u hu hs
  · rintro _ ⟨u,hu,hs,rfl⟩
    have le := hu Arc.a31
    simp [unitCost,hs] at le
    exact (le_abs_self _).trans le
  · intro h
    refine ⟨p,rfl,?_⟩
    intro u hu hs
    exact sub_le_sub_left (upper u hu hs) h

/-- With only arcs 1→2, 2→3, 3→1 and 2→1 of unit cost, prices (0,1,2,0) obey every limit on
the price rise along an arc even though the rise from 1 to 3 exceeds the zero entry for
that missing arc. -/
theorem missing_arc :
    Nonempty (one ⟶ two) ∧ ¬Nonempty (one ⟶ three) ∧
    Potential unitCost (height 1 2) ∧
    height 1 2 three > height 1 2 one + unitCost one three := by
  have missing : ¬Nonempty (one ⟶ three) := by rintro ⟨e⟩; cases e
  exact ⟨⟨Arc.a12⟩, missing, (rope_gap.2.2 0).1,
    by norm_num [height,unitCost]⟩

end Figures
end
end Vohra.GraphChecks
