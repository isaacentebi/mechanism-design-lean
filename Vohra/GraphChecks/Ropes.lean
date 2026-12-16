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

/-- With real node positions on a line and equal-length reverse arcs for
every arc, the directed dual inequalities are exactly the rope constraints. -/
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

/-- On the arrows in Figure 3.3 with unit lengths, source 1 and sink 3,
the directed dual allows drop 2, whereas absolute rope constraints allow
at most 1 because the return arrow 3→1 also holds the ends together. -/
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

/-- On the same directed graph the inequality for arc 1→2 bounds node 2,
and a zero entry for missing arc 1→3 cannot bound the optimal sink price. -/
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
