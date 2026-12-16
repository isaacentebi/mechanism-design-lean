module

public import Vohra.FlowFigures.Incidence
public import Vohra.FlowChecks.Extreme
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! Figure 3.4 on pages 26–28. The diagonal points from x to y and
has cost three. Paths in the quiver can traverse only the five drawn arcs. -/

namespace Vohra.FlowFigures.Figure34
open Network Network.Flow Quiver
noncomputable section

inductive Vertex | s | x | y | t deriving DecidableEq, Fintype
open Vertex

inductive Arc : Vertex → Vertex → Type
  | sx : Arc s x
  | sy : Arc s y
  | xy : Arc x y
  | xt : Arc x t
  | yt : Arc y t

instance : Quiver Vertex := ⟨Arc⟩

def edge : Fin 5 → Vertex × Vertex := ![(s,x),(s,y),(x,y),(x,t),(y,t)]

def w : Flow Vertex
  | s,x => 1
  | s,y => 5
  | x,y => 3
  | x,t => 8
  | y,t => 12
  | _,_ => 0

def N : Matrix Vertex (Fin 5) ℝ := Matrix.of fun i =>
  match i with
  | s => ![-1,-1,0,0,0]
  | x => ![1,0,-1,-1,0]
  | y => ![0,1,1,0,-1]
  | t => ![0,0,0,1,1]

/-- The five directed arcs of Figure 3.4 are distinct. -/
theorem distinct : Function.Injective edge := by
  show ∀ a b, edge a = edge b → a = b
  decide

/-- A traversal is permitted by the Figure 3.4 quiver exactly when the corresponding
ordered pair occurs in the five-column list. -/
theorem present (i j : Vertex) : arcs Vertex i j ↔ ∃ a, edge a = (i,j) := by
  constructor
  · rintro ⟨e⟩
    cases e <;> decide
  · rintro ⟨a,h⟩
    have e : arcs Vertex (edge a).1 (edge a).2 := by
      fin_cases a
      · exact ⟨Arc.sx⟩
      · exact ⟨Arc.sy⟩
      · exact ⟨Arc.xy⟩
      · exact ⟨Arc.xt⟩
      · exact ⟨Arc.yt⟩
    rw [h] at e
    exact e

/-- In the order sx, sy, xy, xt, yt on page 26 these are the incidence matrix and
the five costs displayed in Figure 3.4. -/
theorem data : matrix edge = N ∧ entries edge w = ![1,5,3,8,12] := by
  constructor
  · ext i a
    cases i <;> fin_cases a <;> norm_num [matrix,N,edge,demand]
  · funext a
    fin_cases a <;> rfl

def viaX : Path s t := .cons (.cons .nil Arc.sx) Arc.xt
def viaXY : Path s t := .cons (.cons (.cons .nil Arc.sx) Arc.xy) Arc.yt
def viaY : Path s t := .cons (.cons .nil Arc.sy) Arc.yt

private theorem toS (p : Path s s) : p = .nil := by
  cases p with
  | nil => rfl
  | cons p e => cases e

private theorem toX (p : Path s x) : p = .cons .nil Arc.sx := by
  cases p with
  | cons p e =>
    cases e
    rw [toS p]

/-- Every directed walk from s to t in Figure 3.4 is one of the three simple paths
through x, through x then y, or through y alone. -/
theorem paths (p : Path s t) : p = viaX ∨ p = viaXY ∨ p = viaY := by
  cases p with
  | cons p e =>
    cases e with
    | xt => rw [toX p]; exact .inl rfl
    | yt =>
      cases p with
      | cons p e =>
        cases e with
        | sy => rw [toS p]; exact .inr (.inr rfl)
        | xy => rw [toX p]; exact .inr (.inl rfl)

/-- Every directed walk from s to t in Figure 3.4 visits each vertex at most once. -/
theorem simple (p : Path s t) : p.vertices.Nodup := by
  rcases paths p with rfl | rfl | rfl <;> decide

/-- The three s-to-t path costs in Figure 3.4 are 9, 16 and 17 respectively. -/
theorem costs : cost w viaX = 9 ∧ cost w viaXY = 16 ∧ cost w viaY = 17 := by
  norm_num [viaX,viaXY,viaY,w]

/-- In Figure 3.4 every s-to-t walk costs at least nine and equality forces s → x → t. -/
theorem shortest (p : Path s t) : 9 ≤ cost w p ∧ (cost w p = 9 ↔ p = viaX) := by
  rcases paths p with rfl | rfl | rfl
  · simp [costs.1]
  · have hn : viaXY ≠ viaX := by
      intro h
      have e := congrArg (cost w) h
      linarith [costs.1,costs.2.1]
    norm_num [costs.2.1,hn]
  · have hn : viaY ≠ viaX := by
      intro h
      have e := congrArg (cost w) h
      linarith [costs.1,costs.2.2]
    norm_num [costs.2.2,hn]

def unit := unitPoly (arcs Vertex) s t

def route (p : Path s t) := incidence (forget p)

/-- The extreme points of Figure 3.4's nonnegative uncapacitated real unit-flow
polyhedron are the three individual route vectors. -/
theorem extremes (f : Flow Vertex) :
    f ∈ unit.extremePoints ℝ ↔ f = route viaX ∨ f = route viaXY ∨ f = route viaY := by
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := (extreme_iff_simple_path (by decide : s ≠ t)).mp h
    rcases paths p with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl) <;> exact simple_path_extreme _ (simple _)

end
end Vohra.FlowFigures.Figure34
