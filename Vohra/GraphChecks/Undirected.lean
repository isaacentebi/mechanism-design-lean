module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! Figures 3.1 and 3.2 use unordered pairs. For trees we use the
undirected convention excluding repeated edges from a simple cycle. -/

namespace Vohra.GraphChecks.Figures
open SimpleGraph

inductive Vertex | one | two | three | four deriving DecidableEq, Fintype, Inhabited
open Vertex

def graph (E : Finset (Sym2 Vertex)) := fromEdgeSet (E : Set (Sym2 Vertex))

instance (E : Finset (Sym2 Vertex)) : DecidableRel (graph E).Adj :=
  fun i j => decidable_of_iff (s(i,j) ∈ E ∧ i ≠ j) (fromEdgeSet_adj (v := i) (w := j) (E : Set (Sym2 Vertex))).symm

def edges : Finset (Sym2 Vertex) := {s(one,two), s(two,three), s(one,three), s(three,four)}
def triangle : Finset (Sym2 Vertex) := {s(one,two), s(two,three), s(one,three)}
def treeEdges : Finset (Sym2 Vertex) := {s(one,two), s(one,three), s(three,four)}

abbrev first := graph edges
abbrev second := graph triangle
abbrev tree := graph treeEdges

def path1234 : first.Walk one four :=
  .cons (v := two) (by decide) (.cons (v := three) (by decide) (.cons (by decide) .nil))

def cycle123 : first.Walk one one :=
  .cons (v := two) (by decide) (.cons (v := three) (by decide) (.cons (by decide) .nil))

/-- In the undirected graph with only edges 1–2, 1–3, 2–3 and 3–4, vertices 3 and 2 have
degrees three and two respectively, 1–2–3–4 is a simple path and 1–2–3–1 is a simple cycle
using distinct edges (Figure 3.1). -/
theorem first_figure :
    first.degree three = 3 ∧ first.degree two = 2 ∧
    path1234.support = [one,two,three,four] ∧ path1234.IsPath ∧
    cycle123.support = [one,two,three,one] ∧ cycle123.IsCycle := by
  have n3 : first.neighborFinset three = {one,two,four} := by
    ext x
    rw [mem_neighborFinset]
    cases x <;> decide
  have n2 : first.neighborFinset two = {one,three} := by
    ext x
    rw [mem_neighborFinset]
    cases x <;> decide
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, n3, n2,
    Walk.isPath_def, Walk.isCycle_def, Walk.isTrail_def]
  exact ⟨by decide, by decide, rfl, by decide, rfl, by decide,
    by simp [cycle123], by decide⟩

private theorem tree_subset : tree ≤ first := by
  intro i j
  cases i <;> cases j <;> decide

private theorem tree_connected : tree.Connected := by
  have a : tree.Adj one two := by decide
  have b : tree.Adj one three := by decide
  have c : tree.Adj three four := by decide
  have walk : ∀ i, tree.Reachable one i
    | one => .refl one
    | two => a.reachable
    | three => b.reachable
    | four => b.reachable.trans c.reachable
  exact ⟨fun i j => (walk i).symm.trans (walk j)⟩

/-- In the undirected graph on vertices 1 through 4 with only edges 1–2, 1–3, 2–3 and 3–4,
removing 2–3 leaves a spanning tree, so the original graph is connected (Figure 3.1). -/
theorem spanning_tree : tree ≤ first ∧ tree.IsTree ∧ first.Connected := by
  have eq : tree.edgeSet = (treeEdges : Set (Sym2 Vertex)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      rw [mem_edgeSet]
      cases i <;> cases j <;> decide
  refine ⟨tree_subset, isTree_iff_connected_and_card.mpr ⟨tree_connected, ?_⟩,
    tree_connected.mono tree_subset⟩
  rw [eq, Finset.coe_sort_coe, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

/-- In the undirected graph on vertices 1 through 4 with only edges 1–2, 1–3 and 2–3,
vertex 4 is isolated and the graph is disconnected (Figure 3.2). -/
theorem second_figure : (∀ i, ¬second.Adj four i) ∧ ¬second.Connected := by
  have miss (i : Vertex) : ¬second.Adj four i := by cases i <;> decide
  refine ⟨miss, ?_⟩
  intro h
  obtain ⟨p⟩ := h.preconnected four one
  cases p with
  | cons e _ => exact miss _ e

def turn : tree.Walk one one := .cons (v := two) (by decide) (.cons (by decide) .nil)

/-- The undirected graph with only edges 1–2, 1–3 and 3–4 on four vertices is a tree, and
its walk 1–2–1 repeats only its endpoint yet fails the distinct-edge requirement for a
trail or cycle. -/
theorem backtrack :
    tree.IsTree ∧ turn.support = [one,two,one] ∧ turn.support.dropLast.Nodup ∧
    ¬turn.IsTrail ∧ ¬turn.IsCycle := by
  rw [Walk.isTrail_def]
  exact ⟨spanning_tree.2.1, rfl, by decide, by decide, spanning_tree.2.1.isAcyclic turn⟩

end Vohra.GraphChecks.Figures
