module

public import Vohra.Network.Finite
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! Page 26 uses a cycle in the sense defined on page 25, namely a closed
walk. The distinction from a simple cycle matters for strong connectivity. -/

namespace Vohra.GraphChecks
open Network Quiver

variable {V : Type} [Quiver V] {i x y : V}

def SimpleCycle (p : Path i i) := 0 < p.length ∧ p.vertices.dropLast.Nodup

/-- Given two vertices on a finite closed walk in any directed graph, there are walks
between them in both directions whose combined length in arcs equals the length of the
original walk. -/
theorem split_closed (p : Path i i) (hx : x ∈ p.vertices) (hy : y ∈ p.vertices) :
    ∃ a : Path x y, ∃ b : Path y x, a.length + b.length = p.length := by
  obtain ⟨l, r, rfl⟩ := p.exists_eq_comp_of_mem_vertices hx
  have hm : y ∈ (r.comp l).vertices := by
    simp only [Path.vertices_comp, List.mem_append] at hy ⊢
    rcases hy with h | h
    · exact .inr (List.dropLast_subset _ h)
    have h' : y ∈ r.vertices.dropLast ++ [i] := by rwa [r.dropLast_append_end_eq]
    rw [List.mem_append, List.mem_singleton] at h'
    rcases h' with h' | rfl
    · exact .inl h'
    · exact .inr l.start_mem_vertices
  obtain ⟨a,b,eq⟩ := (r.comp l).exists_eq_comp_of_mem_vertices hm
  refine ⟨a,b,?_⟩
  rw [← Path.length_comp, ← eq, Path.length_comp, Path.length_comp, Nat.add_comm]

/-- In a directed graph of any size, every vertex can reach every other by a finite walk
exactly when each pair of distinct vertices lies on some finite closed walk, allowing
repeated vertices and arcs. -/
theorem connected_iff_closed :
    Connected V ↔ ∀ x y : V, x ≠ y →
      ∃ i : V, ∃ p : Path i i, x ∈ p.vertices ∧ y ∈ p.vertices := by
  constructor
  · intro h x y _
    obtain ⟨a⟩ := h x y
    obtain ⟨b⟩ := h y x
    exact ⟨x, a.comp b, (a.comp b).start_mem_vertices,
      by rw [Path.vertices_comp]; exact List.mem_append_right _ b.start_mem_vertices⟩
  · intro h x y
    by_cases eq : x = y
    · exact eq ▸ ⟨Path.nil⟩
    obtain ⟨i,p,hx,hy⟩ := h x y eq
    obtain ⟨a, _⟩ := split_closed p hx hy
    exact ⟨a⟩

theorem two_steps (ne : x ≠ y) (miss : ¬Nonempty (x ⟶ y)) (p : Path x y) :
    2 ≤ p.length := by
  cases p with
  | nil => exact (ne rfl).elim
  | cons p e =>
    cases p with
    | nil => exact (miss ⟨e⟩).elim
    | cons => simp

namespace Fork

inductive Vertex | left | hub | right deriving DecidableEq, Fintype
open Vertex

inductive Arc : Vertex → Vertex → Type
  | lh : Arc left hub
  | hl : Arc hub left
  | rh : Arc right hub
  | hr : Arc hub right

instance : Quiver Vertex := ⟨Arc⟩

def toHub : (v : Vertex) → Path v hub
  | left => .cons .nil Arc.lh
  | right => .cons .nil Arc.rh
  | hub => .nil

def fromHub : (v : Vertex) → Path hub v
  | left => .cons .nil Arc.hl
  | right => .cons .nil Arc.hr
  | hub => .nil

/-- On three vertices in a line with an arc each way between neighbors, every vertex can
reach every other but no directed cycle with distinct vertices before the final return
contains both endpoints. -/
theorem no_common_simple_cycle :
    Connected Vertex ∧
    ¬∃ i : Vertex, ∃ p : Path i i, SimpleCycle p ∧
      left ∈ p.vertices ∧ right ∈ p.vertices := by
  refine ⟨fun i j => ⟨(toHub i).comp (fromHub j)⟩, ?_⟩
  rintro ⟨i,p,hp,l,r⟩
  obtain ⟨a,b,eq⟩ := split_closed p l r
  have low := two_steps (by decide : left ≠ right) (by rintro ⟨e⟩; cases e) a
  have high := two_steps (by decide : right ≠ left) (by rintro ⟨e⟩; cases e) b
  have cap := hp.2.length_le_card
  rw [List.length_dropLast, Path.vertices_length,
    show Fintype.card Vertex = 3 by decide] at cap
  omega

end Fork
end Vohra.GraphChecks
