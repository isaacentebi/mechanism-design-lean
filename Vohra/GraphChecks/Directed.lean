module

public import Vohra.GraphChecks.Connections
public import Vohra.GraphChecks.Undirected

@[expose] public section

/-! Figure 3.3 depicts just the first three of the four vertices listed
in the text. Its arrows agree with the displayed set of ordered pairs. -/

namespace Vohra.GraphChecks.Figures
open Network Quiver Vertex

inductive Arc : Vertex → Vertex → Type
  | a12 : Arc one two
  | a23 : Arc two three
  | a31 : Arc three one
  | a21 : Arc two one

instance : Quiver Vertex := ⟨Arc⟩

def directed123 : Path one three := .cons (.cons .nil Arc.a12) Arc.a23

/-- With only arcs 1→2, 2→3, 3→1 and 2→1 on vertices 1 through 4, the sequence 1→2→3 is a
simple directed path and 1→3→2 fails to be a directed walk (Figure 3.3). -/
theorem directed_paths :
    directed123.vertices = [one,two,three] ∧ directed123.vertices.Nodup ∧
    ¬∃ p : Path one two, p.vertices = [one,three,two] := by
  refine ⟨rfl, by decide, ?_⟩
  rintro ⟨p,hp⟩
  have hm : three ∈ p.vertices := by rw [hp]; simp
  obtain ⟨a,b,rfl⟩ := p.exists_eq_comp_of_mem_vertices hm
  have left := two_steps (by decide : one ≠ three) (by rintro ⟨e⟩; cases e) a
  have right := two_steps (by decide : three ≠ two) (by rintro ⟨e⟩; cases e) b
  have length := congrArg List.length hp
  simp only [Path.vertices_length, Path.length_comp, List.length_cons, List.length_nil] at length
  omega

abbrev Shown := {i : Vertex // i ≠ four}

instance : Quiver Shown := ⟨fun i j => Arc i.val j.val⟩

def root : Shown := ⟨one, by decide⟩
def middle : Shown := ⟨two, by decide⟩

def toRoot (i : Shown) : Path i root := by
  obtain ⟨v,h⟩ := i
  cases v with
  | one => exact .nil
  | two => exact .cons .nil Arc.a21
  | three => exact .cons .nil Arc.a31
  | four => exact (h rfl).elim

def fromRoot (i : Shown) : Path root i := by
  obtain ⟨v,h⟩ := i
  cases v with
  | one => exact .nil
  | two => exact .cons .nil Arc.a12
  | three => exact .cons (.cons .nil (show root ⟶ middle from Arc.a12)) Arc.a23
  | four => exact (h rfl).elim

/-- With only arcs 1→2, 2→3, 3→1 and 2→1, the three vertices drawn in Figure 3.3 are
strongly connected while vertex 4 in the printed list is isolated, so the full graph fails
strong connectivity. -/
theorem omitted_vertex :
    Connected Shown ∧ (∀ i, ¬Nonempty (i ⟶ four) ∧ ¬Nonempty (four ⟶ i)) ∧
    ¬Connected Vertex := by
  refine ⟨fun i j => ⟨(toRoot i).comp (fromRoot j)⟩, ?_, ?_⟩
  · intro i
    constructor <;> rintro ⟨e⟩ <;> cases e
  · intro h
    obtain ⟨p⟩ := h one four
    cases p with
    | cons _ e => cases e

end Vohra.GraphChecks.Figures
