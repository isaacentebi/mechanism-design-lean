module

public import Vohra.FlowRays.Recession
public import Mathlib.RingTheory.Finiteness.Defs

@[expose] public section

/-! Simple cycles give a finite generating set even when several traversals
of the same cycle start at different vertices. -/

namespace Vohra.Network.Flow
open Quiver
attribute [local instance] complete
noncomputable section

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {x : Flow V}

/-- Incidence tables of nonempty directed cycles with no repetition before
returning to their start. A single allowed loop is such a cycle. -/
def cycleVectors (E : V → V → Prop) : Set (Flow V) :=
  {u | ∃ v, ∃ p : Route v v, 0 < p.length ∧ p.vertices.dropLast.Nodup ∧
    (∀ i j, ¬ E i j → incidence p i j = 0) ∧ u = incidence p}

theorem cycleVectors_nonzero (hx : x ∈ cycleVectors E) : x ≠ 0 := by
  obtain ⟨_,p,hp,hn,_,rfl⟩ := hx
  obtain ⟨i,j,hij⟩ := Piece.used (b := 0) (p := p) (.inr ⟨rfl,hp,hn⟩)
  intro h
  simp [h] at hij

theorem Supported.allowed {a b : V} {p : Route a b} (hp : Supported x p)
    (hx : ∀ i j, ¬ E i j → x i j = 0) :
    ∀ i j, ¬ E i j → incidence p i j = 0 := by
  intro i j he
  exact (inc_nn p i j).eq_or_lt.elim Eq.symm fun h => ((hp i j h).ne' (hx i j he)).elim

theorem shipment_supported {l : List (Shipment V)} {q : Shipment V} (hq : q ∈ l) :
    Supported (assemble l) q.path := by
  induction l with
  | nil => simp at hq
  | cons u l ih =>
    intro i j h
    change 0 < u.amount * incidence u.path i j + assemble l i j
    rcases List.mem_cons.mp hq with rfl | hq
    · exact add_pos_of_pos_of_nonneg (mul_pos q.positive h) (assemble_nn l i j)
    exact add_pos_of_nonneg_of_pos (mul_nonneg u.positive.le (inc_nn u.path i j)) (ih hq i j h)

variable [Fintype V] {s t : V}

omit [DecidableEq V] in
theorem binary_finite : {x : Flow V | ∀ i j, x i j = 0 ∨ x i j = 1}.Finite := by
  apply (Set.finite_range (fun b : V → V → Bool =>
    (fun i j => if b i j then 1 else 0 : Flow V))).subset
  intro x hx
  refine ⟨fun i j => decide (x i j = 1),?_⟩
  funext i j
  rcases hx i j with h | h <;> simp [h]

omit [Fintype V] in
theorem cycleVectors_binary (hx : x ∈ cycleVectors E) (i j : V) :
    x i j = 0 ∨ x i j = 1 := by
  obtain ⟨_,p,_,hn,_,rfl⟩ := hx
  rw [← indicator_eq_incidence p hn]
  unfold arcIndicator
  split <;> simp

/-- A finite directed network has only finitely many distinct sets of arcs forming a simple
directed cycle, including allowed self-loops. -/
theorem cycleVectors_finite (E : V → V → Prop) : (cycleVectors E).Finite :=
  binary_finite.subset fun _ hx => cycleVectors_binary hx

theorem cycleVectors_subset_circulations :
    cycleVectors E ⊆ (circulations E : Set (Flow V)) := by
  rintro _ ⟨_,p,_,_,he,rfl⟩
  exact ⟨fun i j => inc_nn p i j,balance_cycle p,he⟩

/-- Any nonnegative real flow that vanishes off the allowed arcs of a finite directed
network splits into finitely many positive shipments along simple supply-to-demand paths
and simple directed cycles using only allowed arcs. -/
theorem decomposition_allowed (hx : 0 ≤ x) (he : ∀ i j, ¬ E i j → x i j = 0) :
    ∃ l : List (Shipment V), assemble l = x ∧ ∀ q ∈ l, Piece (balance x) q.path ∧
      ∀ i j, ¬ E i j → incidence q.path i j = 0 := by
  obtain ⟨l,rfl,_,hp⟩ := decomposition hx
  exact ⟨l,rfl,fun _ h => ⟨hp _ h,(shipment_supported h).allowed he⟩⟩

/-- In a finite directed network the nonnegative real flows on allowed arcs that balance
inflow and outflow everywhere are exactly the finite sums of nonnegative amounts sent
around simple directed cycles, including allowed loops. -/
theorem circulations_hull (E : V → V → Prop) :
    circulations E = PointedCone.hull ℝ (cycleVectors E) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr cycleVectors_subset_circulations)
  intro x hx
  obtain ⟨l,hl,hp⟩ := decomposition_allowed hx.1 hx.2.2
  rw [hx.2.1] at hp
  rw [← hl,assemble]
  apply list_sum_mem
  intro y hy
  obtain ⟨⟨a,b,p,r,hr⟩,hq,rfl⟩ := List.mem_map.mp hy
  obtain ⟨h,he⟩ := hp _ hq
  change Piece 0 p at h
  rcases h with ⟨_,h,_⟩ | ⟨rfl,h,hn⟩
  · exact (lt_irrefl _ h).elim
  exact PointedCone.smul_mem _ hr.le (PointedCone.subset_hull ⟨a,p,h,hn,he,rfl⟩)

/-- If a finite directed network without capacity limits admits a nonnegative real unit
flow between the given endpoints, the finitely many simple directed cycles on allowed arcs
generate its entire recession cone by nonnegative sums. -/
theorem recession_finitely_generated (hne : (unitPoly E s t).Nonempty) :
    recession (unitPoly E s t) = PointedCone.hull ℝ (cycleVectors E) ∧
      (recession (unitPoly E s t)).FG := by
  rw [recession_unitPoly hne,circulations_hull]
  exact ⟨rfl,Submodule.fg_def.mpr ⟨_,cycleVectors_finite E,rfl⟩⟩

end
end Vohra.Network.Flow
