module

public import Vohra.FlowFigures.Figure35
public import Vohra.FlowFigures.Decomposition

@[expose] public section

/-! Section 3.3 does not prescribe particular shipments in Figure 3.5.
Here the same feasible flow can split traffic at node three in two ways.
Both include the circulation 1 → 2 → 1. -/

namespace Vohra.FlowFigures.Figure35
open Network Network.Flow Quiver
attribute [local instance] complete
noncomputable section

def realizes (f : Flow Vertex) (l : List (Shipment Vertex)) :=
  assemble l = f ∧ net l = b ∧ ∀ q ∈ l, Piece b q.path ∧ Supported f q.path

private theorem realize {f : Flow Vertex} {l : List (Shipment Vertex)}
    (hf : feasible f) (h : assemble l = f) (hp : ∀ q ∈ l, Piece b q.path) : realizes f l := by
  refine ⟨h,by rw [← balance_assemble,h,hf.2.1],fun q hq => ⟨hp q hq,?_⟩⟩
  rw [← h]
  exact supported_shipment hq

/-- With only arcs 1→2, 1→3, 1→4, 2→1, 2→3, 2→5, 3→4, 3→5 and 4→5, net inflows
(−2,−3,0,4,1) and a single capacity of 3 on 3→4, every nonnegative real flow splits into
finitely many positive shipments along simple supply-to-demand paths and simple cycles
using only its positive arcs. -/
theorem decompose {f : Flow Vertex} (h : feasible f) : ∃ l, realizes f l := by
  obtain ⟨l,he,_,hp⟩ := decomposition h.2.2.1
  rw [h.2.1] at hp
  exact ⟨l,realize h he hp⟩

/-- On arcs 1→2, 1→3, 1→4, 2→1, 2→3, 2→5, 3→4, 3→5 and 4→5 in that order, the signed vector
(−2,0,4,0,0,1,0,0,0) gives net inflows (−2,−3,0,4,1) and obeys the capacity of 3 on 3→4 but
admits no finite decomposition into positive shipments along directed walks. -/
theorem signed_example :
    let z : Fin 9 → ℝ := ![-2,0,4,0,0,1,0,0,0]
    N.mulVec z = b ∧ z 6 ≤ 3 ∧ ¬ ∃ l, assemble l = table edge z := by
  intro z
  refine ⟨(equations_iff z).mpr ?_,?_,?_⟩
  · norm_num [equations,z]
  · norm_num [z]
  · rintro ⟨l,h⟩
    have hu := assemble_nn l (edge 0).1 (edge 0).2
    rw [h,read_entry distinct] at hu
    norm_num [z] at hu

def sample : Fin 9 → ℝ := ![1,1,1,1,3,0,3,1,0]

def oneArc (i j : Vertex) : Route i j := .cons .nil ()
def twoArcs (i j k : Vertex) : Route i k := .cons (oneArc i j) ()

def first : List (Shipment Vertex) :=
  [⟨n1,n4,oneArc n1 n4,1,by norm_num⟩,
   ⟨n1,n4,twoArcs n1 n3 n4,1,by norm_num⟩,
   ⟨n2,n4,twoArcs n2 n3 n4,2,by norm_num⟩,
   ⟨n2,n5,twoArcs n2 n3 n5,1,by norm_num⟩,
   ⟨n1,n1,twoArcs n1 n2 n1,1,by norm_num⟩]

def second : List (Shipment Vertex) :=
  [⟨n1,n4,oneArc n1 n4,1,by norm_num⟩,
   ⟨n1,n5,twoArcs n1 n3 n5,1,by norm_num⟩,
   ⟨n2,n4,twoArcs n2 n3 n4,3,by norm_num⟩,
   ⟨n1,n1,twoArcs n1 n2 n1,1,by norm_num⟩]

private theorem sample_ok : feasible (table edge sample) := by
  rw [feasible_iff]
  refine ⟨?_,?_,?_⟩
  · norm_num [equations,sample]
  · intro a
    fin_cases a <;> norm_num [sample]
  · norm_num [sample]

private theorem first_ok : realizes (table edge sample) first := by
  apply realize sample_ok
  · funext i j
    simp [first,assemble,oneArc,twoArcs,table,Fin.sum_univ_succ,edge,sample]
    ring
  · intro q hq
    simp [first] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Piece,oneArc,twoArcs,b,n1,n2,n3,n4,n5,Path.vertices]

private theorem second_ok : realizes (table edge sample) second := by
  apply realize sample_ok
  · funext i j
    simp [second,assemble,oneArc,twoArcs,table,Fin.sum_univ_succ,edge,sample]
    ring
  · intro q hq
    simp [second] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      norm_num [Piece,oneArc,twoArcs,b,n1,n2,n3,n4,n5,Path.vertices]

/-- On arcs 1→2, 1→3, 1→4, 2→1, 2→3, 2→5, 3→4, 3→5 and 4→5 in that order, the nonnegative
vector (1,1,1,1,3,0,3,1,0) meets net inflows (−2,−3,0,4,1), fills the sole capacity of 3 on
3→4 and admits both a five-shipment split using 1→3→4 and a four-shipment split avoiding
that route, all shipments positive. -/
theorem nonunique :
    feasible (table edge sample) ∧ table edge sample n3 n4 = 3 ∧
    realizes (table edge sample) first ∧ realizes (table edge sample) second ∧
    first.length = 5 ∧ second.length = 4 ∧
    (∃ q ∈ first, 0 < incidence q.path n1 n3 ∧ 0 < incidence q.path n3 n4) ∧
    ¬ ∃ q ∈ second, 0 < incidence q.path n1 n3 ∧ 0 < incidence q.path n3 n4 := by
  refine ⟨sample_ok,read_entry distinct sample 6,first_ok,second_ok,rfl,rfl,?_,?_⟩
  · refine ⟨⟨n1,n4,twoArcs n1 n3 n4,1,by norm_num⟩,by simp [first],?_⟩
    norm_num [oneArc,twoArcs,pulse,n1,n3,n4]
  · rintro ⟨q,hq,ha,hb⟩
    simp [second] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      norm_num [oneArc,twoArcs,pulse,n1,n2,n3,n4,n5] at ha
    norm_num [oneArc,twoArcs,pulse,n1,n2,n3,n4,n5] at hb

end
end Vohra.FlowFigures.Figure35
