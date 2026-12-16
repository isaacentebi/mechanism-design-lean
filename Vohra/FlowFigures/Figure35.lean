module

public import Vohra.FlowFigures.Incidence

@[expose] public section

/-! Figure 3.5. We number rows and columns from zero in Lean, so n1
is row zero and the only capacity bound is on column six, arc 3 → 4.
Page 28 specifies quantities and one capacity but gives no prices. -/

namespace Vohra.FlowFigures.Figure35
open Network Network.Flow
noncomputable section

abbrev Vertex := Fin 5
abbrev n1 : Vertex := 0
abbrev n2 : Vertex := 1
abbrev n3 : Vertex := 2
abbrev n4 : Vertex := 3
abbrev n5 : Vertex := 4

def edge : Fin 9 → Vertex × Vertex :=
  ![(n1,n2),(n1,n3),(n1,n4),(n2,n1),(n2,n3),(n2,n5),(n3,n4),(n3,n5),(n4,n5)]

def b : Vertex → ℝ := ![-2,-3,0,4,1]

def N : Matrix Vertex (Fin 9) ℝ := Matrix.of ![
  ![-1,-1,-1, 1, 0, 0, 0, 0, 0],
  ![ 1, 0, 0,-1,-1,-1, 0, 0, 0],
  ![ 0, 1, 0, 0, 1, 0,-1,-1, 0],
  ![ 0, 0, 1, 0, 0, 0, 1, 0,-1],
  ![ 0, 0, 0, 0, 0, 1, 0, 1, 1]]

def equations (z : Fin 9 → ℝ) :=
  -z 0 - z 1 - z 2 + z 3 = -2 ∧
   z 0 - z 3 - z 4 - z 5 = -3 ∧
   z 1 + z 4 - z 6 - z 7 = 0 ∧
   z 2 + z 6 - z 8 = 4 ∧
   z 5 + z 7 + z 8 = 1

def admissible (z : Fin 9 → ℝ) := equations z ∧ 0 ≤ z ∧ z 6 ≤ 3

def feasible (f : Flow Vertex) :=
  OnArcs edge f ∧ balance f = b ∧ 0 ≤ f ∧ f n3 n4 ≤ 3

/-- The nine directed arcs on page 28 are distinct, including the two opposite directions
between sources one and two. -/
theorem distinct : Function.Injective edge := by
  show ∀ a c, edge a = edge c → a = c
  decide

/-- With net inflows (−2,−3,0,4,1) at vertices 1 through 5, vertices 1 and 2 supply five
units in total, vertex 3 balances incoming and outgoing flow and vertices 4 and 5 demand
five units in total. -/
theorem roles (i : Vertex) :
    (b i < 0 ↔ i = n1 ∨ i = n2) ∧ (b i = 0 ↔ i = n3) ∧
    (0 < b i ↔ i = n4 ∨ i = n5) ∧ -b n1 - b n2 = 5 ∧ b n4 + b n5 = 5 := by
  fin_cases i <;> norm_num [b,n1,n2,n3,n4,n5]

/-- With columns ordered 1→2, 1→3, 1→4, 2→1, 2→3, 2→5, 3→4, 3→5 and 4→5, the printed
five-by-nine matrix on page 28 has exactly −1 at each arc’s tail, 1 at its head and zero
elsewhere. -/
theorem matrix_correct : matrix edge = N := by
  ext i a
  fin_cases i <;> fin_cases a <;> norm_num [matrix,N,edge,demand,n1,n2,n3,n4,n5]

/-- For arbitrary real quantities on arcs 1→2, 1→3, 1→4, 2→1, 2→3, 2→5, 3→4, 3→5 and 4→5 in
that order, multiplying by the matrix on page 28 gives the five expressions for inflow
minus outflow at vertices 1 through 5. -/
theorem rows (z : Fin 9 → ℝ) :
    N.mulVec z = ![-z 0 - z 1 - z 2 + z 3, z 0 - z 3 - z 4 - z 5,
      z 1 + z 4 - z 6 - z 7, z 2 + z 6 - z 8, z 5 + z 7 + z 8] := by
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec,dotProduct,N,Fin.sum_univ_succ] <;> ring

/-- For any real vector of flows on 1→2, 1→3, 1→4, 2→1, 2→3, 2→5, 3→4, 3→5 and 4→5 in that
order, the matrix equation on page 28 holds exactly when the five individual balance
equations give net inflows (−2,−3,0,4,1). -/
theorem equations_iff (z : Fin 9 → ℝ) : N.mulVec z = b ↔ equations z := by
  rw [rows]
  constructor
  · intro h
    exact ⟨congrFun h 0,congrFun h 1,congrFun h 2,congrFun h 3,congrFun h 4⟩
  · rintro ⟨h1,h2,h3,h4,h5⟩
    rw [h1,h2,h3,h4,h5]
    rfl

/-- With only arcs 1→2, 1→3, 1→4, 2→1, 2→3, 2→5, 3→4, 3→5 and 4→5, net inflows
(−2,−3,0,4,1) and a single capacity of 3 on 3→4, a real vector in the listed order gives a
feasible flow exactly when it satisfies the five printed balances, nonnegativity and the
capacity bound. -/
theorem feasible_iff (z : Fin 9 → ℝ) : feasible (table edge z) ↔ admissible z := by
  have hc : table edge z n3 n4 = z 6 := read_entry distinct z 6
  rw [feasible,balance_table,matrix_correct,equations_iff,table_nonneg distinct,hc]
  exact ⟨fun h => h.2,fun h => ⟨onArcs _ _,h⟩⟩

/-- With only arcs 1→2, 1→3, 1→4, 2→1, 2→3, 2→5, 3→4, 3→5 and 4→5, net inflows
(−2,−3,0,4,1) and a single capacity of 3 on 3→4, the feasible nonnegative real flow tables
correspond one-to-one with vectors in the listed arc order satisfying the five balances and
the same bounds. -/
theorem vector_iff (f : Flow Vertex) :
    feasible f ↔ ∃! z, admissible z ∧ table edge z = f := by
  constructor
  · intro h
    have e := table_entries distinct h.1
    refine ⟨entries edge f,⟨(feasible_iff _).mp (e.symm ▸ h),e⟩,?_⟩
    intro z hz
    funext a
    rw [← hz.2,entries,read_entry distinct]
  · rintro ⟨z,⟨hz,rfl⟩,_⟩
    exact (feasible_iff _).mpr hz

end
end Vohra.FlowFigures.Figure35
