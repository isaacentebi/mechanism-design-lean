module

public import Vohra.FlowFigures.Figure34

@[expose] public section

/-! Figure 3.4 as a real unit-flow problem. The three route amounts
can be read from arcs xt, xy and sy, each used by just one route. -/

namespace Vohra.FlowFigures.Figure34
open Network Network.Flow Vertex
noncomputable section

/-- For real flows on only arcs s→x, s→y, x→y, x→t and y→t, the four balance equations for
one unit from s to t hold exactly when s sends one unit and inflow equals outflow at x and
y. -/
theorem conservation (z : Fin 5 → ℝ) :
    N.mulVec z = demand s t ↔ z 0 + z 1 = 1 ∧ z 0 = z 2 + z 3 ∧ z 4 = z 1 + z 2 := by
  constructor
  · intro h
    have hs := congrFun h s
    have hx := congrFun h x
    have hy := congrFun h y
    norm_num [Matrix.mulVec,dotProduct,N,demand,Fin.sum_univ_succ] at hs hx hy
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨hs,hx,hy⟩
    funext i
    cases i <;> norm_num [Matrix.mulVec,dotProduct,N,demand,Fin.sum_univ_succ] <;> linarith

/-- With only arcs s→x, s→y, x→y, x→t and y→t and no capacity limits, a real flow vector
gives a feasible unit flow from s to t exactly when all entries are nonnegative, s sends
one unit and inflow equals outflow at x and y. -/
theorem unit_iff (z : Fin 5 → ℝ) :
    table edge z ∈ unit ↔
      0 ≤ z ∧ z 0 + z 1 = 1 ∧ z 0 = z 2 + z 3 ∧ z 4 = z 1 + z 2 := by
  have hoff (i j : Vertex) (hn : ¬ arcs Vertex i j) : table edge z i j = 0 :=
    onArcs _ _ _ _ (not_exists.mp (mt (present i j).mpr hn))
  change 0 ≤ table edge z ∧ balance (table edge z) = demand s t ∧ _ ↔ _
  rw [table_nonneg distinct,balance_table,data.1,conservation]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hoff⟩⟩

private theorem supported {f : Flow Vertex} (h : f ∈ unit) : OnArcs edge f :=
  fun i j he => h.2.2 i j (fun ha => not_exists.mpr he ((present i j).mp ha))

def mixture (a b c : ℝ) := a • route viaX + b • route viaXY + c • route viaY

/-- With only arcs s→x, s→y, x→y, x→t and y→t costing 1, 5, 3, 8 and 12 respectively, real
amounts a, b and c on s→x→t, s→x→y→t and s→y→t give arc loads (a+b,c,b,a,b+c) in that order
and cost 9a+16b+17c. -/
theorem route_amounts (a b c : ℝ) :
    entries edge (mixture a b c) = ![a+b,c,b,a,b+c] ∧
    expense w (mixture a b c) = 9*a + 16*b + 17*c := by
  constructor
  · funext i
    fin_cases i <;>
      simp [entries,edge,mixture,route,viaX,viaXY,viaY,forget,pulse]
  · unfold mixture route
    rw [expense_add,expense_add,expense_smul,expense_smul,expense_smul,
      expense_inc,expense_inc,expense_inc,cost_forget,cost_forget,cost_forget,
      costs.1,costs.2.1,costs.2.2]
    ring

private theorem table_mixture (a b c : ℝ) :
    table edge ![a+b,c,b,a,b+c] = mixture a b c := by
  rw [← (route_amounts a b c).1]
  apply table_entries distinct
  intro i j he
  have hz (p : Quiver.Path s t) : route p i j = 0 := supported (path_feasible p) i j he
  simp [mixture,hz]

/-- With only arcs s→x, s→y, x→y, x→t and y→t and no capacity limits, the nonnegative real
unit flows from s to t are exactly the weighted averages of the unit flows on s→x→t,
s→x→y→t and s→y→t with weights given by the loads on x→t, x→y and s→y respectively. -/
theorem decompose (f : Flow Vertex) :
    f ∈ unit ↔ 0 ≤ f x t ∧ 0 ≤ f x y ∧ 0 ≤ f s y ∧
      f x t + f x y + f s y = 1 ∧ f = mixture (f x t) (f x y) (f s y) := by
  constructor
  · intro h
    let z := entries edge f
    have he : table edge z = f := table_entries distinct (supported h)
    obtain ⟨_,hs,hx,hy⟩ := (unit_iff z).mp (he.symm ▸ h)
    refine ⟨h.1 _ _,h.1 _ _,h.1 _ _,?_,?_⟩
    · change z 3 + z 2 + z 1 = 1
      linarith
    · change f = mixture (z 3) (z 2) (z 1)
      rw [← table_mixture]
      have hv : z = ![z 3 + z 2,z 1,z 2,z 3,z 2 + z 1] := by
        funext a
        fin_cases a <;> norm_num <;> linarith
      exact he.symm.trans (congrArg (table edge) hv)
  · rintro ⟨ha,hb,hc,hsum,he⟩
    rw [he,← table_mixture,unit_iff]
    refine ⟨?_,?_,?_,?_⟩
    · intro a
      fin_cases a <;> norm_num <;> linarith
    all_goals norm_num
    all_goals linarith

/-- For the routes s→x→t, s→x→y→t and s→y→t in Figure 3.4, two triples of real shipment
amounts, even signed ones, coincide whenever they produce the same flow on every arc. -/
theorem unique_amounts {a b c a' b' c' : ℝ} (h : mixture a b c = mixture a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have he := congrArg (entries edge) h
  rw [(route_amounts _ _ _).1,(route_amounts _ _ _).1] at he
  exact ⟨congrFun he 3,congrFun he 2,congrFun he 1⟩

/-- With only arcs s→x, s→y, x→y, x→t and y→t costing 1, 5, 3, 8 and 12 respectively and no
capacity limits, each nonnegative real unit flow from s to t costs 9 plus seven times its
x→y flow and eight times its s→y flow. -/
theorem excess {f : Flow Vertex} (h : f ∈ unit) :
    expense w f = 9 + 7 * f x y + 8 * f s y := by
  obtain ⟨_,_,_,hsum,he⟩ := (decompose _).mp h
  calc
    expense w f = _ := congrArg (expense w) he
    _ = _ := ((route_amounts _ _ _).2).trans (by linarith)

/-- With only arcs s→x, s→y, x→y, x→t and y→t costing 1, 5, 3, 8 and 12 respectively and no
capacity limits, every nonnegative real flow vector sending one unit from s to t costs at
least 9, with equality exactly at (1,0,0,1,0) in that arc order. -/
theorem vector_minimum (z : Fin 5 → ℝ) (hz : 0 ≤ z) (hb : N.mulVec z = demand s t) :
    9 ≤ dotProduct ![1,5,3,8,12] z ∧
    (dotProduct ![1,5,3,8,12] z = 9 ↔ z = ![1,0,0,1,0]) := by
  have hc := (conservation z).mp hb
  have h := (unit_iff z).mpr ⟨hz,hc⟩
  have hxy : table edge z x y = z 2 := read_entry distinct z 2
  have hsy : table edge z s y = z 1 := read_entry distinct z 1
  rw [← data.2,← expense_table,excess h,hxy,hsy]
  obtain ⟨hs,hx,hy⟩ := hc
  have hp : 0 ≤ z 1 := hz 1
  have hq : 0 ≤ z 2 := hz 2
  refine ⟨by linarith,?_,?_⟩
  · intro he
    funext a
    fin_cases a <;> norm_num <;> linarith
  · intro he
    rw [he]
    norm_num

/-- With only arcs s→x, s→y, x→y, x→t and y→t costing 1, 5, 3, 8 and 12 respectively and no
capacity limits, the unique cheapest nonnegative real unit flow from s to t sends the whole
unit along s→x→t. -/
theorem minimum (f : Flow Vertex) :
    f ∈ unit ∧ (∀ g ∈ unit, expense w f ≤ expense w g) ↔ f = route viaX := by
  have hf : route viaX ∈ unit := path_feasible viaX
  have costX : expense w (route viaX) = 9 := by rw [route,expense_inc,cost_forget,costs.1]
  constructor
  · rintro ⟨h,hmin⟩
    obtain ⟨_,hb,hc,hsum,he⟩ := (decompose _).mp h
    have hu := (hmin _ hf).trans_eq costX
    rw [excess h] at hu
    have eb : f x y = 0 := by linarith
    have ec : f s y = 0 := by linarith
    have ea : f x t = 1 := by linarith
    rw [ea,eb,ec] at he
    simpa [mixture] using he
  · rintro rfl
    refine ⟨hf,fun g hg => ?_⟩
    obtain ⟨_,hb,hc,_⟩ := (decompose _).mp hg
    rw [costX,excess hg]
    linarith

end
end Vohra.FlowFigures.Figure34
