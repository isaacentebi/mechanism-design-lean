module

public import Vohra.FlowFigures.Figure35

@[expose] public section

/-! The feasible quantities in Figure 3.5. We retain flows on arcs
13, 34, 35, 45, 21 in that order. Changing the final parameter raises
both directions of the cycle 1 → 2 → 1 by the same amount. -/

namespace Vohra.FlowFigures.Figure35
open Network
noncomputable section

def plan (p q r s d : ℝ) : Fin 9 → ℝ :=
  ![d + q - 2 - s - p,p,4 - q + s,d,q + r - p,1 - r - s,q,r,s]

def bounds (p q r s d : ℝ) :=
  0 ≤ p ∧ p ≤ q + r ∧ 0 ≤ q ∧ q ≤ 3 ∧ 0 ≤ r ∧ 0 ≤ s ∧ r + s ≤ 1 ∧
  0 ≤ d ∧ 2 + s + p ≤ d + q

/-- For real flows on only arcs 1→2, 1→3, 1→4, 2→1, 2→3, 2→5, 3→4, 3→5 and 4→5, loads
p,q,r,s,d on 1→3, 3→4, 3→5, 4→5 and 2→1 give net inflows (−2,−3,0,4,1) exactly when 1→2,
1→4, 2→3 and 2→5 carry d+q−2−s−p, 4−q+s, q+r−p and 1−r−s respectively. -/
theorem solve (z : Fin 9 → ℝ) :
    equations z ↔ z = plan (z 1) (z 6) (z 7) (z 8) (z 3) := by
  constructor
  · rintro ⟨h1,h2,h3,h4,h5⟩
    funext a
    fin_cases a <;> norm_num [plan] <;> linarith
  · intro h
    rw [h]
    unfold equations
    norm_num [plan]
    (repeat' constructor) <;> ring

/-- With only arcs 1→2, 1→3, 1→4, 2→1, 2→3, 2→5, 3→4, 3→5 and 4→5, net inflows
(−2,−3,0,4,1) and a single capacity of 3 on 3→4, a balanced plan with real loads p,q,r,s,d
on 1→3, 3→4, 3→5, 4→5 and 2→1 is feasible exactly when those loads are nonnegative, p ≤
q+r, q ≤ 3, r+s ≤ 1 and 2+s+p ≤ d+q. -/
theorem plan_iff (p q r s d : ℝ) : admissible (plan p q r s d) ↔ bounds p q r s d := by
  have he : equations (plan p q r s d) := (solve _).mpr rfl
  constructor
  · rintro ⟨_,hn,hc⟩
    have h12 := hn 0
    have h23 := hn 4
    have h25 := hn 5
    norm_num [plan] at h12 h23 h25
    exact ⟨hn 1,by linarith,hn 6,hc,hn 7,hn 8,by linarith,hn 3,by linarith⟩
  · rintro ⟨hp,hp',hq,hq',hr,hs,hrs,hd,hd'⟩
    refine ⟨he,?_,hq'⟩
    intro a
    fin_cases a <;> norm_num [plan] <;> linarith

/-- With only arcs 1→2, 1→3, 1→4, 2→1, 2→3, 2→5, 3→4, 3→5 and 4→5, net inflows
(−2,−3,0,4,1) and a single capacity of 3 on 3→4, feasible nonnegative real flows correspond
exactly to nonnegative loads p,q,r,s,d on 1→3, 3→4, 3→5, 4→5 and 2→1 satisfying p ≤ q+r, q
≤ 3, r+s ≤ 1 and 2+s+p ≤ d+q. -/
theorem characterize (f : Flow Vertex) :
    feasible f ↔ ∃ p q r s d, bounds p q r s d ∧ f = table edge (plan p q r s d) := by
  constructor
  · intro h
    obtain ⟨z,⟨hz,rfl⟩,_⟩ := (vector_iff f).mp h
    have he := (solve z).mp hz.1
    exact ⟨z 1,z 6,z 7,z 8,z 3,(plan_iff _ _ _ _ _).mp (he ▸ hz),
      congrArg (table edge) he⟩
  · rintro ⟨p,q,r,s,d,h,rfl⟩
    exact (feasible_iff _).mpr ((plan_iff _ _ _ _ _).mpr h)

/-- With only arcs 1→2, 1→3, 1→4, 2→1, 2→3, 2→5, 3→4, 3→5 and 4→5, net inflows
(−2,−3,0,4,1) and a single capacity of 3 on 3→4, every nonnegative real flow sends at least
one unit directly from vertex 1 to vertex 4. -/
theorem direct {f : Flow Vertex} (h : feasible f) : 1 ≤ f n1 n4 := by
  obtain ⟨p,q,r,s,d,⟨_,_,_,hq,_,hs,_⟩,rfl⟩ := (characterize f).mp h
  change 1 ≤ table edge (plan p q r s d) (edge 2).1 (edge 2).2
  rw [read_entry distinct]
  norm_num [plan]
  linarith

/-- With only arcs 1→2, 1→3, 1→4, 2→1, 2→3, 2→5, 3→4, 3→5 and 4→5, net inflows
(−2,−3,0,4,1) and a single capacity of 3 on 3→4, a real load on 3→4 allows nonnegative real
flows with both 1→2 and 2→1 arbitrarily large exactly when the load lies between 0 and 3
inclusive. -/
theorem range (q : ℝ) :
    (∀ M : ℝ, ∃ f, feasible f ∧ f n3 n4 = q ∧ M ≤ f n1 n2 ∧ M ≤ f n2 n1) ↔
      0 ≤ q ∧ q ≤ 3 := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl,_⟩ := h 0
    exact ⟨hf.2.2.1 _ _,hf.2.2.2⟩
  · rintro ⟨hq,hq'⟩ M
    let d := max M 0 + 2
    have hd : 2 ≤ d := by unfold d; linarith [le_max_right M 0]
    have hm : M + 2 ≤ d := by unfold d; linarith [le_max_left M 0]
    let z := plan 0 q 0 0 d
    refine ⟨table edge z,(feasible_iff _).mpr ((plan_iff _ _ _ _ _).mpr ?_),
      read_entry distinct z 6,?_,?_⟩
    · norm_num [bounds]
      (repeat' constructor) <;> linarith
    · change M ≤ table edge z (edge 0).1 (edge 0).2
      rw [read_entry distinct]
      norm_num [z,plan]
      linarith
    · change M ≤ table edge z (edge 3).1 (edge 3).2
      rw [read_entry distinct]
      change M ≤ d
      linarith

end
end Vohra.FlowFigures.Figure35
