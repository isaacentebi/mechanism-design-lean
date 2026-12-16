module

public import Vohra.LineReading.Walks

@[expose] public section

/-! Page 41 restricts attention to attained assignments.  Even if page 53
is read as requiring finitely many of these, convex values can jump at the
boundary.  Here the three assignments are the low, middle and high levels
of a single good.  The edge opposite z and its endpoint y are faces. -/

namespace Vohra.LineReading.Finite
open IC IC.Geometry Set Module Examples.Simplex DomainChecks
noncomputable section

def hit (x : ℝ) : ℝ := if x = 0 then 1 else 0

def edge (t : Vec) := hit (t 2)

def tip (t : Vec) := hit (t 0 + t 2)

def utility (t : Vec) : Vec := ![tip t, edge t, edge t + tip t]

def give (t : Vec) : Fin 3 := if t 2 = 0 then if t 0 = 0 then 0 else 2 else 1

def draw (t : Vec) := vertex (give t)

private theorem bound {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a+b = 1) :
    hit (a*x + b*y) ≤ a * hit x + b * hit y := by
  rcases ha.eq_or_lt with h | pa
  · simp [← h,show b = 1 by linarith]
  rcases hb.eq_or_lt with h | pb
  · simp [← h,show a = 1 by linarith]
  by_cases e : a*x + b*y = 0
  · have x0 : x = 0 := by
      by_contra h
      linarith [mul_pos pa (hx.lt_of_ne (Ne.symm h)),mul_nonneg hb hy]
    have y0 : y = 0 := by
      by_contra h
      linarith [mul_pos pb (hy.lt_of_ne (Ne.symm h)),mul_nonneg ha hx]
    simp [hit,x0,y0,ab]
  simp only [hit,ite_eq_right e]
  split_ifs <;> positivity

private theorem convex_utility (i : Fin 3) : ConvexOn ℝ domain (fun t => utility t i) := by
  have e : ConvexOn ℝ domain edge := by
    refine ⟨Examples.Simplex.convex,?_⟩
    intro s hs t ht a b ha hb ab
    exact bound (hs.1 2) (ht.1 2) ha hb ab
  have y : ConvexOn ℝ domain tip := by
    refine ⟨Examples.Simplex.convex,?_⟩
    intro s hs t ht a b ha hb ab
    have h := bound (add_nonneg (hs.1 0) (hs.1 2)) (add_nonneg (ht.1 0) (ht.1 2)) ha hb ab
    simp only [tip,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rwa [mul_add,mul_add,add_add_add_comm] at h
  fin_cases i
  · exact y
  · exact e
  · exact e.add y

private theorem off {t : Vec} (ht : t ∈ domain) (h : t 2 ≠ 0) : edge t = 0 ∧ tip t = 0 := by
  have k : 0 < t 0 + t 2 := add_pos_of_nonneg_of_pos (ht.1 0) ((ht.1 2).lt_of_ne h.symm)
  simp [edge,tip,hit,h,k.ne']

private theorem increasing (t : Vec) (ht : t ∈ domain) : Monotone (utility t) := by
  have low : tip t ≤ edge t := by
    by_cases h : t 2 = 0
    · simp [tip,edge,hit,h]
      split <;> norm_num
    · rw [(off ht h).1,(off ht h).2]
  have high : edge t ≤ edge t + tip t := by
    have : 0 ≤ tip t := by unfold tip hit; split <;> norm_num
    linarith
  intro i j ij
  fin_cases i <;> fin_cases j <;> norm_num at ij <;>
    norm_num [utility] <;> linarith

private theorem reported (s : Vec) (hs : s ∈ domain) (t : Vec) :
    expected utility t (draw s) = edge t * (1-tip s) + tip t * edge s := by
  by_cases h : s 2 = 0
  · by_cases k : s 0 = 0 <;>
      norm_num [expected,draw,give,h,k,Fin.sum_univ_succ,vertex,utility,edge,tip,hit]
  rw [(off hs h).1,(off hs h).2]
  norm_num [expected,draw,give,h,Fin.sum_univ_succ,vertex,utility]

private theorem cost_eq {s t : Vec} (hs : s ∈ domain) (ht : t ∈ domain) :
    arc (table (expected utility) draw) s t = edge t * tip s - tip t * edge s := by
  unfold arc table
  rw [reported _ ht,reported _ hs]
  ring

private theorem edge_or_point (D : Set Vec) (dim : finrank ℝ (vectorSpan ℝ D) ≤ 1) :
    (∀ t : D, t.val 2 = 0) ∨ ∀ s t : D, s.val 2 = 0 → t.val 2 = 0 → s = t := by
  obtain ⟨o,d,r,hr⟩ := DomainChecks.Simplex.line_types D dim
  have z (x : D) : x.val 2 = o 2 + r x * d 2 := congrFun (hr x) 2
  by_cases hd : d 2 = 0
  · by_cases ho : o 2 = 0
    · exact .inl fun t => by simp [z t,hd,ho]
    · exact .inr fun s _ hs _ => (ho (by simpa [hd,hs] using (z s).symm)).elim
  right
  intro s t hs ht
  have prod : (r s - r t) * d 2 = 0 := by linarith [z s,z t]
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right hd)
  exact Subtype.ext (by rw [hr s,hr t,eq])

private theorem on_lines (D : Set Vec) (sub : D ⊆ domain)
    (dim : finrank ℝ (vectorSpan ℝ D) ≤ 1) :
    let U := restricted D (expected utility) draw
    Exact U ∧ Implementable U := by
  let U := restricted D (expected utility) draw
  have eq (s t : D) : arc U s t = edge t * tip s - tip t * edge s :=
    cost_eq (sub s.property) (sub t.property)
  have add : ∀ s m t, arc U s m + arc U m t = arc U s t := by
    rcases edge_or_point D dim with all | one
    · intro s m t
      rw [eq,eq,eq]
      simp [edge,hit,all]
    · have zero (s t : D) : arc U s t = 0 := by
        by_cases hs : s.val 2 = 0
        · by_cases ht : t.val 2 = 0
          · rw [one s t hs ht]
            simp [arc]
          · obtain ⟨e,y⟩ := off (sub t.property) ht
            simp [eq,e,y]
        · obtain ⟨e,y⟩ := off (sub s.property) hs
          simp [eq,e,y]
      simp [zero]
  have ties (s t) : arc U s t + arc U t s = 0 := by
    rw [add]
    simp [arc]
  exact ⟨(triangle_test ties).2.mp add,(triangle_test ties).1.mpr add⟩

private theorem distinguishes :
    ∀ p ∈ domain, ∀ q ∈ domain, p ≠ q → ∃ t ∈ domain, expected utility t p ≠ expected utility t q := by
  intro p hp q hq hne
  by_contra! h
  have x := h _ (mem 0)
  have y := h _ (mem 1)
  norm_num [expected,utility,edge,tip,hit,vertex,Fin.sum_univ_succ] at x y
  apply hne
  funext i
  fin_cases i <;> norm_num <;> linarith only [x,y,hp.2,hq.2]

/-- On the three-outcome simplex with convex private values that jump on the edge xy
and at y, assigning the highest consumption on that edge except at y, the lowest at y
and the middle elsewhere gives truthful prices and equal costs for every walk on each
line but no global prices under risk-neutral quasilinear payoffs. -/
theorem finite_counterexample :
    Convex ℝ domain ∧ finrank ℝ (vectorSpan ℝ domain) = 2 ∧
    (∀ p, IsLottery p → ConvexOn ℝ domain (fun t => expected utility t p)) ∧
    (∀ t ∈ domain, Monotone (utility t)) ∧
    draw '' domain = range vertex ∧ (∀ t, IsLottery (draw t)) ∧
    (∀ p ∈ domain, ∀ q ∈ domain, p ≠ q → ∃ t ∈ domain, expected utility t p ≠ expected utility t q) ∧
    (Decomposes domain (expected utility) draw ∧ AnyOrder domain (expected utility) draw) ∧
    (∀ D ⊆ domain, finrank ℝ (vectorSpan ℝ D) ≤ 1 →
      Exact (restricted D (expected utility) draw) ∧ Implementable (restricted D (expected utility) draw)) ∧
    (let a := arc (table (expected utility) draw)
     a (vertex 0) (vertex 1) + a (vertex 1) (vertex 2) + a (vertex 2) (vertex 0) = -1) ∧
    ¬ Implementable (restricted domain (expected utility) draw) := by
  have cycle : let a := arc (table (expected utility) draw)
      a (vertex 0) (vertex 1) + a (vertex 1) (vertex 2) + a (vertex 2) (vertex 0) = -1 := by
    dsimp only
    rw [cost_eq (mem _) (mem _),cost_eq (mem _) (mem _),cost_eq (mem _) (mem _)]
    norm_num [edge,tip,hit,vertex]
  refine ⟨Examples.Simplex.convex,DomainChecks.Simplex.dimension,
    fun _ hp => expected_convex Examples.Simplex.convex convex_utility hp,increasing,?_,
    fun t => (DomainChecks.Simplex.lottery_iff _).mp (mem (give t)),distinguishes,
    both_readings (fun D sub dim => (on_lines D sub dim).1),on_lines,cycle,?_⟩
  · ext p
    constructor
    · rintro ⟨t,_,rfl⟩
      exact ⟨give t,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact ⟨_,mem 1,by norm_num [draw,give,vertex]⟩
      · exact ⟨_,mem 2,by norm_num [draw,give,vertex]⟩
      · exact ⟨_,mem 0,by norm_num [draw,give,vertex]⟩
  · intro h
    obtain ⟨p,hp⟩ := implements_iff.mp h
    simp only [arc,table] at cycle
    linarith [hp _ (mem 1) _ (mem 0),hp _ (mem 2) _ (mem 1),hp _ (mem 0) _ (mem 2)]

end
end Vohra.LineReading.Finite
