module

public import Vohra.Network.Paths

@[expose] public section

/-! Page 35. Strong connectivity suffices to bound both prices, but a
single ordered pair only needs reachability in the corresponding direction.
The construction below also works for infinite feasible networks. -/

namespace Vohra.GraphChecks
open Network Quiver
noncomputable section

variable {V : Type} [Quiver V] {s t : V} {w : V → V → ℝ} {u : V → ℝ} {d : ℝ}

def prices (w : V → V → ℝ) (s t : V) :=
  {d | ∃ u, Potential w u ∧ u s = 0 ∧ u t = d}

theorem lower_bound (hu : Potential w u) (s t : V) : BddBelow (lengths w s t) := by
  refine ⟨u t - u s, ?_⟩
  rintro _ ⟨p,rfl⟩
  exact hu.bound p

/-- In any directed graph with a source reaching every vertex and a real cost per allowed
ordered pair, real vertex prices can rise by at most each arc’s cost exactly when the costs
of finite walks from the source to each vertex have a real infimum. -/
theorem rooted_iff (hr : ∀ t, Nonempty (Path s t)) :
    (∃ v, Potential w v) ↔ ∀ t, ∃ d, IsGLB (lengths w s t) d := by
  constructor
  · rintro ⟨v,hv⟩ t
    exact ⟨_, isGLB_csInf (lengths_nonempty (hr t) w) (lower_bound hv s t)⟩
  intro h
  refine ⟨_, dist_potential_of_bdd hr ?_⟩
  intro t
  obtain ⟨d,hd⟩ := h t
  exact ⟨d,hd.1⟩

/-- If a source reaches every vertex of a directed graph and some real prices rise by at
most each arc’s real cost, infima of finite walk costs from the source give the greatest
such prices at all vertices when the source price is zero. -/
theorem rooted_greatest (hr : ∀ t, Nonempty (Path s t)) (hf : ∃ v, Potential w v) :
    IsGreatest {v | Potential w v ∧ v s = 0} (dist w s) := by
  obtain ⟨v,hv⟩ := hf
  refine ⟨⟨dist_potential_of_bdd hr (lower_bound hv s), dist_self hv.noNegative s⟩, ?_⟩
  rintro u ⟨hu,hs⟩ t
  apply le_dist (hr t)
  intro p
  simpa [hs] using hu.bound p

private theorem raise_price (hu : Potential w u) (h : u t - u s ≤ d)
    (hi : ∀ p : Path s t, d ≤ cost w p) : d ∈ prices w s t := by
  classical
  let a (j : V) := u j - u t + d
  let v (j : V) := if Nonempty (Path s j) then min (a j) (dist w s j) else a j
  have cap (j : V) : v j ≤ a j := by
    unfold v
    split
    · exact min_le_left _ _
    exact le_rfl
  have found (j : V) (hj : Nonempty (Path s j)) : v j = min (a j) (dist w s j) :=
    ite_eq_left hj
  refine ⟨v, ?_, ?_, ?_⟩
  · intro j k e
    have ub : a k - a j ≤ w j k := by unfold a; linarith [hu e]
    by_cases hj : Nonempty (Path s j)
    · have hk : Nonempty (Path s k) := hj.elim fun p => ⟨p.cons e⟩
      rw [found j hj, sub_le_comm]
      apply le_min
      · linarith [cap k]
      apply le_dist hj
      intro p
      have hd := dist_le (lower_bound hu s k) (p.cons e)
      rw [cost_cons] at hd
      have lo : v k ≤ dist w s k := (found k hk).trans_le (min_le_right _ _)
      linarith
    have eq : v j = a j := ite_eq_right hj
    linarith [cap k]
  · rw [found s ⟨.nil⟩, dist_self hu.noNegative, min_eq_right]
    unfold a
    linarith
  · have eq : a t = d := by simp [a]
    by_cases ht : Nonempty (Path s t)
    · rw [found t ht, eq, min_eq_left (le_dist ht hi)]
    exact (ite_eq_right ht).trans eq

/-- In any directed graph admitting real vertex prices that rise by at most each arc’s real
cost, a sink price with source price zero is attainable exactly when every finite forward
walk costs at least that price and every finite return walk costs at least its negative. -/
theorem prices_iff (hf : ∃ v, Potential w v) :
    d ∈ prices w s t ↔ (∀ p : Path s t, d ≤ cost w p) ∧
                       (∀ p : Path t s, -d ≤ cost w p) := by
  constructor
  · rintro ⟨v,hv,hs,rfl⟩
    constructor <;> intro p <;> simpa [hs] using hv.bound p
  rintro ⟨hi,lo⟩
  obtain ⟨u,hu⟩ := hf
  rcases le_total (u t - u s) d with high | low
  · exact raise_price hu high hi
  obtain ⟨v,hv,ht,hs⟩ := raise_price hu (show u s - u t ≤ -d by linarith) lo
  refine ⟨fun i => v i + d, ?_, by simp [hs], by simp [ht]⟩
  intro i j e
  simpa using hv e

private theorem swap_price (hf : ∃ v, Potential w v) :
    -d ∈ prices w t s ↔ d ∈ prices w s t := by
  rw [prices_iff hf, prices_iff hf, neg_neg, and_comm]

/-- In any directed graph admitting real vertex prices that rise by at most each arc’s real
cost, if the source reaches the sink then fixing the source price at zero gives a maximum
sink price equal to the infimum of finite source-to-sink walk costs. -/
theorem greatest_price (hf : ∃ v, Potential w v) (hr : Nonempty (Path s t)) :
    IsGreatest (prices w s t) (dist w s t) := by
  obtain ⟨u,hu⟩ := hf
  have hb : u t - u s ≤ dist w s t := le_dist hr (fun p => hu.bound p)
  refine ⟨raise_price hu hb (dist_le (lower_bound hu s t)), ?_⟩
  intro d hd
  exact le_dist hr ((prices_iff ⟨u,hu⟩).mp hd).1

/-- In any directed graph admitting real vertex prices that rise by at most each arc’s real
cost, if the sink reaches the source then fixing the source price at zero gives a minimum
sink price equal to minus the infimum of finite sink-to-source walk costs. -/
theorem least_price (hf : ∃ v, Potential w v) (hr : Nonempty (Path t s)) :
    IsLeast (prices w s t) (-dist w t s) := by
  have g := greatest_price hf hr
  refine ⟨(swap_price hf).mpr g.1, ?_⟩
  intro d hd
  exact neg_le.mp (g.2 ((swap_price hf).mpr hd))

/-- In any directed graph admitting real vertex prices that rise by at most each arc’s real
cost, fixing the source price at zero bounds the sink price above exactly when a finite
walk leads from source to sink. -/
theorem upper_iff (hf : ∃ v, Potential w v) :
    BddAbove (prices w s t) ↔ Nonempty (Path s t) := by
  refine ⟨?_, fun hr => ⟨_, (greatest_price hf hr).2⟩⟩
  rintro ⟨b,hb⟩
  by_contra miss
  obtain ⟨u,hu⟩ := hf
  have h := hb (raise_price hu (le_max_right (b+1) (u t-u s))
    (fun p => (miss ⟨p⟩).elim))
  linarith [le_max_left (b+1) (u t-u s)]

/-- In any directed graph admitting real vertex prices that rise by at most each arc’s real
cost, fixing the source price at zero bounds the sink price below exactly when a finite
walk leads from sink to source. -/
theorem lower_iff_return (hf : ∃ v, Potential w v) :
    BddBelow (prices w s t) ↔ Nonempty (Path t s) := by
  refine ⟨?_, fun hr => ⟨_, (least_price hf hr).2⟩⟩
  rintro ⟨b,hb⟩
  apply (upper_iff hf).mp
  refine ⟨-b, ?_⟩
  intro d hd
  exact le_neg.mp (hb ((swap_price hf).mpr hd))

end
end Vohra.GraphChecks
