module

public import Vohra.Network.Extreme

@[expose] public section

/-! Chapter 3.4. Primal and dual attainment for the shortest-path LP, including
networks that are not strongly connected. -/

namespace Vohra.Network
open Quiver Finset
noncomputable section
variable {V : Type} [Quiver.{0} V] {s t : V} {w : V → V → ℝ}

def forget (p : Path s t) : Route s t := by
  induction p with
  | nil => exact @Path.nil V (complete V) s
  | @cons a b _ _ ih => exact @Path.cons V (complete V) s a b ih ()

theorem cost_forget (w : V → V → ℝ) (p : Path s t) :
    @cost V (complete V) w s t (forget p) = cost w p := by
  induction p with
  | nil => simp [forget]
  | @cons a b p e ih =>
    change @cost V (complete V) w s b (@Path.cons V (complete V) s a b (forget p) ()) = _
    rw [@cost_cons V (complete V) w s a b (forget p) (), cost_cons, ih]

variable [Fintype V]

/-- In a finite directed network with one real cost per allowed ordered pair and no
negative closed walk, some real vertex prices start at zero at the source, rise by at most
each arc’s cost and equal the shortest walk cost at every reachable vertex. -/
theorem sharp_potential (h : NoNegative w) (s : V) :
    ∃ u, Potential w u ∧ u s = 0 ∧ ∀ t, Nonempty (Path s t) → u t = dist w s t := by
  classical
  obtain ⟨v,hv⟩ := finite_feasible_iff.mpr h
  have bdd (t : V) : BddBelow (lengths w s t) := by
    refine ⟨v t - v s, ?_⟩
    rintro _ ⟨p,rfl⟩
    exact hv.bound p
  obtain ⟨c,hc⟩ := (Set.finite_range fun t => dist w s t - v t).bddAbove
  let u := fun i => if Nonempty (Path s i) then dist w s i else v i + c
  have hr (t : V) (ht : Nonempty (Path s t)) : u t = dist w s t := by simp [u, ht]
  refine ⟨u, ?_, (hr s ⟨.nil⟩).trans (dist_self h s), hr⟩
  intro i j e
  by_cases hi : Nonempty (Path s i)
  · have hj : Nonempty (Path s j) := hi.elim fun p => ⟨p.cons e⟩
    rw [hr i hi, hr j hj, sub_le_comm]
    apply le_dist hi
    intro p
    have := dist_le (bdd j) (p.cons e)
    rw [cost_cons] at this
    linarith
  · have hj : u j ≤ v j + c := by
      unfold u
      split
      · exact sub_le_iff_le_add'.mp (hc ⟨j,rfl⟩)
      exact le_rfl
    have hu : u i = v i + c := by simp [u, hi]
    linarith [hv e]

namespace Flow
variable [DecidableEq V] {x : Flow V}

def arcs (V : Type) [Quiver.{0} V] (i j : V) := Nonempty (i ⟶ j)

omit [Fintype V] in
theorem forget_zero (p : Path s t) (i j : V) (he : ¬ arcs V i j) :
    incidence (forget p) i j = 0 := by
  induction p with
  | nil => simp [forget]
  | @cons a b p e ih =>
    change incidence (@Path.cons V (complete V) s a b (forget p) ()) i j = 0
    have hne : ¬ (i = a ∧ j = b) := by
      rintro ⟨rfl,rfl⟩
      exact he ⟨e⟩
    simp [ih, pulse, hne]

theorem path_feasible (p : Path s t) : incidence (forget p) ∈ unitPoly (arcs V) s t :=
  ⟨fun i j => inc_nn _ i j, balance_inc _, forget_zero p⟩

theorem unit_bound (hx : x ∈ unitPoly (arcs V) s t) {u : V → ℝ} (hu : Potential w u) :
    u t - u s ≤ expense w x := by
  have h := weak_duality w u hx.1 (fun i j hp => by
    have he : arcs V i j := by
      by_contra hn
      rw [hx.2.2 i j hn] at hp
      exact (lt_irrefl _ hp)
    exact he.elim fun e => hu e)
  simpa [hx.2.1, demand, sub_mul, ite_mul, sum_sub_distrib] using h

/-- If a finite directed network has a reachable sink, real costs per allowed ordered pair
and no negative closed walk, some simple path carries a cheapest nonnegative real unit flow
without capacity limits, at a cost equal to the largest source-to-sink price rise when real
prices can rise by at most each arc’s cost. -/
theorem strong_duality (h : NoNegative w) (hr : Nonempty (Path s t)) :
    ∃ p : Path s t, ∃ u, p.vertices.Nodup ∧ Potential w u ∧
      incidence (forget p) ∈ unitPoly (arcs V) s t ∧
      cost w p = u t - u s ∧ expense w (incidence (forget p)) = cost w p ∧
      (∀ x ∈ unitPoly (arcs V) s t, cost w p ≤ expense w x) ∧
      ∀ v, Potential w v → v t - v s ≤ cost w p := by
  obtain ⟨p,hn,hp⟩ := (shortest_iff hr (w := w)).mpr (fun i _ _ => h i)
  obtain ⟨u,hu,hs,ht⟩ := sharp_potential h s
  have he : cost w p = u t - u s := by
    apply le_antisymm _ (hu.bound p)
    rw [hs, sub_zero, ht t hr]
    exact le_dist hr hp
  refine ⟨p,u,hn,hu,path_feasible p,he, ?_, ?_, fun _ hv => hv.bound p⟩
  · rw [expense_inc, cost_forget w p]
  intro x hx
  rw [he]
  exact unit_bound hx hu

/-- In a finite directed network with real costs per allowed ordered pair and no capacity
limits, any negative closed walk allows a strictly cheaper nonnegative real unit flow from
every feasible one, even when the source cannot reach that walk. -/
theorem improve_of_negative (hx : x ∈ unitPoly (arcs V) s t)
    {i : V} (p : Path i i) (hp : cost w p < 0) :
    ∃ y ∈ unitPoly (arcs V) s t, expense w y < expense w x := by
  refine ⟨x + incidence (forget p), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun a b => add_nonneg (hx.1 a b) (inc_nn _ a b)
  · simp [balance_add, hx.2.1]
  · intro a b hab
    simp [hx.2.2 a b hab, forget_zero p a b hab]
  rw [expense_add, expense_inc, cost_forget w p]
  linarith

end Flow
end
end Vohra.Network
