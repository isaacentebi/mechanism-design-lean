module

public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Chapter 3. Paths in a directed graph may repeat vertices. All costs are signed.
The costs depend on endpoints, as in the book's arc set of ordered pairs. -/

namespace Vohra.Network
open Quiver

variable {V : Type} [Quiver V] {s t : V} {w : V → V → ℝ}

abbrev cost (w : V → V → ℝ) {a b : V} (p : Path a b) := p.addWeightOfEPs w

def Potential (w : V → V → ℝ) (u : V → ℝ) : Prop :=
  ∀ ⦃i j : V⦄, (i ⟶ j) → u j - u i ≤ w i j

def NoNegative (w : V → V → ℝ) : Prop :=
  ∀ (i : V) (p : Path i i), 0 ≤ cost w p

def Connected (V : Type) [Quiver V] : Prop := ∀ i j : V, Nonempty (Path i j)

def lengths (w : V → V → ℝ) (s t : V) : Set ℝ :=
  Set.range (fun p : Path s t => cost w p)

noncomputable def dist (w : V → V → ℝ) (s t : V) : ℝ := sInf (lengths w s t)

variable {u : V → ℝ}

@[simp] theorem cost_nil (w : V → V → ℝ) (i : V) :
    cost w (Path.nil : Path i i) = 0 := Path.addWeightOfEPs_nil w i

@[simp] theorem cost_cons (w : V → V → ℝ) {a b c : V} (p : Path a b) (e : b ⟶ c) :
    cost w (p.cons e) = cost w p + w b c := Path.addWeightOfEPs_cons w p e

@[simp] theorem cost_comp (w : V → V → ℝ) {a b c : V} (p : Path a b) (q : Path b c) :
    cost w (p.comp q) = cost w p + cost w q := Path.addWeightOfEPs_comp w p q

@[simp] theorem cost_edge (w : V → V → ℝ) {a b : V} (e : a ⟶ b) :
    cost w e.toPath = w a b := by simp [Hom.toPath]

/-- With real arc costs, any feasible potential rises along a finite directed walk by at most its cost. -/
theorem Potential.bound (h : Potential w u) (p : Path s t) : u t - u s ≤ cost w p := by
  induction p with
  | nil => simp
  | cons p e ih => rw [cost_cons]; linarith [h e]

theorem Potential.noNegative (h : Potential w u) : NoNegative w := by
  intro i p
  simpa using h.bound p

theorem lengths_nonempty (h : Nonempty (Path s t)) (w : V → V → ℝ) :
    (lengths w s t).Nonempty := h.elim fun p => ⟨_, p, rfl⟩

theorem NoNegative.bdd (h : NoNegative w) (back : Path t s) :
    BddBelow (lengths w s t) := by
  refine ⟨-cost w back, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hc := h s (p.comp back)
  rw [cost_comp] at hc
  linarith

theorem dist_le (hb : BddBelow (lengths w s t)) (p : Path s t) :
    dist w s t ≤ cost w p := csInf_le hb ⟨p, rfl⟩

theorem le_dist (hr : Nonempty (Path s t)) {b : ℝ}
    (h : ∀ p : Path s t, b ≤ cost w p) : b ≤ dist w s t := by
  apply le_csInf (lengths_nonempty hr w)
  rintro _ ⟨p, rfl⟩
  exact h p

theorem dist_potential_of_bdd (hr : ∀ t, Nonempty (Path s t))
    (hb : ∀ t, BddBelow (lengths w s t)) : Potential w (dist w s) := by
  intro i j e
  have h : dist w s j - w i j ≤ dist w s i := by
    apply le_dist (hr i)
    intro p
    have := dist_le (hb j) (p.cons e)
    rw [cost_cons] at this
    linarith
  linarith

theorem NoNegative.dist_potential (h : NoNegative w) (hc : Connected V) (s : V) :
    Potential w (dist w s) :=
  dist_potential_of_bdd (hc s) fun t => (hc t s).elim fun p => h.bdd p

/-- 3.4.4. In a strongly connected directed network of any size with real arc costs, all finite walk costs from a fixed source to each destination have real infima exactly when no finite closed walk is negative. -/
theorem infima_iff (hc : Connected V) (s : V) :
    (∀ t, ∃ d, IsGLB (lengths w s t) d) ↔ NoNegative w := by
  constructor
  · intro h
    apply Potential.noNegative (u := dist w s)
    apply dist_potential_of_bdd (hc s)
    intro t
    obtain ⟨d, hd⟩ := h t
    exact ⟨d, hd.1⟩
  · intro h t
    obtain ⟨p⟩ := hc t s
    exact ⟨_, isGLB_csInf (lengths_nonempty (hc s t) w) (h.bdd p)⟩

theorem dist_self (h : NoNegative w) (s : V) : dist w s s = 0 := by
  exact le_antisymm (by simpa using dist_le (h.bdd (Path.nil : Path s s)) Path.nil)
    (le_dist ⟨Path.nil⟩ (h s))

/-- 3.4.3. On a strongly connected directed network with real costs and no negative closed walk, source distances give a feasible potential zero at the source, and every feasible potential difference lies between negative reverse and forward distance. -/
theorem potential_bounds (hc : Connected V) (h : NoNegative w) (s : V) :
    Potential w (dist w s) ∧ dist w s s = 0 ∧
    ∀ u, Potential w u → ∀ t, -dist w t s ≤ u t - u s ∧ u t - u s ≤ dist w s t := by
  refine ⟨h.dist_potential hc s, dist_self h s, ?_⟩
  intro u hu t
  have hr := le_dist (hc t s) (w := w) (fun p => hu.bound p)
  exact ⟨by linarith, le_dist (hc s t) fun p => hu.bound p⟩

/-- On a strongly connected real-cost network the difference inequalities have a solution exactly when no finite directed cycle has negative total cost. -/
theorem feasible_iff (hc : Connected V) : (∃ u, Potential w u) ↔ NoNegative w := by
  constructor
  · rintro ⟨u, hu⟩
    exact hu.noNegative
  · intro h
    rcases isEmpty_or_nonempty V with he | hne
    · exact ⟨fun _ => 0, fun i => isEmptyElim i⟩
    exact ⟨_, h.dist_potential hc (Classical.choice hne)⟩

theorem Potential.max {v : V → ℝ} (h : Potential w u) (g : Potential w v) :
    Potential w (fun i => max (u i) (v i)) := by
  intro i j e
  exact sub_le_iff_le_add.mpr (max_le
    (by linarith [h e, le_max_left (u i) (v i)])
    (by linarith [g e, le_max_right (u i) (v i)]))

theorem Potential.min {v : V → ℝ} (h : Potential w u) (g : Potential w v) :
    Potential w (fun i => min (u i) (v i)) := by
  intro i j e
  rw [sub_le_comm]
  exact le_min (by linarith [h e, min_le_left (u j) (v j)])
    (by linarith [g e, min_le_right (u j) (v j)])

end Vohra.Network
