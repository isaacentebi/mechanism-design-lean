module

public import Vohra.GraphChecks.Connections

@[expose] public section

/-! Chapter 3, equation (3.1) and footnote 5 on page 35. Reversing the
inequality reverses both the sign of the costs and the sign of the prices.
Testing simple cycles suffices for either sign. -/

namespace Vohra.GraphChecks
open Network Quiver
noncomputable section

variable {V : Type} [Quiver V] {s t : V} {w : V → V → ℝ}

private theorem shorten
    (h : ∀ i, ∀ p : Path i i, SimpleCycle p → 0 ≤ cost w p) (p : Path s t) :
    ∃ q : Path s t, q.vertices.Nodup ∧ cost w q ≤ cost w p := by
  induction p with
  | nil => exact ⟨.nil, by simp, le_rfl⟩
  | @cons i j p e ih =>
    obtain ⟨q, hn, le⟩ := ih
    by_cases hj : j ∈ q.vertices
    · obtain ⟨l,r,rfl⟩ := q.exists_eq_comp_of_mem_vertices hj
      have hl := hn.sublist (vertices_prefix l r).sublist
      have hr : r.vertices.Nodup := by
        rw [Path.vertices_comp, List.nodup_append] at hn
        exact hn.2.1
      have hc := h j (r.cons e) ⟨by simp, by simpa using hr⟩
      rw [cost_comp] at le
      rw [cost_cons] at hc
      exact ⟨l,hl,by rw [cost_cons]; linarith⟩
    refine ⟨q.cons e, by rw [Path.vertices_cons, List.nodup_concat]; exact ⟨hj, hn⟩, ?_⟩
    rw [cost_cons, cost_cons]
    exact add_le_add_left le _

/-- In any directed graph with one real cost per allowed ordered pair, all finite closed
walks have nonnegative total cost exactly when all nonempty directed cycles with no vertex
repeated before the final return do. -/
theorem noNegative_iff_simple :
    NoNegative w ↔ ∀ i, ∀ p : Path i i, SimpleCycle p → 0 ≤ cost w p := by
  refine ⟨fun h i p _ => h i p, ?_⟩
  intro h i p
  obtain ⟨q,hq,le⟩ := shorten h p
  cases q with
  | nil => simpa using le
  | cons q e =>
    rw [Path.vertices_cons, List.nodup_concat] at hq
    exact (hq.1 q.start_mem_vertices).elim

def Lower (w : V → V → ℝ) (u : V → ℝ) :=
  ∀ ⦃i j : V⦄, (i ⟶ j) → w i j ≤ u j - u i

def NoPositive (w : V → V → ℝ) := ∀ i, ∀ p : Path i i, cost w p ≤ 0

theorem cost_neg (w : V → V → ℝ) (p : Path s t) : cost (-w) p = -cost w p := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih, add_comm]

theorem lower_iff {u : V → ℝ} : Lower w u ↔ Potential (-w) (-u) := by
  constructor
  · intro h i j e
    simp only [Pi.neg_apply]
    linarith [h e]
  · intro h i j e
    have := h e
    simp only [Pi.neg_apply] at this
    linarith

theorem lower_exists :
    (∃ u, Lower w u) ↔ ∃ u, Potential (-w) u := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨_, lower_iff.mp h⟩
  · rintro ⟨u,h⟩
    exact ⟨-u, lower_iff.mpr (by simpa using h)⟩

theorem noPositive_iff : NoPositive w ↔ NoNegative (-w) := by
  simp [NoPositive, NoNegative, cost_neg]

/-- In any directed graph with one real cost per allowed ordered pair, all finite closed
walks have nonpositive total cost exactly when all nonempty directed cycles with no vertex
repeated before the final return do. -/
theorem noPositive_iff_simple :
    NoPositive w ↔ ∀ i, ∀ p : Path i i, SimpleCycle p → cost w p ≤ 0 := by
  rw [noPositive_iff, noNegative_iff_simple]
  simp [cost_neg]

/-- In any finite directed graph, even if disconnected, real vertex prices can rise by at
least the prescribed real cost on each allowed ordered pair exactly when every closed walk
has nonpositive total cost (footnote 5 on page 35). -/
theorem lower_finite [Fintype V] :
    (∃ u, Lower w u) ↔ NoPositive w := by
  rw [lower_exists, finite_feasible_iff, noPositive_iff]

/-- In a strongly connected directed graph of any size, real vertex prices can rise by at
least the prescribed real cost on each allowed ordered pair exactly when every finite
closed walk has nonpositive total cost. -/
theorem lower_connected (hc : Connected V) :
    (∃ u, Lower w u) ↔ NoPositive w := by
  rw [lower_exists, feasible_iff hc, noPositive_iff]

end
end Vohra.GraphChecks
