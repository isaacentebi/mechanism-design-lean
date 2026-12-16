module

public import Vohra.Network.Flow

@[expose] public section

/-! Page 29, Observation 3. The printed indicator records only whether an arc was used. -/

namespace Vohra.Network.Flow
open Quiver
attribute [local instance] complete
noncomputable section
variable {V : Type} [DecidableEq V] {s t : V}

def arcIndicator (p : Route s t) : Flow V :=
  fun i j => if 0 < incidence p i j then 1 else 0

/-- A finite directed walk uses no arc leaving a vertex that never appears before its last position. -/
theorem no_departure (p : Route s t) (i j : V) (hi : i ∉ p.vertices.dropLast) :
    incidence p i j = 0 := by
  induction p with
  | nil => simp
  | @cons a b p e ih =>
    have h : i ∉ p.vertices := by simpa using hi
    have hia : i ≠ a := by rintro rfl; exact h p.end_mem_vertices
    simp [ih (fun hm => h (List.dropLast_subset _ hm)), pulse, hia]

/-- On a finite walk whose vertices before the last are distinct, recording whether each arc is used gives its exact traversal count. -/
theorem indicator_eq_incidence (p : Route s t) (hn : p.vertices.dropLast.Nodup) :
    arcIndicator p = incidence p := by
  funext i j
  have binary : incidence p i j = 0 ∨ incidence p i j = 1 := by
    cases p with
    | nil => simp
    | @cons a _ p e =>
      have hp : p.vertices.Nodup := by simpa using hn
      by_cases h : i = a ∧ j = t
      · have ha : a ∉ p.vertices.dropLast := by
          have hd : (p.vertices.dropLast.concat a).Nodup := by
            simpa [List.concat_eq_append] using hp
          rw [List.nodup_concat] at hd
          exact hd.1
        rw [h.1, h.2]
        simp [no_departure p a t ha, pulse]
      simpa [pulse, h] using inc_binary p hp i j
  unfold arcIndicator
  rcases binary with h | h <;> simp [h]

variable [Fintype V] {x lo hi : Flow V} {b : V → ℝ}

/-- In a finite network with real arc bounds, adding any real multiple of a simple cycle's arc indicator to a feasible flow preserves feasibility whenever the new flow stays within the bounds. -/
theorem add_indicator_cycle (hx : Feasible x b lo hi) (p : Route s s)
    (hn : p.vertices.dropLast.Nodup) (c : ℝ) (hl : lo ≤ x + c • arcIndicator p)
    (hu : x + c • arcIndicator p ≤ hi) : Feasible (x + c • arcIndicator p) b lo hi := by
  rw [indicator_eq_incidence p hn] at hl hu ⊢
  exact add_cycle hx p c hl hu

end
end Vohra.Network.Flow
