module

public import Vohra.Wilson.Uniform

@[expose] public section

/-! A diagnostic for the last comparison on page 148. At perpendicular
angles a larger bundle on the other ray still has zero value to this type. -/

namespace Vohra.Wilson.Detour
open IC Optimal Vohra.Wilson.Uniform Real
noncomputable section

def angle (a : Bool) := if a then π / 2 else 0
def allocation := aligned angle (@lengthAt 3)
def payment : Bool → Fin 3 → ℝ := tariff radius lengthAt

def via (k : Fin 3) : ℝ :=
  payment true k + arc (values radius angle allocation) (true,k) (false,2)

theorem is_opt : IsOpt radius mass angle (fun _ => 1 / 2) allocation payment :=
  (solution (by intro a; norm_num)).mpr ⟨rfl,rfl⟩

private theorem first : payment true 0 = 0 := by
  have he : (Finset.univ.filter (fun j : Fin 3 => j < 0)) = ∅ := by
    ext j
    simp
  unfold payment tariff
  rw [price_eq, he]
  norm_num [radius, lengthAt, index]

private theorem second : payment true 1 = 1 / 9 := by
  have hn : nextType (0 : Fin 3) = 1 := by
    have hu := next_le (show (0 : Fin 3) < 1 by decide)
    have hl := lt_next (show (0 : Fin 3) < 1 by decide)
    omega
  have h := charge_step (linear (@radius 3)) lengthAt 0
  change payment true (nextType 0) - payment true 0 = _ at h
  rw [hn, first] at h
  norm_num [linear, radius, lengthAt, index] at h
  exact h

/-- On the optimal uniform three-ring grid with axis angles, the detour to the outer horizontal type via the first vertical ring costs one, strictly less than the ten ninths via the second ring, reversing the comparison on page 148. -/
theorem reversed_detour :
    IsOpt radius mass angle (fun _ => 1 / 2) allocation payment ∧
    via 0 = 1 ∧ via 1 = 10 / 9 ∧ via 0 < via 1 := by
  refine ⟨is_opt, ?_⟩
  norm_num [via, first, second, arc, values, allocation, aligned, gross_ray, project_ray,
    angle, radius, lengthAt, index]

/-- At the second ring of the same truthful optimum, the extra radius factor printed in 6.47 would give two twenty-sevenths instead of one ninth. -/
theorem extra_radius :
    payment true 1 = 1 / 9 ∧
    radius (0 : Fin 3) * (radius (0 : Fin 3) * lengthAt (0 : Fin 3) - 0) +
      radius (1 : Fin 3) * (radius (1 : Fin 3) * lengthAt (1 : Fin 3) - lengthAt (0 : Fin 3)) =
      2 / 27 := by
  exact ⟨second, by norm_num [radius, lengthAt, index]⟩

end
end Vohra.Wilson.Detour
