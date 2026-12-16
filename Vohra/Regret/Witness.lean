module

public import Vohra.Regret.Optimum
public import Vohra.Regret.Worst

@[expose] public section

/-! Chapter 4. A single report attaining the bound returned with the new prices. -/

namespace Vohra.Regret
open IC Checker

variable {n : ℕ} [NeZero n]

/-- At the computed charges for a nonempty finite rational value table, the
selected report gains exactly the least possible worst gain over all real
charges when a type's payoff is its value less its charge. -/
theorem worst_exact (U : Input n) :
    let r := compute U
    let w := worst U r.prices
    gain U r.prices w.1 w.2 = r.limit := by
  let p := (compute U).prices
  let w := worst U p
  let g := gain U p w.1 w.2
  change g = (compute U).limit
  apply le_antisymm
  · exact (Rat.cast_le (K := ℝ)).mp
      ((worst_bound_iff U p (compute U).limit).mp (optimal U).1.1)
  have hg : 0 ≤ g := by simpa [g,w,gain] using worst_spec U p 0 0
  exact (Rat.cast_le (K := ℝ)).mp <| (limit_iff U g).mpr
    ⟨Rat.cast_nonneg.mpr hg,_,(worst_bound_iff U p g).mpr le_rfl⟩

end Vohra.Regret
