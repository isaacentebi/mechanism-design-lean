module

public import Vohra.InterimProgram.Information

@[expose] public section

/-! A type that never occurs may constrain prices if its own incentive
and participation constraints remain in the program, as for the dummy. -/

namespace Vohra.InterimProgram.Unused
open IC Network
attribute [local instance] Network.complete
noncomputable section

def U : Table (Fin 3) ℝ :=
  ![![2,1,0], ![0,1,3], ![0,0,2]]

def high : Fin 3 → ℝ := ![1,0,2]

def observed : Fin 3 → ℝ := ![2,1,2]

/-- With gross rows (2,1,0), (0,1,3), (0,0,2) and only the first type drawn, charging
diagonal values covers participation and gives the first type no gain from lying, but the
second type would earn one by reporting the third type. -/
theorem first_only :
    (∀ i, observed i = U i i) ∧ IR U observed ∧
    (∀ s, U 0 s - observed s ≤ U 0 0 - observed 0) ∧
    gain U observed 1 2 = 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [observed, U]
  · intro i
    fin_cases i <;> norm_num [observed, U]
  · intro i
    fin_cases i <;> norm_num [observed, U]
  · norm_num [gain, observed, U]

/-- With gross rows (2,1,0), (0,1,3), (0,0,2) and only the first type drawn, requiring
truth and participation at zero for every type limits unrestricted bills to (1,0,2)
componentwise and reduces maximum revenue from the observed value two to one. -/
theorem all_types :
    NoNegative (arc U) ∧ bill U = high ∧
    IsGreatest {z | ∃ p, Honest U p ∧ IR U p ∧ p 0 = z} 1 ∧ U 0 0 = 2 := by
  have g : IsGreatest {p | Honest U p ∧ IR U p} high := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro t s
      fin_cases t <;> fin_cases s <;> norm_num [U, high]
    · intro t
      fin_cases t <;> norm_num [U, high]
    · rintro p ⟨hp,hir⟩ i
      have a := hp 0 1
      have b := hp 1 2
      have c := hir 2
      norm_num [U] at a b c
      fin_cases i <;> norm_num [high] <;> linarith
  have h := (rochet U).mp ⟨_, g.1.1⟩
  refine ⟨h, (greatest h).unique g, ⟨⟨_,g.1.1,g.1.2,rfl⟩,?_⟩,rfl⟩
  rintro _ ⟨p,hp,hir,rfl⟩
  exact g.2 ⟨hp,hir⟩ 0

end
end Vohra.InterimProgram.Unused
