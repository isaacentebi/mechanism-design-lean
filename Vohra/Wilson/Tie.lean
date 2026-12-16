module

public import Vohra.Wilson.Differential
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! Page 141. At a tie between two free goods the indirect utility can
have two different supporting vectors, even at an interior type. -/

namespace Vohra.Wilson.Tie
open IC.Geometry Set Filter Topology
noncomputable section

abbrev Point := Fin 2 → ℝ
def square : Set Point := Icc 0 1
def center : Point := fun _ => 1 / 2
def preferred (t : Point) : Point := if t 0 ≤ t 1 then ![0,1] else ![1,0]

private theorem payoff (s : Point) : rent dot preferred 0 s = max (s 0) (s 1) := by
  by_cases h : s 0 ≤ s 1
  · simp [rent, dot, dotProduct, preferred, h, Fin.sum_univ_two]
  · simp [rent, dot, dotProduct, preferred, h, Fin.sum_univ_two, max_eq_left (le_of_not_ge h)]

private theorem center_inside : center ∈ interior square := by
  have hn : ∀ᶠ s in 𝓝 center, ∀ i, s i ∈ Ioo (0 : ℝ) 1 := by
    apply eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by norm_num [center]) (by norm_num [center]))
  exact mem_interior_iff_mem_nhds.mpr (hn.mono fun _ hs =>
    ⟨fun i => (hs i).1.le,fun i => (hs i).2.le⟩)

/-- For one buyer with private values in the unit square and payoff equal to the value received
minus the price, giving exactly one of two goods for free according to the higher reported value
and favoring the second good at ties makes honesty optimal even though utility has no derivative
at the interior tie (1/2, 1/2). -/
theorem nondifferentiable :
    Obeys square dot preferred 0 ∧ center ∈ interior square ∧
    ¬ DifferentiableWithinAt ℝ (rent dot preferred 0) square center := by
  refine ⟨?_,center_inside,?_⟩
  · intro t _ s _
    change t ⬝ᵥ preferred s - 0 ≤ rent dot preferred 0 t
    rw [payoff]
    by_cases h : s 0 ≤ s 1 <;> simp [preferred,h,dotProduct,Fin.sum_univ_two]
  · intro hd
    have h := hd.differentiableAt (mem_interior_iff_mem_nhds.mp center_inside)
    have h₁ := support_derivative (z := ![1,0]) center_inside h (by
      intro t _
      simp [payoff,center,dotProduct,Fin.sum_univ_two])
    have h₂ := support_derivative (z := ![0,1]) center_inside h (by
      intro t _
      simp [payoff,center,dotProduct,Fin.sum_univ_two])
    have he := congrArg (fun D : Point →L[ℝ] ℝ => D ![1,0]) (h₁.unique h₂)
    norm_num [differential_apply,dotProduct,Fin.sum_univ_two] at he

end
end Vohra.Wilson.Tie
