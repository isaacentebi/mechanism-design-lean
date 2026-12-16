module

public import Vohra.Wilson.Uniform
public import Vohra.Wilson.Quantity

@[expose] public section

/-! Page 149 calls 6.57 the discrete analogue of 6.38.
The formulas agree in the limit even at the exclusion threshold. -/

namespace Vohra.Wilson.Uniform
open Filter Topology
noncomputable section

variable {n : ℕ}

private theorem correction (i : Fin n) :
    marginal i = (3 * radius i ^ 2 - 1) / (2 * radius i) -
      (1 - radius i) / (2 * radius i * n) := by
  have hn := size_pos i
  have hi := index_pos i
  unfold marginal radius
  field_simp
  ring

/-- For rings numbered 1 through n at radii i/n with probabilities 2i/[n(n+1)], Wilson’s discrete
length in equation 6.57 never exceeds the continuous length in equation 6.38 and falls short by at
most 1/(2n) at every ring. -/
theorem error_bound (i : Fin n) :
    0 ≤ Disk.quantity (radius i) - lengthAt i ∧
    Disk.quantity (radius i) - lengthAt i ≤ 1 / (2 * n) := by
  have hn := size_pos i
  have hr := radius_pos i
  have h1 : radius i ≤ 1 := by
    rw [radius,div_le_iff₀ hn,one_mul,index]
    exact_mod_cast i.isLt
  let v := (3 * radius i ^ 2 - 1) / (2 * radius i)
  let d := (1 - radius i) / (2 * radius i * n)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr h1) (by positivity)
  rw [Disk.quantity_eq hr.le, length_eq, positivePart, correction]
  change 0 ≤ max 0 v - max 0 (v - d) ∧ max 0 v - max 0 (v - d) ≤ _
  refine ⟨sub_nonneg.mpr (max_le_max le_rfl (sub_le_self _ hd)), ?_⟩
  rcases le_total (radius i) (1 / 2 : ℝ) with h | h
  · have hv : v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    rw [max_eq_left hv, max_eq_left ((sub_le_self _ hd).trans hv), sub_self]
    positivity
  have hd' : d ≤ 1 / (2 * n) := by
    unfold d
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h hn.le]
  apply le_trans _ hd'
  rw [sub_le_iff_le_add]
  exact max_le (add_nonneg hd (le_max_left _ _)) (by linarith [le_max_right 0 (v-d)])

/-- On grids with rings numbered 1 through n at radii i/n and probabilities 2i/[n(n+1)], if n
tends to infinity and the selected radii approach r, Wilson’s discrete lengths at those rings
converge to the continuous length at r (6.57 and 6.38). -/
theorem tends_to_quantity {N : ℕ → ℕ} (i : ∀ m, Fin (N m))
    (hn : Tendsto N atTop atTop) {r : ℝ} (hr : Tendsto (fun m => radius (i m)) atTop (𝓝 r)) :
    Tendsto (fun m => lengthAt (i m)) atTop (𝓝 (Disk.quantity r)) := by
  have hN : Tendsto (fun m => (N m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hstep : Tendsto (fun m => 1 / (2 * (N m : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hN.const_mul_atTop (by norm_num))
  have he := squeeze_zero (fun m => (error_bound (i m)).1) (fun m => (error_bound (i m)).2) hstep
  simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using
    ((Disk.continuous_quantity.tendsto r).comp hr).sub he

end
end Vohra.Wilson.Uniform
