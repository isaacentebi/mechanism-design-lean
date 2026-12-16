module

public import Vohra.BorderLimit.Sharp
public import Vohra.Continuous.Examples

@[expose] public section

/-! For uniform types, all bin masses equal the mesh size. The
sharp bound gives the exact distance and its first-order rate. -/

namespace Vohra.BorderLimit
open MeasureTheory Set Filter Vohra.Continuous.Grid
open Vohra.Continuous (Law uniform)
open scoped Topology
noncomputable section

theorem uniform_positive : uniform.Positive :=
  Eventually.of_forall fun _ _ => zero_lt_one

theorem uniform_mass {n : ℕ} (k : Bin n) : mass uniform n k = mesh n := by
  rw [mass_cdf]
  have e (x : ℝ) : uniform.cdf x = x := by simp [Law.cdf,uniform]
  rw [e,e,high,add_sub_cancel_left]

theorem uniform_largest (n : ℕ) : largest uniform n = mesh n := by
  obtain ⟨k,e⟩ := largest_attained uniform n
  exact e.symm.trans (uniform_mass k)

variable (m : ℕ) [NeZero m]

/-- With m positive and independent uniform bids on [0,1], the L¹ Hausdorff distance between the monotone symmetric Border regions at mesh Δ is exactly (1 − (1 − Δ/2)^m)/m. -/
theorem hausdorff_uniform (n : ℕ) :
    Metric.hausdorffDist (Q uniform m) (Qgrid uniform m n) =
      (1 - (1 - mesh n / 2)^m) / m := by
  have top := (uniform_mass (Fin.last n)).trans (uniform_largest n).symm
  rw [hausdorff_last uniform m uniform_positive n top,uniform_largest]
  rfl

/-- For any fixed positive number of independent uniform bids on [0,1], the L¹ Hausdorff distance between the monotone symmetric Border regions divided by the mesh tends to one half. -/
theorem hausdorff_uniform_ratio :
    Tendsto (fun n => Metric.hausdorffDist (Q uniform m) (Qgrid uniform m n) / mesh n)
      atTop (𝓝 (1 / 2)) := by
  have eq (n : ℕ) :
      Metric.hausdorffDist (Q uniform m) (Qgrid uniform m n) / mesh n =
        (∑ j ∈ Finset.range m, (1 - mesh n / 2)^j) / (2 * m : ℝ) := by
    rw [hausdorff_uniform,← geom_sum_mul_neg,sub_sub_cancel]
    have hn := mesh_pos n
    have hm := count_pos m
    field_simp
  simp_rw [eq]
  have lim : Tendsto (fun n => 1 - mesh n / 2) atTop (𝓝 1) := by
    simpa only [zero_div,sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (mesh_tendsto.div_const 2)
  have he : (∑ j ∈ Finset.range m, (1 : ℝ)^j) / (2 * m : ℝ) = 1 / 2 := by
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    have hm := count_pos m
    field_simp
  have h := (tendsto_finsetSum (Finset.range m) (fun j _ => lim.pow j)).div_const (2 * m : ℝ)
  rw [he] at h
  exact h

end
end Vohra.BorderLimit
