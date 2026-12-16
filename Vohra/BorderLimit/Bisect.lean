module

public import Vohra.BorderLimit.Hausdorff

@[expose] public section

/-! A jump at a probability median of one bin gives a lower bound
against every schedule constant on that bin. -/

namespace Vohra.BorderLimit
open MeasureTheory Set Vohra.Continuous.Grid
open Vohra.Continuous (Law)
noncomputable section

variable {n : ℕ} (F : Law 0 1)

theorem largest_attained (n : ℕ) : ∃ k : Bin n, mass F n k = largest F n := by
  obtain ⟨k,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (mass F n)
  exact ⟨k,e.symm⟩

theorem largest_le_one (n : ℕ) : largest F n ≤ 1 := by
  obtain ⟨k,e⟩ := largest_attained F n
  rw [← e]
  exact measureReal_le_one

theorem largest_pos (hf : F.Positive) (n : ℕ) : 0 < largest F n :=
  (mass_positive F hf (0 : Bin n)).trans_le (mass_le_largest _ _)

structure Bisects (k : Bin n) (z : ℝ) : Prop where
  mem : z ∈ Icc (low k) (high k)
  left : F.μ.real (Ioc (low k) z) = mass F n k / 2
  right : F.μ.real (Ioc z (high k)) = mass F n k / 2

/-- Under any probability density on the unit interval, each bin admits a cutoff dividing its probability equally in two. -/
theorem bisect (k : Bin n) : ∃ z, Bisects F k z := by
  have hc := (continuous_cdf F).mono (Icc_subset_Icc (low_nonneg k) (high_le k))
  have hm : 0 ≤ mass F n k := measureReal_nonneg
  rw [mass_cdf] at hm
  have hp : (F.cdf (low k) + F.cdf (high k)) / 2 ∈ Icc (F.cdf (low k)) (F.cdf (high k)) :=
    ⟨by linarith,by linarith⟩
  obtain ⟨z,hz,e⟩ := intermediate_value_Icc (low_lt k).le hc hp
  have h : z ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc (low_nonneg k) (high_le k) hz
  refine ⟨z,hz,?_,?_⟩
  · rw [interval_mass F (low_in k) h hz.1,e,mass_cdf]
    ring
  rw [interval_mass F h (high_in k) hz.2,e,mass_cdf]
  ring

def jump (d z t : ℝ) := if z < t then d else 0

theorem jump_shape {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) (z : ℝ) : Shape (jump d z) := by
  constructor
  · intro s _ t _ hst
    by_cases h : z < s
    · simp [jump,h,h.trans_le hst]
    simp only [jump,ite_eq_right h]
    split <;> first | exact hd.1 | exact le_rfl
  intro t _
  unfold jump
  split
  · exact hd
  exact left_mem_Icc.mpr zero_le_one

variable {k : Bin n} {z d : ℝ}

theorem Bisects.cell_error (h : Bisects F k z) (hd : d ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    (∫ t in cell k, |jump d z t - c| ∂F.μ) = mass F n k / 2 * (|c| + |d - c|) := by
  have hi : Integrable (fun t => |jump d z t - c|) F.μ :=
    (((jump_shape hd z).integrable F).sub (integrable_const _)).abs
  have dis : Disjoint (Ioc (low k) z) (Ioc z (high k)) :=
    disjoint_left.mpr fun _ hl hr => (not_lt.mpr hl.2) hr.1
  have left : EqOn (fun t => |jump d z t - c|) (fun _ => |c|) (Ioc (low k) z) := by
    intro t ht
    simp [jump,not_lt.mpr ht.2]
  have right : EqOn (fun t => |jump d z t - c|) (fun _ => |d - c|) (Ioc z (high k)) := by
    intro t ht
    simp [jump,ht.1]
  rw [setIntegral_congr_set (cell_ae F k),← Ioc_union_Ioc_eq_Ioc h.mem.1 h.mem.2,
    setIntegral_union dis measurableSet_Ioc hi.integrableOn hi.integrableOn,
    setIntegral_congr_fun measurableSet_Ioc left,setIntegral_congr_fun measurableSet_Ioc right,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,h.left,h.right,mul_add]

/-- Under any unit-interval density, a probability jump at a bin median has L¹ distance at least half the bin's mass times the jump height from every step schedule on that grid. -/
theorem Bisects.dist_le (h : Bisects F k z) (hd : d ∈ Icc (0 : ℝ) 1) (a : Bin n → ℝ) :
    mass F n k / 2 * d ≤ dist (rep F (jump d z)) (rep F (embed a)) := by
  have hi := (jump_shape hd z).integrable F
  rw [dist_rep F hi (integrable_embed F a),split_error F hi]
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∫ t in cell j, |jump d z t - a j| ∂F.μ)
    (fun j _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ k))
  rw [h.cell_error F hd]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg measureReal_nonneg zero_le_two)
  linarith [le_abs_self (a k),le_abs_self (d - a k)]

end
end Vohra.BorderLimit
