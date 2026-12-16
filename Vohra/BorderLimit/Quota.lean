module

public import Vohra.BorderLimit.Bisect
public import Mathlib.Analysis.Convex.Mul

@[expose] public section

/-! The common Border inequality gives each bidder at most
`quota m p` probability of receiving the object on a set of mass p.
Concavity means that a flat positive allocation above a threshold
only needs to pass the test for the whole upper tail. -/

namespace Vohra.BorderLimit
open MeasureTheory Set
open Vohra.Continuous (Law)
noncomputable section

def quota (m : ℕ) (p : ℝ) : ℝ := (1 - (1 - p)^m) / m

variable (m : ℕ) [NeZero m] {p q d z : ℝ}

theorem count_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)

theorem one_div_bounds : 1 / (m : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg zero_le_one (count_pos m).le,
    (div_le_one (count_pos m)).mpr (by exact_mod_cast NeZero.pos m)⟩

theorem quota_mono (hpq : p ≤ q) (hq : q ≤ 1) : quota m p ≤ quota m q :=
  div_le_div_of_nonneg_right
    (sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hq) (sub_le_sub_left hpq _) _) _)
    (count_pos m).le

theorem quota_lower (hp : p ∈ Icc (0 : ℝ) 1) : p / m ≤ quota m p := by
  refine div_le_div_of_nonneg_right ?_ (count_pos m).le
  have h := pow_le_of_le_one (sub_nonneg.mpr hp.2) (sub_le_self 1 hp.1) (NeZero.ne m)
  linarith

theorem quota_upper (hp : p ≤ 1) : quota m p ≤ p := by
  rw [quota,div_le_iff₀ (count_pos m)]
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) m
  rw [← sub_eq_add_neg] at h
  linarith

theorem quota_pos (hp : 0 < p) (hp' : p ≤ 1) : 0 < quota m p :=
  (div_pos hp (count_pos m)).trans_le (quota_lower m ⟨hp.le,hp'⟩)

theorem quota_chord (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hd : q * d ≤ quota m q) : p * d ≤ quota m p := by
  rcases (hp.trans hpq).eq_or_lt with h|h
  · have e := le_antisymm (hpq.trans h.ge) hp
    simp [e,quota]
  let a := p / q
  have lo : 0 ≤ a := div_nonneg hp h.le
  have hi : a ≤ 1 := (div_le_one h).mpr hpq
  have ea : a * q = p := div_mul_cancel₀ _ h.ne'
  have cv := (convexOn_pow m).2
    (show 1 - q ∈ Ici (0 : ℝ) from sub_nonneg.mpr hq)
    (show (1 : ℝ) ∈ Ici 0 from zero_le_one) lo (sub_nonneg.mpr hi) (add_sub_cancel _ _)
  simp only [smul_eq_mul,one_pow,mul_one] at cv
  rw [show a * (1 - q) + (1 - a) = 1 - p by linarith] at cv
  calc
    p * d = a * (q * d) := by rw [← mul_assoc,ea]
    _ ≤ a * quota m q := mul_le_mul_of_nonneg_left hd lo
    _ ≤ quota m p := by
      rw [quota,quota,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (count_pos m).le

variable (F : Law 0 1)

theorem common_measure {A : ℝ → ℝ} :
    A ∈ common F m ↔ Shape A ∧ ∀ S : Set ℝ, MeasurableSet S →
      (∫ t in S, A t ∂F.μ) ≤ quota m (F.μ.real S) := by
  change Shape A ∧ Continuous.Cuts.Inequalities F m A ↔ _
  rw [Continuous.Cuts.measure_iff]
  simp only [quota,le_div_iff₀ (count_pos m),mul_comm (m : ℝ)]

theorem upper_mass (z : ℝ) : F.μ.real (Ioi z) = F.μ.real (Ioc z 1) := by
  apply measureReal_congr
  filter_upwards [F.ae_mem] with t ht
  simp [ht.2]

theorem jump_integral (S : Set ℝ) (d z : ℝ) :
    (∫ t in S, jump d z t ∂F.μ) = F.μ.real (S ∩ Ioi z) * d := by
  have e : jump d z = (Ioi z).indicator (fun _ => d) := by
    funext t
    simp [jump,indicator_apply]
  rw [e,setIntegral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul]

/-- With at least one bidder and a common unit-interval density, a fixed probability in [0,1] offered above a threshold and zero elsewhere passes all Border tests exactly when it passes the test for that upper tail. -/
theorem jump_iff (hd : d ∈ Icc (0 : ℝ) 1) :
    jump d z ∈ common F m ↔ F.μ.real (Ioi z) * d ≤ quota m (F.μ.real (Ioi z)) := by
  rw [common_measure]
  constructor
  · intro h
    simpa only [jump_integral,inter_self] using h.2 (Ioi z) measurableSet_Ioi
  intro h
  refine ⟨jump_shape hd z,fun S _ => ?_⟩
  rw [jump_integral]
  exact (quota_chord m measureReal_nonneg (measureReal_mono inter_subset_right)
    measureReal_le_one h).trans (quota_mono m (measureReal_mono inter_subset_left)
      measureReal_le_one)

/-- Under a common unit-interval density and at least one bidder, giving each bidder probability 1/m exactly above any fixed threshold yields a feasible monotone interim schedule. -/
theorem small_jump (z : ℝ) : jump (1 / (m : ℝ)) z ∈ common F m := by
  rw [jump_iff m F (one_div_bounds m),← mul_div_assoc,mul_one]
  exact quota_lower m ⟨measureReal_nonneg,measureReal_le_one⟩

end
end Vohra.BorderLimit
