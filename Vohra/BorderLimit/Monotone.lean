module

public import Vohra.BorderLimit.Mass
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! The winning probability is constrained only on [0,1]. A monotone
schedule can jump at any point, including a bin boundary. The sum of
the changes from left to right endpoints still telescopes. -/

namespace Vohra.BorderLimit
open MeasureTheory Set Filter Vohra.Continuous.Grid
open Vohra.Continuous (Law)
noncomputable section

structure Shape (A : ℝ → ℝ) : Prop where
  mono : MonotoneOn A (Icc 0 1)
  bounds : ∀ t ∈ Icc (0 : ℝ) 1, A t ∈ Icc 0 1

variable {n : ℕ} {A : ℝ → ℝ} {a : Bin n → ℝ}

def extend (A : ℝ → ℝ) (t : ℝ) := A (max 0 (min 1 t))

theorem clamp_mem (t : ℝ) : max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem extend_eq (A : ℝ → ℝ) : EqOn (extend A) A (Icc 0 1) := by
  intro t ht
  rw [extend,min_eq_right ht.2,max_eq_right ht.1]

theorem Shape.extend_mono (h : Shape A) : Monotone (extend A) :=
  fun s t hst => h.mono (clamp_mem s) (clamp_mem t)
    (max_le_max le_rfl (min_le_min le_rfl hst))

theorem Shape.extend_bounds (h : Shape A) (t : ℝ) : extend A t ∈ Icc (0 : ℝ) 1 :=
  h.bounds _ (clamp_mem t)

theorem Shape.integrable (h : Shape A) (F : Law 0 1) : Integrable A F.μ :=
  (F.integrable_iff A).mpr (Continuous.mul_mono_integrable F.le F.integrable h.mono)

theorem shape_embed (hm : Monotone a) (hb : ∀ k, a k ∈ Icc (0 : ℝ) 1) :
    Shape (embed a) :=
  ⟨(hm.comp (index_mono n)).monotoneOn _,fun t _ => hb (index n t)⟩

def Between (A : ℝ → ℝ) (a : Bin n → ℝ) : Prop :=
  ∀ k, a k ∈ Icc (A (low k)) (A (high k))

theorem Between.mono (h : Between A a) (ha : Shape A) : Monotone a := by
  intro k j hj
  rcases hj.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (h k).2.trans ((ha.mono (high_in k) (low_in j) (gap lt)).trans (h j).1)

theorem Between.bounds (h : Between A a) (ha : Shape A) (k : Bin n) :
    a k ∈ Icc (0 : ℝ) 1 :=
  ⟨(ha.bounds _ (low_in k)).1.trans (h k).1,(h k).2.trans (ha.bounds _ (high_in k)).2⟩

theorem Between.shape (h : Between A a) (ha : Shape A) : Shape (embed a) :=
  shape_embed (h.mono ha) (h.bounds ha)

/-- For any real-valued schedule the sum of changes over the closed equal bins equals the top value minus the bottom value. -/
theorem sum_changes (A : ℝ → ℝ) (n : ℕ) :
    ∑ k : Bin n, (A (high k) - A (low k)) = A 1 - A 0 := by
  let f (j : ℕ) := A ((j : ℝ) / (n + 1 : ℝ))
  have e (k : Bin n) : A (high k) - A (low k) = f (k.val + 1) - f k.val := by
    rw [high_eq,low]
    simp only [f,Nat.cast_succ]
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1) - f j),Finset.sum_range_sub]
  simp [f,div_self (show (n : ℝ) + 1 ≠ 0 by positivity)]

variable (F : Law 0 1)

theorem cell_bounds (ha : Shape A) (k : Bin n) :
    ∀ᵐ t ∂F.μ.restrict (cell k), A t ∈ Icc (A (low k)) (A (high k)) := by
  filter_upwards [ae_restrict_of_ae F.ae_mem,ae_restrict_mem (cell_measurable k)] with t ht he
  have hc := contains n ht
  rw [show index n t = k from he] at hc
  exact ⟨ha.mono (low_in k) ht hc.1,ha.mono ht (high_in k) hc.2⟩

/-- Under a unit-interval density positive almost everywhere, the average of a nondecreasing probability schedule in each bin lies between its two endpoint values. -/
theorem between_average (hf : F.Positive) (ha : Shape A) (n : ℕ) :
    Between A (average F n A) := by
  intro k
  have hp := mass_positive F hf k
  have hi : Integrable A (F.μ.restrict (cell k)) := (ha.integrable F).integrableOn
  have lo : (∫ _t in cell k, A (low k) ∂F.μ) ≤ ∫ t in cell k, A t ∂F.μ :=
    integral_mono_ae (integrable_const _) hi ((cell_bounds F ha k).mono fun _ ht => ht.1)
  have up : (∫ t in cell k, A t ∂F.μ) ≤ ∫ _t in cell k, A (high k) ∂F.μ :=
    integral_mono_ae hi (integrable_const _) ((cell_bounds F ha k).mono fun _ ht => ht.2)
  rw [setIntegral_const,smul_eq_mul] at lo up
  constructor
  · rw [← mul_le_mul_iff_right₀ hp,average_mul F hf]
    exact lo
  rw [← mul_le_mul_iff_right₀ hp,average_mul F hf]
  exact up

end
end Vohra.BorderLimit
