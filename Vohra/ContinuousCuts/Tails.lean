module

public import Vohra.ContinuousCuts.Common

@[expose] public section

/-! Section 6.2.7, p. 134.  For a nondecreasing interim function,
move a test set to the upper tail of the same probability. -/

namespace Vohra.Continuous.Cuts
open MeasureTheory Set
noncomputable section

variable {a b : ℝ} {A : ℝ → ℝ} (F : Law a b)

/-- For a density on a compact type interval and a cutoff in that interval,
the probability of missing the strict upper tail equals the distribution function at the cutoff. -/
theorem tail_miss {s : ℝ} (hs : s ∈ Icc a b) :
    1 - F.μ.real (Ioc s b) = F.cdf s := by
  have sub : Ioc s b ⊆ Icc a b := fun _ ht => ⟨hs.1.trans ht.1.le, ht.2⟩
  have mass : F.μ.real (Ioc s b) = ∫ t in s..b, F.pdf t := by
    rw [intervalIntegral.integral_of_le hs.2]
    simpa using F.setIntegral_eq measurableSet_Ioc sub (fun _ => 1)
  obtain ⟨l,r⟩ := (IntervalIntegrable.trans_iff (show s ∈ uIcc a b by
    rwa [uIcc_of_le F.le])).mp F.integrable
  rw [mass, sub_eq_iff_eq_add]
  exact ((intervalIntegral.integral_add_adjacent_intervals l r).trans F.total).symm

/-- Under a density on a compact interval, the integral of a nondecreasing interim
function over any measurable set is bounded by its integral over an upper tail of equal probability. -/
theorem maximal_tail (mono : MonotoneOn A (Icc a b)) {S : Set ℝ} (hS : MeasurableSet S) :
    ∃ s ∈ Icc a b, F.μ.real (Ioc s b) = F.μ.real S ∧
      (∫ t in S, A t ∂F.μ) ≤ ∫ t in Ioc s b, A t ∂F.μ := by
  have cont : ContinuousOn F.cdf (Icc a b) := by
    simpa only [uIcc_of_le F.le] using F.cdf_ac.continuousOn
  have range : 1 - F.μ.real S ∈ Icc (F.cdf a) (F.cdf b) := by
    unfold Law.cdf
    rw [intervalIntegral.integral_same, F.total]
    exact ⟨sub_nonneg.mpr measureReal_le_one, sub_le_self _ measureReal_nonneg⟩
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc F.le cont range
  have mass : F.μ.real (Ioc s b) = F.μ.real S := by
    simpa only [sub_right_inj] using (tail_miss F hs).trans eq
  refine ⟨s,hs,mass,?_⟩
  have hi := (F.integrable_iff A).mpr (mul_mono_integrable F.le F.integrable mono)
  -- After subtracting the cutoff value, added points contribute nonnegative
  -- amounts and removed points contribute nonpositive amounts.
  have cmp : (∫ t in S, A t - A s ∂F.μ) ≤ ∫ t in Ioc s b, A t - A s ∂F.μ := by
    classical
    have hj := hi.sub (integrable_const (A s))
    rw [← integral_indicator hS, ← integral_indicator measurableSet_Ioc]
    apply integral_mono_ae (hj.indicator hS) (hj.indicator measurableSet_Ioc)
    filter_upwards [F.ae_mem] with t ht
    simp only [indicator_apply, mem_Ioc, ht.2, and_true]
    split_ifs with h k l
    · exact le_rfl
    · exact sub_nonpos.mpr (mono ht hs (le_of_not_gt k))
    · exact sub_nonneg.mpr (mono hs ht l.le)
    · exact le_rfl
  rw [integral_sub hi.integrableOn (integrable_const _),
    integral_sub hi.integrableOn (integrable_const _), setIntegral_const, setIntegral_const,
    mass, sub_le_sub_iff_right] at cmp
  exact cmp

/-- For finitely many independent bids from one density on a compact interval with common
nondecreasing interim winning chances for one item, total promises on each common measurable set
never exceed the probability of at least one bid in it exactly when the same bound holds above
every cutoff in the interval. -/
theorem tails_iff (n : ℕ) (mono : MonotoneOn A (Icc a b)) :
    Inequalities F n A ↔ ∀ s ∈ Icc a b,
      (n : ℝ) * (∫ t in s..b, F.pdf t * A t) ≤ 1 - F.cdf s ^ n := by
  rw [measure_iff]
  have tail (s : ℝ) (hs : s ∈ Icc a b) :
      (n : ℝ) * (∫ t in Ioc s b, A t ∂F.μ) ≤ 1 - (1 - F.μ.real (Ioc s b)) ^ n ↔
      (n : ℝ) * (∫ t in s..b, F.pdf t * A t) ≤ 1 - F.cdf s ^ n := by
    have sub : Ioc s b ⊆ Icc a b := fun _ ht => ⟨hs.1.trans ht.1.le, ht.2⟩
    rw [F.setIntegral_eq measurableSet_Ioc sub, tail_miss F hs, intervalIntegral.integral_of_le hs.2]
  constructor
  · intro h s hs
    exact (tail s hs).mp (h _ measurableSet_Ioc)
  intro h S hS
  obtain ⟨s,hs,mass,le⟩ := maximal_tail F mono hS
  rw [← mass]
  exact (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans ((tail s hs).mpr (h s hs))

end
end Vohra.Continuous.Cuts
