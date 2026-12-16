module

public import Vohra.Continuous.Border
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-! Section 6.2.7, p. 134.  The same set for every bidder suffices
when the type law and the interim allocation are common. -/

namespace Vohra.Continuous.Cuts
open MeasureTheory Set
noncomputable section

variable {a b : ℝ}

/-- The common-set inequalities on page 134, with the density on the type interval. -/
def Inequalities (F : Law a b) (n : ℕ) (A : ℝ → ℝ) : Prop :=
  ∀ S : Set ℝ, MeasurableSet S → S ⊆ Icc a b →
    (n : ℝ) * (∫ t in S, F.pdf t * A t) ≤ 1 - (1 - ∫ t in S, F.pdf t) ^ n

/-- For a common density on a compact type interval and a common interim function,
the density tests on the interval equal the probability tests on all measurable sets. -/
theorem measure_iff (F : Law a b) (n : ℕ) (A : ℝ → ℝ) :
    Inequalities F n A ↔ ∀ S : Set ℝ, MeasurableSet S →
      (n : ℝ) * (∫ t in S, A t ∂F.μ) ≤ 1 - (1 - F.μ.real S) ^ n := by
  have mass {S : Set ℝ} (hs : MeasurableSet S) (sub : S ⊆ Icc a b) :
      F.μ.real S = ∫ t in S, F.pdf t := by
    simpa using F.setIntegral_eq hs sub (fun _ => 1)
  constructor
  · intro h S hs
    have eq : S ∩ Icc a b =ᵐ[F.μ] S :=
      inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.mpr F.ae_mem)
    have hm := hs.inter (measurableSet_Icc (a := a) (b := b))
    rw [← setIntegral_congr_set eq, ← measureReal_congr eq,
      F.setIntegral_eq hm inter_subset_right, mass hm inter_subset_right]
    exact h _ hm inter_subset_right
  intro h S hs sub
  rw [← F.setIntegral_eq hs sub, ← mass hs sub]
  exact h S hs

variable (I : Type) [Fintype I] [Nonempty I]

private theorem product_bound (x : I → ℝ) (nn : ∀ i, 0 ≤ x i) :
    (Fintype.card I : ℝ) * ∏ i, x i ≤ ∑ i, (x i) ^ Fintype.card I := by
  have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have total : ∑ _ : I, (Fintype.card I : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_inv_cancel₀ pos.ne']
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : I => (Fintype.card I : ℝ)⁻¹) (fun i => (x i) ^ Fintype.card I)
    (fun _ _ => (inv_pos.mpr pos).le) total (fun i _ => pow_nonneg (nn i) _)
  have root (i : I) := Real.pow_rpow_inv_natCast (nn i)
    (show Fintype.card I ≠ 0 from Fintype.card_ne_zero)
  simp only [root, ← Finset.mul_sum] at h
  exact (le_inv_mul_iff₀ pos).mp h

/-- For n ≥ 1 independent bids from one density on a compact interval with common interim
winning chances for one item, checking that total promises never exceed the probability of a
matching bid for every common measurable set is equivalent to checking every choice of one
measurable set per bidder. -/
theorem common_sets (F : Law a b) (A : ℝ → ℝ) :
    Inequalities F (Fintype.card I) A ↔
      ∀ S : I → Set ℝ, (∀ i, MeasurableSet (S i)) →
        (∑ i, ∫ t in S i, A t ∂F.μ) ≤ 1 - ∏ i, (1 - F.μ.real (S i)) := by
  rw [measure_iff]
  constructor
  · intro h S hs
    have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => h (S i) (hs i)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at sum
    have mean := product_bound I (fun i => 1 - F.μ.real (S i))
      (fun _ => sub_nonneg.mpr measureReal_le_one)
    have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [mul_sub, mul_one]
    exact sum.trans (sub_le_sub_left mean _)
  intro h S hs
  simpa only [Finset.sum_const, nsmul_eq_mul, Finset.prod_const, Finset.card_univ] using
    h (fun _ => S) (fun _ => hs)

end
end Vohra.Continuous.Cuts
