module

public import Vohra.ReportLaws.Permutations
public import Vohra.ReportLaws.Expectation

@[expose] public section

/-! A profitable permutation gives a genuine joint probability law, with
one atom for each truth and equal truth and report marginals. -/

namespace Vohra.ReportLaws
open IC MeasureTheory
open scoped ENNReal
noncomputable section
variable {T : Type} [MeasurableSpace T] {U : Table T ℝ}

/-- One unit of mass on each pair consisting of a truth and its assigned report. -/
def atoms (S : Finset T) (σ : Equiv.Perm S) : Measure (T × T) :=
  ∑ t : S, Measure.dirac ((t : T), (σ t : T))

/-- For a permutation of any finite subset of a measurable type space, putting one unit of
mass on each true type and its assigned report gives both marginals equal to the sum of unit
point masses at the selected types. -/
theorem atoms_marginals (S : Finset T) (σ : Equiv.Perm S) :
    (atoms S σ).fst = ∑ t : S, Measure.dirac (t : T) ∧
    (atoms S σ).snd = ∑ t : S, Measure.dirac (t : T) := by
  constructor
  · simp only [Measure.fst, atoms, Measure.map_finset_sum measurable_fst.aemeasurable,
      Measure.map_dirac' measurable_fst]
  · simp only [Measure.snd, atoms, Measure.map_finset_sum measurable_snd.aemeasurable,
      Measure.map_dirac' measurable_snd]
    exact Equiv.sum_comp σ (fun t : S => Measure.dirac (t : T))

/-- If singletons are measurable or the real gain before charges is jointly measurable, then
under unit mass on each type and its report in any finite permutation the gain is integrable
and its integral is the permutation’s total gain. -/
theorem atoms_integral (h : MeasurableSingletonClass T ∨ Measurable (gross U))
    (S : Finset T) (σ : Equiv.Perm S) :
    Integrable (gross U) (atoms S σ) ∧ ∫ z, gross U z ∂atoms S σ = permGain U S σ := by
  have ha (z : T × T) : Integrable (gross U) (Measure.dirac z) ∧
      ∫ x, gross U x ∂Measure.dirac z = gross U z := by
    rcases h with h | h
    · exact ⟨integrable_dirac eNorm_lt_top, integral_dirac _ _⟩
    · exact ⟨integrable_dirac' h.stronglyMeasurable eNorm_lt_top,
        integral_dirac' _ _ h.stronglyMeasurable⟩
  have hi : Integrable (gross U) (atoms S σ) :=
    integrable_finsetSum_measure.mpr (fun _ _ => (ha _).1)
  refine ⟨hi, ?_⟩
  rw [atoms, integral_finsetSum_measure (integrable_finsetSum_measure.mp hi)]
  exact Finset.sum_congr rfl fun _ _ => (ha _).2

/-- Uniform sampling over the truth–report pairs when the finite set is nonempty. -/
def permLaw (S : Finset T) (σ : Equiv.Perm S) : Measure (T × T) :=
  (S.card : ℝ≥0∞)⁻¹ • atoms S σ

/-- With measurable singletons or measurable gross gain, a profitable finite permutation yields an equal-marginal probability law whose expected gain is the total divided by the number of types. -/
theorem profitable_permLaw (h : MeasurableSingletonClass T ∨ Measurable (gross U))
    (S : Finset T) (σ : Equiv.Perm S) (hg : 0 < permGain U S σ) :
    IsProbabilityMeasure (permLaw S σ) ∧ (permLaw S σ).fst = (permLaw S σ).snd ∧
      Integrable (gross U) (permLaw S σ) ∧
      (∫ z, gross U z ∂permLaw S σ) = permGain U S σ / S.card ∧
      0 < ∫ z, gross U z ∂permLaw S σ := by
  have hs := nonempty_of_profitable hg
  have hn : (S.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  obtain ⟨hi,he⟩ := atoms_integral h S σ
  have eq : ∫ z, gross U z ∂permLaw S σ = permGain U S σ / S.card := by
    rw [permLaw, integral_smul_measure, he, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul, div_eq_inv_mul]
  refine ⟨⟨?_⟩, ?_, hi.smul_measure (ENNReal.inv_ne_top.mpr hn), eq,
    eq ▸ div_pos hg (Nat.cast_pos.mpr hs.card_pos)⟩
  · simpa [permLaw, atoms, smul_apply, sum_apply] using
      ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top S.card)
  · have hm := atoms_marginals S σ
    unfold permLaw Measure.fst Measure.snd
    rw [Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable, show Measure.map Prod.fst (atoms S σ) =
        Measure.map Prod.snd (atoms S σ) from hm.1.trans hm.2.symm]

/-- On any measurable type space with measurable singletons or measurable gross gain, testing all equal-marginal laws with integrable gains suffices for quasilinear implementation. -/
theorem implementable_of_laws (h : MeasurableSingletonClass T ∨ Measurable (gross U))
    (hl : NoProfitableLaw U) : Implementable U := by
  apply (finite_permutation_iff U).mpr
  intro S σ
  by_contra! hg
  obtain ⟨hp,he,hi,_,hpos⟩ := profitable_permLaw h S σ hg
  exact hpos.not_ge (hl _ hp he hi)

/-- If singletons or gross gains are measurable and truthful prices can be chosen measurably
whenever they exist, real prices can make honesty maximize value minus price exactly when every
joint probability law giving truth and report the same distribution and having integrable gross
gain has nonpositive expected gain. -/
theorem laws_iff (h : MeasurableSingletonClass T ∨ Measurable (gross U))
    (hm : Implementable U → ∃ p, Measurable p ∧ Honest U p) :
    Implementable U ↔ NoProfitableLaw U := by
  refine ⟨fun hi => ?_, implementable_of_laws h⟩
  obtain ⟨p,hp,hh⟩ := hm hi
  exact noProfitableLaw_of_honest hh hp

/-- For any real private values on a type space where every subset is measurable, real charges can
make honesty maximize value minus charge exactly when every joint probability law giving truth and
report the same distribution and having integrable gross gain has nonpositive expected gain
(4.2.2). -/
theorem discrete_iff [DiscreteMeasurableSpace T] (U : Table T ℝ) :
    Implementable U ↔ NoProfitableLaw U := by
  apply laws_iff (.inl inferInstance)
  rintro ⟨p,hp⟩
  exact ⟨p, Measurable.of_discrete, hp⟩

end
end Vohra.ReportLaws
