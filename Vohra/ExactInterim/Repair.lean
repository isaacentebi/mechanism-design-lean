module

public import Vohra.ExactInterim.Target
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section

/-! Section 6.2.7, p. 134. Matching every set of reports identifies interim
probabilities almost everywhere. A change on exceptional reports then makes
the match exact while retaining feasibility on the whole type box. -/

namespace Vohra.MeasureFlow
open MeasureTheory Set Function Vohra.Continuous
open Vohra.Optimal (Rule offers)
noncomputable section

variable {a b : ℝ} {I : Type} [Fintype I] [DecidableEq I]
  (F : I → Law a b) {x : Rule I ℝ}

private theorem trace_eq_interim (hx : Feasible a b x) (i : I) {S : Set ℝ}
    (hs : MeasurableSet S) :
    trace (joint F) x i {r | id r i ∈ S} = ∫ t in S, interim F x i t ∂(F i).μ := by
  have hr : MeasurableSet {r : I → ℝ | id r i ∈ S} := hs.preimage (measurable_pi_apply i)
  have hw : Integrable (S.indicator (1 : ℝ → ℝ)) (F i).μ :=
    (integrable_const (1 : ℝ)).indicator hs
  rw [trace, ← integral_indicator hr, ← integral_indicator hs]
  refine Eq.trans ?_ ((weighted_eq F hx i hw).trans ?_)
  · apply integral_congr_ae
    filter_upwards with r
    by_cases h : r i ∈ S <;> simp [h]
  · simp only [← indicator_mul_left, Pi.one_apply, one_mul]

variable (A : I → ℝ → ℝ) (hm : ∀ i, Measurable (A i))
  (hb : ∀ i t, t ∈ Icc a b → A i t ∈ Icc 0 1)
include hm hb

/-- For finitely many independent bidders with densities on a compact interval
and measurable targets between zero and one there, a feasible rule matching
the target mass of every measurable set attains each target almost surely. -/
theorem interim_ae_of_match (hx : Feasible a b x)
    (matchAll : ∀ i S, MeasurableSet S → matchSet (joint F) id (target F A) x i S)
    (i : I) : interim F x i =ᵐ[(F i).μ] A i := by
  have hi : Integrable (interim F x i) (F i).μ :=
    ((replace_preserving F i).integrable_comp_of_integrable (hx.integrable F i)).integral_prod_left
  refine hi.ae_eq_of_forall_setIntegral_eq _ _ (target_integrable F A hm hb i) ?_
  intro S hs _
  rw [← trace_eq_interim F hx i hs, ← target_real F A hm hb i hs]
  exact matchAll i S hs

/-- For finitely many independent bids with densities on a common compact interval and
measurable target winning chances in [0,1] there, a measurable lottery awarding at most one item
that matches each target almost surely after averaging over rivals can be adjusted to remain
feasible and measurable and match every target at every allowed report, including both
endpoints. -/
theorem exact_of_ae (hx : Feasible a b x) (he : ∀ i, interim F x i =ᵐ[(F i).μ] A i) :
    ∃ y, Feasible a b y ∧ ∀ i, EqOn (interim F y i) (A i) (Icc a b) := by
  classical
  let N (i : I) := {t | interim F x i t ≠ A i t}
  have hN (i : I) : MeasurableSet (N i) := by
    have hq : Measurable (interim F x i) :=
      (((hx.1 i).comp (measurable_replace i)).stronglyMeasurable.integral_prod_right'
        (ν := joint F)).measurable
    exact (measurableSet_eq_fun hq (hm i)).compl
  have avoid : ∀ᵐ r ∂joint F, ∀ j, r j ∉ N j :=
    ae_all_iff.mpr fun j =>
      (Measure.tendsto_eval_ae_ae (μ := fun i => (F i).μ) (i := j)).eventually
        ((he j).mono fun _ h => not_not_intro h)
  -- Only a bidder with no exceptional opponent can receive anything.
  let clear (i : I) (r : I → ℝ) := ∀ j, j ≠ i → r j ∉ N j
  let y : Rule I ℝ := fun r i =>
    if clear i r then (if r i ∈ N i then A i (r i) else x r i) else 0
  refine ⟨y, ⟨fun i => ?_, fun r hr => ⟨fun i => ?_, ?_⟩⟩, ?_⟩
  · have hc : MeasurableSet {r | clear i r} := by
      simp only [clear, ofPred_forall]
      exact .iInter fun j => .iInter fun _ => (hN j).compl.preimage (measurable_pi_apply j)
    exact Measurable.ite hc (Measurable.ite ((hN i).preimage (measurable_pi_apply i))
      ((hm i).comp (measurable_pi_apply i)) (hx.1 i)) measurable_const
  · dsimp only [y]
    split_ifs
    · exact (hb i _ (hr i)).1
    · exact (hx.2 r hr).1 i
    · exact le_rfl
  · by_cases bad : ∃ i, r i ∈ N i
    · obtain ⟨i, hi⟩ := bad
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · by_cases hc : clear i r
        · simpa [y, hc, hi] using (hb i _ (hr i)).2
        simp [y, hc]
      · intro j _ hj
        have hc : ¬ clear j r := fun h => h i hj.symm hi
        simp [y, hc]
    have hy (i : I) : y r i = x r i := by
      have hn (j : I) : r j ∉ N j := fun h => bad ⟨j, h⟩
      have hc : clear i r := fun j _ => hn j
      simp [y, hc, hn i]
    simpa only [hy] using (hx.2 r hr).2
  · intro i t _
    -- Fixing any own report leaves every opponent's coordinate unchanged.
    have hfix : interim F y i t =
        ∫ r, (if t ∈ N i then A i t else offers x i r t) ∂joint F := by
      apply integral_congr_ae
      filter_upwards [avoid] with r hr
      have hc : clear i (update r i t) := by
        intro j hj
        rw [update_of_ne hj]
        exact hr j
      simp [offers, y, hc]
    rw [hfix]
    by_cases ht : t ∈ N i
    · simp [ht]
    simp only [ite_eq_right ht]
    exact not_ne_iff.mp ht

/-- For finitely many independent bids with densities on a common compact interval and
measurable target winning chances in [0,1] there, if a measurable lottery awarding at most one
item matches each bidder’s total promise on every measurable report set, such a lottery can
match each bidder’s interim chance at every allowed report, including both endpoints. -/
theorem exact_of_implements (h : Implements (joint F) id (target F A)) :
    ∃ x, Feasible a b x ∧ ∀ i, EqOn (interim F x i) (A i) (Icc a b) := by
  obtain ⟨x, hx, hmatch⟩ := h
  have hf : Feasible a b x := ⟨hx.meas, fun r _ => ⟨hx.nn r, hx.cap r⟩⟩
  exact exact_of_ae F A hm hb hf (interim_ae_of_match F A hm hb hf hmatch)

end
end Vohra.MeasureFlow
