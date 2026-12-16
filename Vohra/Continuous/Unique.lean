module

public import Vohra.Continuous.Approximation
public import Vohra.Continuous.Limits

@[expose] public section

/-! Section 6.2.7.  Strict score monotonicity and independence rule out
ties, including ties with withholding, almost surely. -/

namespace Vohra.Continuous
open MeasureTheory Set Function Filter
open Vohra.Optimal (Rule share winners)
open scoped Topology
noncomputable section

variable {I : Type} [Fintype I]

def lotteries (I : Type) [Fintype I] : Set (I → ℝ) :=
  (univ.pi fun _ => Icc (0 : ℝ) 1) ∩ {y | ∑ i, y i ≤ 1}

theorem lotteries_compact (I : Type) [Fintype I] : IsCompact (lotteries I) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem Feasible.mem {x : Rule I ℝ} (h : Feasible 0 1 x) {r : I → ℝ} (hr : InBox 0 1 r) :
    x r ∈ lotteries I :=
  ⟨mem_univ_pi.mpr fun i => ⟨(h.2 r hr).1 i,
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h.norm_le hr i)⟩,
    (h.2 r hr).2⟩

variable [DecidableEq I]

/-- For distinct nonzero real scores on a finite set of bidders, every feasible one-object lottery other than the highest nonnegative score rule has strictly smaller score-weighted allocation. -/
theorem unique_share {s : I → ℝ} (hi : Injective s) (hn : ∀ i, s i ≠ 0)
    {y : I → ℝ} (hy : y ∈ lotteries I) (hne : y ≠ share s) :
    ∑ i, s i * y i < ∑ i, s i * share s i := by
  have hp (i : I) := (mem_univ_pi.mp hy.1 i).1
  by_contra! h
  apply hne
  rcases (winners s).eq_empty_or_nonempty with hw | ⟨k,hk⟩
  · have hneg (i : I) : s i < 0 := by
      obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ s ⟨i,Finset.mem_univ _⟩
      by_contra! he
      have hh : j ∈ winners s := Optimal.mem_winners.mpr
        ⟨he.trans (hj i (Finset.mem_univ _)), fun l => hj l (Finset.mem_univ _)⟩
      simp [hw] at hh
    simp [share, hw] at h
    funext i
    have hle (j : I) (_ : j ∈ Finset.univ) : s j * y j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hneg j).le (hp j)
    have he := (Finset.sum_eq_sum_iff_of_le hle).mp
      (le_antisymm (Finset.sum_le_sum hle) (by simpa using h)) i (Finset.mem_univ _)
    simpa [share, hw] using (mul_eq_zero.mp he).resolve_left (hn i)
  obtain ⟨hpos,hmax⟩ := Optimal.mem_winners.mp hk
  have hpos' := lt_of_le_of_ne hpos (Ne.symm (hn k))
  have hs : winners s = {k} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hk, ?_⟩
    exact fun j hj => hi (le_antisymm (hmax j) ((Optimal.mem_winners.mp hj).2 k))
  have he : (∑ i, s i * share s i) = s k := by
    simp [share, hs, mul_ite]
  rw [he] at h
  have hle (i : I) (_ : i ∈ Finset.univ) : s i * y i ≤ s k * y i :=
    mul_le_mul_of_nonneg_right (hmax i) (hp i)
  have hc : ∑ i, s k * y i ≤ s k := by
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right hpos hy.2
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp
    (le_antisymm (Finset.sum_le_sum hle) (hc.trans h))
  have hz (j : I) (hj : j ≠ k) : y j = 0 :=
    (mul_eq_mul_right_iff.mp (heq j (Finset.mem_univ _))).resolve_left (hi.ne hj)
  have hsum : ∑ i, y i = y k := Finset.sum_eq_single_of_mem k (Finset.mem_univ _)
    (fun j _ hj => hz j hj)
  have hone : y k = 1 := by
    have h1 := le_antisymm hc (h.trans (Finset.sum_le_sum hle))
    rw [← Finset.mul_sum, hsum] at h1
    exact (mul_left_cancel₀ hpos'.ne' (h1.trans (mul_one _).symm))
  funext j
  by_cases hj : j = k
  · simp [hj, share, hs, hone]
  simp [share, hs, hj, hz j hj]

omit [Fintype I] [DecidableEq I] in
theorem Law.atomless_score (F : Law 0 1) {w : ℝ → ℝ} (hw : StrictMonoOn w (Icc 0 1))
    (c : ℝ) : ∀ᵐ t ∂F.μ, w t ≠ c := by
  by_cases h : ∃ t ∈ Icc (0 : ℝ) 1, w t = c
  · obtain ⟨t,ht,rfl⟩ := h
    have ha : F.μ ≪ volume := (withDensity_absolutelyContinuous _ _).trans
      Measure.restrict_le_self.absolutelyContinuous
    filter_upwards [F.ae_mem, (volume.ae_ne t).filter_mono ha.ae_le] with u hu hne
    exact fun he => hne (hw.injOn hu ht he)
  exact F.ae_mem.mono fun t ht he => h ⟨t,ht,he⟩

variable (F : I → Law 0 1)

private theorem pair_distinct {w : I → ℝ → ℝ} (hw : ∀ i, Monotone (w i))
    (hs : ∀ i, StrictMonoOn (w i) (Icc 0 1)) (i j : I) (hne : i ≠ j) :
    ∀ᵐ r ∂joint F, w i (r i) ≠ w j (r j) := by
  let S := {r : I → ℝ | w i (r i) = w j (r j)}
  have hm : MeasurableSet S := measurableSet_eq_fun
    ((hw i).measurable.comp (measurable_pi_apply i))
    ((hw j).measurable.comp (measurable_pi_apply j))
  suffices (joint F).real S = 0 from measure_eq_zero_iff_ae_notMem.mp
    ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp this)
  rw [← integral_indicator_one hm, resample F i (g := S.indicator 1) ((integrable_const (1 : ℝ)).indicator hm)]
  apply integral_eq_zero_of_ae
  filter_upwards with t
  apply integral_eq_zero_of_ae
  have ha : ∀ᵐ r ∂joint F, w j (r j) ≠ w i t :=
    (Measure.tendsto_eval_ae_ae (μ := fun k => (F k).μ) (i := j)).eventually
      ((F j).atomless_score (hs j) (w i t))
  filter_upwards [ha] with r hr
  apply indicator_of_notMem
  simpa only [S, mem_ofPred_eq, update_self, update_of_ne (Ne.symm hne)] using (Ne.symm hr)

/-- For finite independent unit-interval bids with densities and strictly increasing virtual values, the scores are almost surely distinct from one another and from zero. -/
theorem scores_distinct (hreg : ∀ i, StrictMonoOn (F i).virtual (Icc 0 1)) :
    ∀ᵐ r ∂joint F, Injective (fun i => (F i).virtual (r i)) ∧ ∀ i, (F i).virtual (r i) ≠ 0 := by
  let w := extend 0 1 (fun i => (F i).virtual)
  have hm (i : I) : Monotone (w i) := extend_monotone zero_le_one i (hreg i).monotoneOn
  have he (i : I) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : w i t = (F i).virtual t :=
    extend_eq _ _ ht
  have hs (i : I) : StrictMonoOn (w i) (Icc 0 1) := by
    intro t ht u hu htu
    rw [he i ht, he i hu]
    exact hreg i ht hu htu
  have ha : ∀ᵐ r ∂joint F, ∀ i j, i ≠ j → w i (r i) ≠ w j (r j) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun h =>
      pair_distinct F hm hs i j h
  have hz : ∀ᵐ r ∂joint F, ∀ i, (F i).virtual (r i) ≠ 0 :=
    ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae (μ := fun j => (F j).μ)
      (i := i)).eventually ((F i).atomless_score (hreg i) 0)
  filter_upwards [ae_box F, ha, hz] with r hr h h0
  refine ⟨fun i j e => ?_, h0⟩
  by_contra hne
  exact h i j hne ((he i (hr i)).trans (e.trans (he j (hr j)).symm))

end
end Vohra.Continuous
