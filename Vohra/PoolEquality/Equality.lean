module

public import Vohra.ContinuousIron.Basic

@[expose] public section

/-! Section 6.2.7.  Passing from score cutoffs to pooled allocations. -/

namespace Vohra.ContinuousIron
open MeasureTheory Set Filter Function

variable {μ : Measure ℝ}

namespace Equality

variable {v w : ℝ → ℝ}

/-- For bounded nonnegative nondecreasing scores and allocations that respect ties and
give nothing at zero scores, an integrable difference with zero integral above each
nonnegative score cutoff also has zero integral above each nonnegative allocation cutoff. -/
theorem tails (ha : Above μ v w) (hi : Integrable (fun t => v t - w t) μ)
    (hw : Score w) {q : ℝ → ℝ} (hq : Score q) (tie : Pooled w q) (c : ℝ) (hc : 0 ≤ c) :
    (∫ t in {t | c < q t}, (v t - w t) ∂μ) = 0 := by
  -- Intersect all strict score tails containing the desired allocation tail.
  let C := {x : ℝ | 0 ≤ x ∧ ∀ t, c < q t → x < w t}
  have hz : (0 : ℝ) ∈ C := by
    refine ⟨le_rfl, fun t ht => (hw.nn t).lt_of_ne ?_⟩
    exact fun h => (hc.trans_lt ht).ne' (tie.2 t h.symm)
  have : Nonempty C := ⟨⟨0, hz⟩⟩
  have : OrdConnected C :=
    ⟨fun _ hx _ hy _ hu => ⟨hx.1.trans hu.1, fun t ht => hu.2.trans_lt (hy.2 t ht)⟩⟩
  let S : C → Set ℝ := fun x => {t | x.1 < w t}
  have he : {t | c < q t} = ⋂ x, S x := by
    ext t
    rw [mem_iInter, mem_ofPred_eq]
    refine ⟨fun ht x => x.2.2 t ht, fun ht => ?_⟩
    by_contra! h
    -- A report outside the allocation tail is excluded by its own score cutoff.
    have hmem : w t ∈ C := by
      refine ⟨hw.nn t, fun u hu => ?_⟩
      have htu := h.trans_lt hu
      exact (hw.mono (hq.mono.reflect_lt htu).le).lt_of_ne fun e => htu.ne (tie.1 t u e)
    exact lt_irrefl (w t) (ht ⟨w t, hmem⟩)
  rw [he]
  have hlim := tendsto_setIntegral_of_antitone (s := S)
    (fun _ => measurableSet_lt measurable_const hw.mono.measurable)
    (fun x y h _ ht => lt_of_le_of_lt (show x.1 ≤ y.1 from h) ht) ⟨⟨0, hz⟩, hi.integrableOn⟩
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun x => (ha x.1 x.2.1).symm)

/-- For a countable sum of finite measures, an integrable function with zero integral
above each nonnegative cutoff of a bounded nonnegative nondecreasing weight has
zero integral against that weight. -/
theorem integral_mul_eq_zero [SFinite μ] {f q : ℝ → ℝ} (hf : Integrable f μ) (hq : Score q)
    (h : ∀ c : ℝ, 0 ≤ c → (∫ t in {t | c < q t}, f t ∂μ) = 0) :
    (∫ t, f t * q t ∂μ) = 0 := by
  obtain ⟨K, hK⟩ := hq.bound
  let F (t c : ℝ) := (Iio (q t)).indicator (fun _ => f t) c
  have hint : Integrable (uncurry F) (μ.prod (volume.restrict (Ioo 0 K))) := by
    have hm : MeasurableSet {z : ℝ × ℝ | z.2 < q z.1} :=
      measurableSet_lt measurable_snd (hq.mono.measurable.comp measurable_fst)
    exact (hf.comp_fst (volume.restrict (Ioo 0 K))).indicator hm
  have he (t : ℝ) : (∫ c in Ioo 0 K, F t c) = f t * q t := by
    dsimp only [F]
    rw [setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, min_eq_right (hK t),
      setIntegral_const, Real.volume_real_Ioo_of_le (hq.nn t), sub_zero, smul_eq_mul, mul_comm]
  simp_rw [← he]
  rw [integral_integral_swap hint]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro c hc
  change (∫ t, {t | c < q t}.indicator f t ∂μ) = 0
  rw [integral_indicator (measurableSet_lt measurable_const hq.mono.measurable)]
  exact h c hc.1.le

end Equality

variable [IsProbabilityMeasure μ] {v w : ℝ → ℝ}

/-- Under any probability law on real types, if for every nonnegative cutoff an integrable raw
value and a bounded nonnegative nondecreasing score have equal integrals over types scoring
strictly above it, they give equal expected surplus for every bounded nonnegative nondecreasing
allocation that treats equal scores alike and gives nothing at zero scores. -/
theorem Above.pools (ha : Above μ v w) (hv : Integrable v μ) (hw : Score w)
    (q : ℝ → ℝ) (hq : Score q) (tie : Pooled w q) : residual μ v w q = 0 := by
  have hi : Integrable w μ := by
    obtain ⟨K, hK⟩ := hw.bound
    apply Integrable.of_bound hw.mono.measurable.aestronglyMeasurable K
    filter_upwards with t
    simpa [Real.norm_eq_abs, abs_of_nonneg (hw.nn t)] using hK t
  have hd : Integrable (fun t => v t - w t) μ := hv.sub hi
  exact Equality.integral_mul_eq_zero hd hq (Equality.tails ha hd hw hq tie)

end Vohra.ContinuousIron
