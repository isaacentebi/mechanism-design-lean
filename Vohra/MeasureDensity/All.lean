module

public import Vohra.MeasureFlow.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section

/-! Section 6.2.7, p. 134. Recover a feasible lottery from the shares
assigned to measurable events in the profile space. -/

namespace Vohra.MeasureFlow.Division
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}

private theorem share_le {y : I → Set Ω → ℝ} (h : Division μ y) (i : I)
    (B : Set Ω) (hB : MeasurableSet B) :
    ENNReal.ofReal (y i B) ≤ μ B := by
  have hi : y i B ≤ μ.real B :=
    (Finset.single_le_sum (fun j _ => h.nn j B hB) (Finset.mem_univ i)).trans (h.cap B hB)
  exact (ENNReal.ofReal_le_ofReal hi).trans ENNReal.ofReal_toReal_le

variable [IsProbabilityMeasure μ] {y : I → Set Ω → ℝ}

private theorem share_iUnion (h : Division μ y) (i : I) {f : ℕ → Set Ω}
    (hf : ∀ k, MeasurableSet (f k)) (hd : Pairwise fun j k => Disjoint (f j) (f k)) :
    ENNReal.ofReal (y i (⋃ k, f k)) = ∑' k, ENNReal.ofReal (y i (f k)) := by
  let tail (n : ℕ) := ⋃ k ∈ Ici n, f k
  have hm (n : ℕ) : MeasurableSet (tail n) :=
    MeasurableSet.biUnion (to_countable _) fun k _ => hf k
  have hzero : Tendsto (fun n => ENNReal.ofReal (y i (tail n))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint (μ := μ)
        (fun k => (hf k).nullMeasurableSet) hd)
      (fun _ => bot_le) (fun n => h.share_le i _ (hm n))
  -- The first n receipts and the uncounted tail exactly partition the full receipt.
  have split (n : ℕ) : (∑ k ∈ Finset.range n, ENNReal.ofReal (y i (f k))) +
      ENNReal.ofReal (y i (tail n)) = ENNReal.ofReal (y i (⋃ k, f k)) := by
    induction n with
    | zero => simp [tail]
    | succ n ih =>
      have step : tail n = f n ∪ tail (n + 1) := by
        have e : Ici n = insert n (Ici (n + 1)) := by
          ext k
          simp only [mem_Ici, mem_insert_iff]
          omega
        unfold tail
        rw [e, biUnion_insert]
      have disj : Disjoint (f n) (tail (n + 1)) :=
        disjoint_iUnion_right.mpr fun k => disjoint_iUnion_right.mpr fun hk =>
          hd (Nat.ne_of_lt hk)
      rw [Finset.sum_range_succ, add_assoc,
        ← ENNReal.ofReal_add (h.nn i _ (hf n)) (h.nn i _ (hm (n + 1))),
        ← h.add i _ _ (hf n) (hm (n + 1)) disj, ← step, ih]
  have lim := (ENNReal.tendsto_nat_tsum (fun k => ENNReal.ofReal (y i (f k)))).add hzero
  rw [add_zero] at lim
  exact tendsto_nhds_unique tendsto_const_nhds (lim.congr split)

private theorem component (h : Division μ y) (i : I) :
    ∃ g : Ω → ℝ, Measurable g ∧ (∀ ω, 0 ≤ g ω) ∧ Integrable g μ ∧
      ∀ B, MeasurableSet B → (∫ ω in B, g ω ∂μ) = y i B := by
  have empty : y i ∅ = 0 := by
    simpa using h.add i ∅ ∅ .empty .empty (by simp)
  let ν := Measure.ofMeasurable (fun B _ => ENNReal.ofReal (y i B))
    (by simp [empty]) (fun ⦃_⦄ hf hd => h.share_iUnion i hf hd)
  have eval (B : Set Ω) (hB : MeasurableSet B) : ν B = ENNReal.ofReal (y i B) :=
    Measure.ofMeasurable_apply B hB
  have hle : ν ≤ μ := Measure.le_iff.mpr fun B hB => (eval B hB).le.trans (h.share_le i B hB)
  let : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hle
  refine ⟨fun ω => (ν.rnDeriv μ ω).toReal, (ν.measurable_rnDeriv μ).ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · exact integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top ν univ))
  · intro B hB
    rw [Measure.setIntegral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le hle),
      measureReal_def, eval B hB, ENNReal.toReal_ofReal (h.nn i B hB)]

/-- On any probability space, nonnegative finitely additive shares for finitely many bidders
whose sum on each measurable event is at most its probability are realized on every such
event by a measurable lottery that awards at most one object at every profile. -/
theorem density (h : Division μ y) :
    ∃ x, Lottery x ∧ ∀ i B, MeasurableSet B → trace μ x i B = y i B := by
  choose g gm gn gi ge using h.component
  let S := {ω | ∑ i, g i ω ≤ 1}
  have hm : MeasurableSet S :=
    measurableSet_le (Finset.measurable_sum _ fun i _ => gm i) measurable_const
  have hs : ∀ᵐ ω ∂μ, ω ∈ S := by
    refine ae_le_of_forall_setIntegral_le (integrable_finsetSum _ fun i _ => gi i)
      (integrable_const (1 : ℝ)) fun B hB _ => ?_
    rw [integral_finsetSum _ (fun i _ => (gi i).integrableOn)]
    simpa only [fun i => ge i B hB, setIntegral_const, smul_eq_mul, mul_one] using h.cap B hB
  -- Withhold the object on the common null set where the sum would exceed one.
  refine ⟨fun ω i => S.indicator (g i) ω,
    ⟨fun i => (gm i).indicator hm, fun ω i => indicator_nonneg (fun a _ => gn i a) ω, ?_⟩, ?_⟩
  · intro ω
    by_cases hω : ω ∈ S
    · simpa only [indicator_of_mem hω] using (show ∑ i, g i ω ≤ 1 from hω)
    · simp [indicator_of_notMem hω]
  · intro i B hB
    refine (integral_congr_ae (ae_restrict_of_ae ?_)).trans (ge i B hB)
    filter_upwards [hs] with ω hω using indicator_of_mem hω _

end Vohra.MeasureFlow.Division
