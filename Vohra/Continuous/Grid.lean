module

public import Vohra.Continuous.Auction
public import Vohra.Optimal.Myerson
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! Section 6.2.7, p. 134.  Use n + 1 equal cells on the unit interval,
including zero in the first cell and one in the last.  The finite model
uses the right endpoints and the exact probabilities of these cells. -/

namespace Vohra.Continuous.Grid
open MeasureTheory Set Function Filter
open Vohra.Optimal (Rule)
open scoped Topology
noncomputable section

variable {I : Type} {n : ℕ}

def mesh (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

def low (k : Fin (n + 1)) : ℝ := (k.val : ℝ) / (n + 1 : ℝ)

def high (k : Fin (n + 1)) : ℝ := low k + mesh n

def index (n : ℕ) (t : ℝ) : Fin (n + 1) :=
  ⟨min ⌊t * (n + 1 : ℝ)⌋₊ n, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_tendsto : Tendsto mesh atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem high_eq (k : Fin (n + 1)) : high k = (k.val + 1 : ℝ) / (n + 1 : ℝ) := by
  rw [high, low, mesh, add_div]

theorem low_nonneg (k : Fin (n + 1)) : 0 ≤ low k := by unfold low; positivity

theorem low_lt (k : Fin (n + 1)) : low k < high k := lt_add_of_pos_right _ (mesh_pos n)

theorem high_le (k : Fin (n + 1)) : high k ≤ 1 := by
  rw [high_eq, div_le_one (by positivity)]
  exact_mod_cast k.isLt

theorem gap {k j : Fin (n + 1)} (hj : k < j) : high k ≤ low j := by
  rw [high_eq, low]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show k.val + 1 ≤ j.val from hj)

theorem low_strict (n : ℕ) : StrictMono (@low n) :=
  fun k _ h => (low_lt k).trans_le (gap h)

theorem high_strict (n : ℕ) : StrictMono (@high n) :=
  fun _ _ h => add_lt_add_left (low_strict n h) _

theorem index_mono (n : ℕ) : Monotone (index n) := by
  intro t u htu
  exact Fin.le_def.mpr (min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_right htu
    (by positivity : 0 ≤ (n + 1 : ℝ)))) le_rfl)

theorem contains (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t ∈ Icc (low (index n t)) (high (index n t)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [mem_Icc, low, high_eq, div_le_iff₀ hn, le_div_iff₀ hn]
  constructor
  · exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg ht.1 hn.le))
  simp only [index, Nat.cast_min, ← min_add_add_right]
  exact le_min (Nat.lt_floor_add_one _).le (mul_le_of_le_one_left hn.le ht.2)

theorem cell_open (k : Fin (n + 1)) :
    Ioo (low k) (high k) ⊆ {t | index n t = k} := by
  intro t ht
  have h := contains n (show t ∈ Icc (0 : ℝ) 1 from
    ⟨(low_nonneg k).trans ht.1.le, ht.2.le.trans (high_le k)⟩)
  rcases lt_trichotomy (index n t) k with hlt | he | hgt
  · exact (ht.1.not_ge (h.2.trans (gap hlt))).elim
  · exact he
  exact (ht.2.not_ge ((gap hgt).trans h.1)).elim

theorem measurable_cell (k : Fin (n + 1)) : MeasurableSet {t | index n t = k} := by
  have hm : Monotone (fun t => (index n t).val) := fun _ _ h => index_mono n h
  simp only [← Fin.val_inj]
  exact measurableSet_eq_fun hm.measurable measurable_const

/-- If the unit-interval density is positive almost everywhere then every cell in each equal grid has strictly positive probability. -/
theorem mass_pos (F : Law 0 1) (hf : F.Positive) (k : Fin (n + 1)) :
    0 < F.μ.real {t | index n t = k} := by
  have ha : volume.restrict (Ioc (0 : ℝ) 1) ≪ F.μ := by
    refine withDensity_absolutelyContinuous'
      F.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hf] with t ht ht'
    exact (ENNReal.ofReal_pos.mpr (ht (Ioc_subset_Icc_self ht'))).ne'
  apply lt_of_le_of_ne measureReal_nonneg
  intro h
  have hzero := ha ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h.symm)
  have he := measure_mono_null (cell_open k) hzero
  have sub : Ioo (low k) (high k) ⊆ Ioc (0 : ℝ) 1 := fun _ ht =>
    ⟨(low_nonneg k).trans_lt ht.1, ht.2.le.trans (high_le k)⟩
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr sub, Real.volume_Ioo] at he
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (low_lt k))).ne' he

private theorem finite_integral {X T : Type} [MeasurableSpace X] [Fintype T]
    (μ : Measure X) [IsFiniteMeasure μ] (c : X → T)
    (hc : ∀ i, MeasurableSet {r | c r = i}) (g : T → ℝ) :
    (∫ r, g (c r) ∂μ) = ∑ i, μ.real {r | c r = i} * g i := by
  classical
  have he (r : X) : g (c r) = ∑ i, {s | c s = i}.indicator (fun _ => g i) r := by
    simp [indicator_apply]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator (hc i))]
  exact Finset.sum_congr rfl fun i _ => integral_indicator_const (g i) (hc i)

def prior (F : I → Law 0 1) (hf : ∀ i, (F i).Positive) (n : ℕ) :
    Optimal.Prior I (Fin (n + 1)) where
  mass := fun i k => (F i).μ.real {t | index n t = k}
  pos := fun i k => mass_pos _ (hf i) k
  total := fun i => by
    simpa using (finite_integral (F i).μ (index n) measurable_cell (fun _ => 1)).symm

def lift (x : Rule I (Fin (n + 1))) : Rule I ℝ := fun r => x (index n ∘ r)

variable [Fintype I]

omit [Fintype I] in
private theorem profile_cell (z : I → Fin (n + 1)) :
    {r : I → ℝ | index n ∘ r = z} = univ.pi (fun i => {t | index n t = z i}) := by
  ext r
  simp only [mem_ofPred_eq, mem_univ_pi, funext_iff, comp_apply]

theorem lift_measurable (x : Rule I (Fin (n + 1))) (i : I) :
    Measurable fun r => lift x r i := by
  classical
  have he (r : I → ℝ) : lift x r i = ∑ z : I → Fin (n + 1),
      {s | index n ∘ s = z}.indicator (fun _ => x z i) r := by
    simp [indicator_apply, lift]
  simp_rw [he]
  apply Finset.measurable_fun_sum
  intro z _
  rw [profile_cell]
  exact measurable_const.indicator (.univ_pi fun _ => measurable_cell _)

theorem lift_feasible {x : Rule I (Fin (n + 1))} (hx : Optimal.Feasible x) :
    Feasible 0 1 (lift x) :=
  ⟨lift_measurable x, fun r _ => ⟨hx.1 (index n ∘ r), hx.2 (index n ∘ r)⟩⟩

/-- For independent unit-interval bids with densities positive almost everywhere, the expected sum of any charges depending only on the grid cells equals their finite-auction expectation with the exact cell probabilities. -/
theorem lift_expected [DecidableEq I] (F : I → Law 0 1) (hf : ∀ i, (F i).Positive)
    (p : Rule I (Fin (n + 1))) :
    expected F (lift p) = (prior F hf n).expected p := by
  have hm (z : I → Fin (n + 1)) : MeasurableSet {r : I → ℝ | index n ∘ r = z} := by
    rw [profile_cell]
    exact .univ_pi fun _ => measurable_cell _
  refine (finite_integral (joint F) (fun r => index n ∘ r) hm (fun z => ∑ i, p z i)).trans ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [profile_cell, measureReal_def, joint, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

end
end Vohra.Continuous.Grid
