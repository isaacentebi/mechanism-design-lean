module

public import Vohra.ContinuousIron.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Section 6.2.7.  The pointwise minimum and maximum of two scores
preserve their combined loss.  This lets us take the pointwise lower
limit of a sufficiently fast minimizing sequence, even at atoms. -/

namespace Vohra.ContinuousIron
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Fit

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {v x y : ℝ → ℝ} {K : ℝ}

def Box (K : ℝ) (x : ℝ → ℝ) : Prop := Monotone x ∧ ∀ t, x t ∈ Icc 0 K

theorem Box.score (hx : Box K x) : Score x :=
  ⟨hx.1, fun t => (hx.2 t).1, K, fun t => (hx.2 t).2⟩

theorem Box.inf (hx : Box K x) (hy : Box K y) : Box K (x ⊓ y) :=
  ⟨hx.1.inf hy.1, fun t => ⟨le_min (hx.2 t).1 (hy.2 t).1,
    (min_le_left _ _).trans (hx.2 t).2⟩⟩

theorem Box.sup (hx : Box K x) (hy : Box K y) : Box K (x ⊔ y) :=
  ⟨hx.1.sup hy.1, fun t => ⟨(hx.2 t).1.trans (le_max_left _ _),
    max_le (hx.2 t).2 (hy.2 t).2⟩⟩

theorem integrable_loss (hv : Integrable v μ) (hx : Score x) :
    Integrable (fun t => x t ^ 2 - 2 * v t * x t) μ := by
  obtain ⟨C, hC⟩ := hx.bound
  have hm := hx.mono.measurable.aestronglyMeasurable (μ := μ)
  have he : ∀ᵐ t ∂μ, ‖x t‖ ≤ C := Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.nn t)]
    exact hC t
  simp_rw [pow_two]
  exact ((Integrable.of_bound hm C he).mul_bdd hm he).sub ((hv.const_mul 2).mul_bdd hm he)

theorem loss_inf_sup (hv : Integrable v μ) (hx : Box K x) (hy : Box K y) :
    loss μ v (x ⊓ y) + loss μ v (x ⊔ y) = loss μ v x + loss μ v y := by
  unfold loss
  rw [← integral_add (integrable_loss hv (hx.inf hy).score) (integrable_loss hv (hx.sup hy).score),
    ← integral_add (integrable_loss hv hx.score) (integrable_loss hv hy.score)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  rcases le_total (x t) (y t) with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, add_comm]

theorem limit {q : ℕ → ℝ → ℝ} (hq : ∀ n, Box K (q n))
    (h : ∀ t, Tendsto (fun n => q n t) atTop (𝓝 (x t))) : Box K x :=
  ⟨fun s t hst => le_of_tendsto_of_tendsto' (h s) (h t) fun n => (hq n).1 hst,
    fun t => isClosed_Icc.mem_of_tendsto (h t) (Eventually.of_forall fun n => (hq n).2 t)⟩

theorem loss_tendsto (hv : Integrable v μ) {q : ℕ → ℝ → ℝ} (hq : ∀ n, Box K (q n))
    (h : ∀ t, Tendsto (fun n => q n t) atTop (𝓝 (x t))) :
    Tendsto (fun n => loss μ v (q n)) atTop (𝓝 (loss μ v x)) := by
  unfold loss
  apply tendsto_integral_of_dominated_convergence (fun t => K ^ 2 + 2 * |v t| * K)
    (fun n => (integrable_loss hv (hq n).score).aestronglyMeasurable)
    ((integrable_const _).fun_add ((hv.abs.const_mul 2).mul_const K))
  · intro n
    refine Eventually.of_forall fun t => ?_
    obtain ⟨hn, hu⟩ := (hq n).2 t
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_pow, abs_mul, abs_mul, abs_two, abs_of_nonneg hn]
    exact add_le_add (pow_le_pow_left₀ hn hu _) (mul_le_mul_of_nonneg_left hu (by positivity))
  · exact Eventually.of_forall fun t => ((h t).pow 2).sub ((h t).const_mul (2 * v t))

-- Take the minimum of the scores numbered n through n + m.
def block (q : ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | n, 0 => q n
  | n, m + 1 => q n ⊓ block q (n + 1) m

theorem block_le (q : ℕ → ℝ → ℝ) (n m : ℕ) :
    block q n (m + 1) ≤ block q n m := by
  induction m generalizing n with
  | zero => exact inf_le_left
  | succ m ih => exact inf_le_inf_left _ (ih (n + 1))

variable {a : ℝ} {q : ℕ → ℝ → ℝ}

-- The excess loss of a minimum is at most the sum of the two excess losses.
theorem block_bound (hv : Integrable v μ) (ha : ∀ z, Score z → a ≤ loss μ v z)
    (hq : ∀ n, Box K (q n) ∧ loss μ v (q n) ≤ a + (1/2)^n) (n m : ℕ) :
    Box K (block q n m) ∧ loss μ v (block q n m) ≤ a + 2 * (1/2)^n := by
  induction m generalizing n with
  | zero =>
    rw [block]
    refine ⟨(hq n).1, (hq n).2.trans ?_⟩
    linarith [show 0 ≤ (1/2 : ℝ)^n by positivity]
  | succ m ih =>
    rw [block]
    obtain ⟨hx, hx'⟩ := hq n
    obtain ⟨hy, hy'⟩ := ih (n + 1)
    rw [pow_succ] at hy'
    exact ⟨hx.inf hy, by linarith only [hx', hy', loss_inf_sup hv hx hy, ha _ (hx.sup hy).score]⟩

theorem attains (hv : Integrable v μ) (ha : ∀ z, Score z → a ≤ loss μ v z)
    (h : ∀ n : ℕ, ∃ x, Box K x ∧ loss μ v x ≤ a + (1/2)^n) :
    ∃ w, Projection μ v w := by
  choose q hq using h
  have hb := block_bound hv ha hq
  -- As the block grows, its minimum cannot rise and the loss bound stays fixed.
  let tail (n : ℕ) (t : ℝ) := ⨅ m, block q n m t
  have ht (n t) : Tendsto (fun m => block q n m t) atTop (𝓝 (tail n t)) := by
    refine tendsto_atTop_ciInf (antitone_nat_of_succ_le fun m => block_le q n m t) ?_
    exact ⟨0, forall_mem_range.mpr fun m => ((hb n m).1.2 t).1⟩
  have hbox (n) := limit (fun m => (hb n m).1) (ht n)
  have hcost (n) : loss μ v (tail n) ≤ a + 2 * (1/2)^n :=
    le_of_tendsto' (loss_tendsto hv (fun m => (hb n m).1) (ht n)) fun m => (hb n m).2
  -- The tail infima are nondecreasing and their loss bounds tend to the infimum.
  let w (t : ℝ) := ⨆ n, tail n t
  have hw (t) : Tendsto (fun n => tail n t) atTop (𝓝 (w t)) := by
    refine tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => ?_)
      ⟨K, forall_mem_range.mpr fun n => ((hbox n).2 t).2⟩
    exact le_of_tendsto_of_tendsto' ((ht n t).comp (tendsto_add_atTop_nat 1)) (ht (n + 1) t)
      fun m => min_le_right _ _
  have herr : Tendsto (fun n : ℕ => a + 2 * (1/2)^n) atTop (𝓝 a) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    simpa using (hp.const_mul 2).const_add a
  have hw' := le_of_tendsto_of_tendsto' (loss_tendsto hv hbox hw) herr hcost
  exact ⟨w, (limit hbox hw).score, fun z hz => hw'.trans (ha z hz)⟩

end Fit

open Fit

/-- For any probability law on the real line and integrable virtual value v bounded above almost everywhere, some bounded nonnegative nondecreasing score w minimizes the expectation of w² − 2vw among all such scores. -/
public theorem exists_projection (μ : Measure ℝ) [IsProbabilityMeasure μ] {v : ℝ → ℝ}
    (hv : Integrable v μ) (B : ℝ) (hb : ∀ᵐ t ∂μ, v t ≤ B) :
    ∃ w, Projection μ v w := by
  let K := max B 0
  have hK : 0 ≤ K := le_max_right _ _
  have hu : ∀ᵐ t ∂μ, v t ≤ K := hb.mono fun _ ht => ht.trans (le_max_left _ _)
  let S := {r : ℝ | ∃ z, Score z ∧ loss μ v z = r}
  have hne : S.Nonempty :=
    ⟨_, fun _ => 0, ⟨monotone_const, fun _ => le_rfl, 0, fun _ => le_rfl⟩, rfl⟩
  have hlo : BddBelow S := by
    refine ⟨∫ _ : ℝ, -(K ^ 2) ∂μ, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine integral_mono_ae (integrable_const _) (integrable_loss hv hz) ?_
    filter_upwards [hu] with t ht
    nlinarith only [sq_nonneg (z t - K), mul_nonneg (sub_nonneg.mpr ht) (hz.nn t)]
  have ha (z) (hz : Score z) : sInf S ≤ loss μ v z := csInf_le hlo ⟨z, hz, rfl⟩
  refine attains (K := K) hv ha fun n => ?_
  obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right (sInf S) (by positivity : 0 < (1/2 : ℝ)^n))
  have hx : Box K (fun t => min (z t) K) :=
    ⟨hz.mono.min monotone_const, fun t => ⟨le_min (hz.nn t) hK, min_le_right _ _⟩⟩
  refine ⟨_, hx, le_trans ?_ h.le⟩
  refine integral_mono_ae (integrable_loss hv hx.score) (integrable_loss hv hz) ?_
  filter_upwards [hu] with t ht
  rcases le_total (z t) K with he | he
  · rw [min_eq_left he]
  · rw [min_eq_right he]
    nlinarith only [sq_nonneg (z t - K), mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr he)]

end
end Vohra.ContinuousIron
