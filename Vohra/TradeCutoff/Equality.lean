module

public import Vohra.TradeCutoff.Limit

@[expose] public section

/-! Equality cases. A uniform pair hits any fixed gain threshold with
probability zero. Away from that event the maximizing decision is unique. -/

namespace Vohra.Bargain.UnitMarket
open MeasureTheory Set
noncomputable section

variable {x p z : Rule} {k : ℝ}

/-- For independent value v and cost s uniform on [0,1] and any real k, if each trade earns
v − s − k, any measurable trade lottery earning as much on average as trading exactly when
v − s ≥ k agrees with that rule almost surely. -/
theorem unique_support (hx : Feasible 0 1 0 1 x)
    (he : surplus U U x - k * (∫ r, x r ∂joint) =
      surplus U U (cutoff k) - k * (∫ r, cutoff k r ∂joint)) :
    x =ᵐ[joint] cutoff k := by
  have : NullSingletonClass U.μ := by
    unfold Vohra.Continuous.Law.μ
    infer_instance
  have hn : ∀ᵐ r ∂joint, r.2 ≠ r.1 - k := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun measurable_snd (measurable_fst.sub measurable_const)).compl).2
    exact Filter.Eventually.of_forall fun v => U.μ.ae_ne (v-k)
  rw [← adjusted_mean k hx, ← adjusted_mean k (feasible k)] at he
  have ha := (integral_eq_iff_of_ae_le (adjusted_integrable k hx)
    (adjusted_integrable k (feasible k)) (adjusted_best k hx)).mp he
  filter_upwards [hn,ha] with r hr h
  exact mul_left_cancel₀ (show r.1-r.2-k ≠ 0 from fun e => hr (by linarith)) h

/-- Under independent unit-uniform private costs and values, with
quasilinear payoffs, Bayesian truth, interim participation and integrable
transfers, attaining a cutoff's mean gain within its minimum mean deficit
forces the same trade almost surely for any cutoff in [0,½). -/
theorem frontier_unique (hk0 : 0 ≤ k) (hk : k < 1 / 2)
    (hx : Feasible 0 1 0 1 x) (h : Voluntary U U x p z) (hf : deficit U U p z ≤ needed k)
    (hw : surplus U U x = surplus U U (cutoff k)) :
    x =ᵐ[joint] cutoff k := by
  apply unique_support hx
  refine le_antisymm (supporting_bound k hx) ?_
  rw [hw]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (mass_limit hk0 hk hx h hf) hk0) _

/-- Under independent unit-uniform private costs and values, all
Bayesian truthful interim-voluntary trade lotteries with integrable
transfers have mean broker revenue at most 1/24, and equality forces
trade exactly on gains of at least one half almost surely. -/
theorem broker_bound (hx : Feasible 0 1 0 1 x) (h : Voluntary U U x p z) :
    -deficit U U p z ≤ 1 / 24 ∧
      (-deficit U U p z = 1 / 24 → x =ᵐ[joint] cutoff (1 / 2)) := by
  have ht : (1:ℝ)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hb := supporting_bound (1/2) hx
  have hc := cash_bound hx h
  rw [cutoff_surplus ht, cutoff_area ht] at hb
  constructor
  · linarith
  intro he
  apply unique_support hx
  rw [cutoff_surplus ht, cutoff_area ht]
  linarith

end
end Vohra.Bargain.UnitMarket
