module

public import Vohra.TradeCutoff.Balanced
public import Vohra.TradeThreshold.All

@[expose] public section

/-! A continuous illustration of Chapters 1 and 6.
The constraint is an upper bound on the intermediary's expected deficit. -/

namespace Vohra.Bargain.UnitMarket
open MeasureTheory Set
noncomputable section

def Within (b : ℝ) (x : Rule) :=
  Feasible 0 1 0 1 x ∧ ∃ p z, Voluntary U U x p z ∧ deficit U U p z ≤ b

/-- With independent unit-uniform private costs and values, risk-neutral
quasilinear payoffs, Bayesian truth, interim participation and integrable
transfers, the highest mean broker revenue from any measurable trade
lottery is 1/24, attained at a minimum gain of one half. -/
theorem broker_optimal :
    IsGreatest {w : ℝ | ∃ x p z, Feasible 0 1 0 1 x ∧ Voluntary U U x p z ∧
        w = -deficit U U p z} (1 / 24) ∧
    -deficit U U (thresholdCharge (1/2)) (thresholdReceipt (1/2)) = 1 / 24 := by
  have ht : (1:ℝ)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have he : -deficit U U (thresholdCharge (1/2)) (thresholdReceipt (1/2)) = 1 / 24 := by
    rw [threshold_deficit ht]
    norm_num
  refine ⟨⟨⟨_,_,_,feasible _,threshold_voluntary ht.1,he.symm⟩, ?_⟩,he⟩
  rintro _ ⟨_,_,_,hx,h,rfl⟩
  exact (broker_bound hx h).1

private theorem anti : StrictAntiOn needed (Icc (0:ℝ) (1/2)) := by
  have h (x : ℝ) : needed x = (3*(1/2-x)^2 + 4*(1/2-x)^3 - 1/4) / 6 := by
    unfold needed
    ring
  intro x hx y hy hlt
  rw [h,h]
  have hn := sub_nonneg.mpr hy.2
  gcongr

/-- The expected deficits of the threshold prices fall strictly from
1/6 to −1/24 as the gain cutoff increases from zero to one half, so
every intermediate financing target selects exactly one such cutoff. -/
theorem cutoff_exists {b : ℝ} (hb : b ∈ Icc (-(1:ℝ)/24) (1/6)) :
    ∃! k : ℝ, k ∈ Icc (0:ℝ) (1/2) ∧ needed k = b := by
  have hc : Continuous needed := by unfold needed; fun_prop
  have ht : b ∈ Icc (needed (1/2)) (needed 0) := by norm_num [needed] at hb ⊢; exact hb
  obtain ⟨k,hk,hb'⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/2)
    hc.continuousOn ht
  exact ⟨k,⟨hk,hb'⟩,fun _ h => anti.injOn h.1 hk (h.2.trans hb'.symm)⟩

/-- With independent unit-uniform private values, quasilinear payoffs,
Bayesian truth, interim participation and integrable transfers, the cutoff
rule maximizes expected gain at its financing limit, and no other measurable
lottery differs on a set of positive probability while attaining that gain. -/
theorem optimum {k : ℝ} (hk : k ∈ Icc (0:ℝ) (1/2)) :
    Within (needed k) (cutoff k) ∧
    ∀ x, Within (needed k) x → (surplus U U (cutoff k) ≤ surplus U U x ↔ x =ᵐ[joint] cutoff k) := by
  have ht : k ∈ Icc (0:ℝ) 1 := ⟨hk.1, hk.2.trans (by norm_num)⟩
  obtain ⟨p,z,h,he⟩ := threshold ht
  refine ⟨⟨feasible _,_,_,h,he.le⟩, ?_⟩
  rintro x ⟨hx,p',z',hx',hb⟩
  constructor
  · intro hw
    rcases hk.2.eq_or_lt with hhalf|hlt
    · subst k
      norm_num [needed] at hb
      exact (broker_bound hx hx').2 (by linarith only [hb,(broker_bound hx hx').1])
    exact frontier_unique hk.1 hlt hx hx' hb (le_antisymm (frontier hk.1 hlt hx hx' hb) hw)
  intro ha
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ha] with r hr
  rw [hr]

end
end Vohra.Bargain.UnitMarket
