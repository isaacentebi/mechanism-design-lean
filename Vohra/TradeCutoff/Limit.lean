module

public import Vohra.TradeCutoff.Bounds

@[expose] public section

/-! Pages 3 and 140–141. The upper bounds apply even to schemes with
subsidies at individual profiles, asymmetric transfers and lotteries. -/

namespace Vohra.Bargain.UnitMarket
open MeasureTheory Set
noncomputable section

variable {x p z : Rule} {k : ℝ}

/-- The minimum mean deficit of the cutoff allocation, with a negative
value denoting money retained by the broker. -/
def needed (k : ℝ) : ℝ := (1-k)^2 * (1-4*k)/6

/-- For independent buyer value and seller cost uniform on [0,1] and k in [0,1], the
probability of trade minus twice expected surplus equals (1 − k)²(1 − 4k)/6 when trade
occurs exactly if value minus cost is at least k. -/
theorem needed_eq (hk : k ∈ Icc (0:ℝ) 1) :
    needed k = (∫ r, cutoff k r ∂joint) - 2 * surplus U U (cutoff k) := by
  rw [needed,cutoff_area hk,cutoff_surplus hk]
  ring

/-- With independent unit-uniform private costs and values, every
Bayesian truthful, interim-voluntary measurable lottery with integrable
transfers and mean deficit at most the cutoff's minimum has no greater
expected gain when the cutoff is nonnegative and below one half. -/
theorem frontier (hk0 : 0 ≤ k) (hk : k < 1 / 2)
    (hx : Feasible 0 1 0 1 x) (h : Voluntary U U x p z) (hf : deficit U U p z ≤ needed k) :
    surplus U U x ≤ surplus U U (cutoff k) := by
  rw [needed_eq ⟨hk0,by linarith⟩] at hf
  have hc := (cash_bound hx h).trans (add_le_add_right hf _)
  have he := mul_le_mul_of_nonneg_left hc hk0
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1 - 2*k by linarith)
  linarith only [he,supporting_bound k hx]

/-- At the same mean financing limit and a cutoff in [0,½), no
Bayesian truthful interim-voluntary lottery with integrable transfers
for independent unit-uniform types has a higher probability of trade. -/
theorem mass_limit (hk0 : 0 ≤ k) (hk : k < 1 / 2)
    (hx : Feasible 0 1 0 1 x) (h : Voluntary U U x p z) (hf : deficit U U p z ≤ needed k) :
    (∫ r, x r ∂joint) ≤ ∫ r, cutoff k r ∂joint := by
  have hw := frontier hk0 hk hx h hf
  rw [needed_eq ⟨hk0,by linarith⟩] at hf
  linarith only [cash_bound hx h, hw, hf]

/-- For independent buyer value and seller cost uniform on [0,1], every measurable trade
lottery misses a strictly profitable trade with probability at least one half minus the
overall probability of trade. -/
theorem miss_lower (hx : Feasible 0 1 0 1 x) :
    (1:ℝ) / 2 - (∫ r, x r ∂joint) ≤ ∫ r, miss x r ∂joint := by
  have ht : Feasible 0 1 0 1 strictTrade := strict_efficient.feasible
  rw [← strict_area, ← integral_sub (ht.means U U).left (hx.means U U).left]
  apply integral_mono_ae ((ht.means U U).left.sub (hx.means U U).left)
    (hx.miss.means U U).left
  filter_upwards [ae_box U U] with r hr
  change strictTrade r - x r ≤ miss x r
  unfold strictTrade miss
  split
  · exact le_rfl
  simpa using (hx.prob r hr).1

/-- For independent buyer value and seller cost uniform on [0,1] and 0 < k ≤ 1, trading
exactly when value minus cost is at least k misses a strictly profitable trade with
probability 1/2 − (1 − k)²/2. -/
theorem cutoff_miss (hk0 : 0 < k) (hk : k ≤ 1) :
    (∫ r, miss (cutoff k) r ∂joint) = (1:ℝ)/2 - (1-k)^2/2 := by
  have he : miss (cutoff k) = fun r => strictTrade r - cutoff k r := by
    funext r
    by_cases h : r.2 < r.1
    · simp [miss,strictTrade,h]
    have hn : ¬ r.2 + k ≤ r.1 := by linarith
    simp [miss,strictTrade,h,cutoff,hn]
  rw [he,integral_sub (strict_efficient.feasible.means U U).left
    ((feasible k).means U U).left, strict_area, cutoff_area ⟨hk0.le,hk⟩]

/-- Under independent unit-uniform private values, a measurable
Bayesian truthful interim-voluntary trade lottery with integrable
transfers and no mean subsidy misses a strict gain on at least 7/32
of all draws and generates at most 9/64 of expected real gain. -/
theorem balanced_bounds (hx : Feasible 0 1 0 1 x) (h : Voluntary U U x p z)
    (hf : deficit U U p z ≤ 0) :
    7 / 32 ≤ (∫ r, miss x r ∂joint) ∧ surplus U U x ≤ 9 / 64 := by
  have hq : (1:ℝ)/4 ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hs : deficit U U p z ≤ needed (1/4) := by norm_num [needed]; exact hf
  have hw := frontier hq.1 (by norm_num) hx h hs
  have hm := mass_limit hq.1 (by norm_num) hx h hs
  rw [cutoff_surplus hq] at hw
  rw [cutoff_area hq] at hm
  constructor
  · linarith only [miss_lower hx,hm]
  linarith only [hw]

end
end Vohra.Bargain.UnitMarket
