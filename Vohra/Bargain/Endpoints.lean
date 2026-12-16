module

public import Vohra.Bargain.Minimum

@[expose] public section

/-! Page 3. Exact financing boundary and sharp uniform example. -/

namespace Vohra.Bargain
open MeasureTheory Set Vohra.Continuous
noncomputable section

variable {a b c d : ℝ} (B : Law a b) (S : Law c d) {x p z : Rule}

def strictTrade : Rule := fun r => if r.2 < r.1 then 1 else 0

/-- Transferring liability exactly when the farmer's cost is strictly lower
is a measurable efficient rule on every pair of intervals. -/
theorem strict_efficient : Efficient a b c d strictTrade := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    measurable_const measurable_const, ?_, ?_, ?_⟩
  · intro r _
    unfold strictTrade
    split <;> simp
  · exact fun _ _ h => ite_eq_left h
  exact fun _ _ h => ite_eq_right (not_lt.mpr h.le)

/-- For independent private values with densities on compact intervals,
the stated minimum expected deficit is attained by an efficient,
Bayesian truthful, interim-voluntary rule with integrable transfers. -/
theorem sharp :
    IsLeast {y : ℝ | ∃ x p z, Efficient a b c d x ∧ Voluntary B S x p z ∧
        y = deficit B S p z} (minimumDeficit B S) :=
  strict_efficient.least B S

/-- For independent unit-uniform private values and costs, efficient
Bayesian truthful trade with interim participation and integrable transfers
requires at least one sixth in mean subsidy, and this bound is attained. -/
theorem uniform_minimum :
    IsLeast {y : ℝ | ∃ x p z, Efficient 0 1 0 1 x ∧ Voluntary uniform uniform x p z ∧
        y = deficit uniform uniform p z} (1 / 6 : ℝ) := by
  have he := sharp uniform uniform
  rw [minimumDeficit,gap_uniform, max_eq_left (by norm_num : (0:ℝ) - 1 ≤ 0),sub_zero] at he
  exact he

private theorem fixed {q t : ℝ} (hb : t ≤ a * q) (hs : d * q ≤ t) (hn : 0 ≤ q) :
    Voluntary B S (fun _ => q) (fun _ => t) (fun _ => t) := by
  refine ⟨⟨integrable_const _, integrable_const _, fun _ _ => integrable_const _,
      fun _ _ => integrable_const _⟩, ?_, ?_, ?_, ?_⟩
  · simp [IC.HonestOn,buy]
  · simp [IC.HonestOn,sell]
  · intro v hv
    simpa [buy] using hb.trans (mul_le_mul_of_nonneg_right hv.1 hn)
  intro s hs'
  simpa [sell] using (mul_le_mul_of_nonneg_right hs'.2 hn).trans hs

private theorem endpoints_lt {l u : ℝ} (F : Law l u) : l < u := by
  refine F.le.lt_of_ne ?_
  rintro rfl
  have h := F.total
  simp at h

/-- With independent densities on compact intervals whose interiors do
not overlap, a fixed trade decision and a single transfer achieve
efficiency, Bayesian truth, interim participation and balance at every report. -/
theorem disjoint_balanced (h : ¬ max a c < min b d) :
    ∃ x p, Efficient a b c d x ∧ Voluntary B S x p p := by
  have hh : b ≤ c ∨ d ≤ a := by
    by_contra! hcon
    exact h (max_lt (lt_min (endpoints_lt B) hcon.2) (lt_min hcon.1 (endpoints_lt S)))
  rcases hh with hbc|hda
  · refine ⟨fun _ => 0, fun _ => 0, ⟨measurable_const, by simp, ?_, fun _ _ _ => rfl⟩,
      fixed B S (by simp) (by simp) le_rfl⟩
    exact fun _ hr ht => (not_lt.mpr (hr.1.2.trans (hbc.trans hr.2.1)) ht).elim
  refine ⟨fun _ => 1, fun _ => d, ⟨measurable_const, by simp, fun _ _ _ => rfl, ?_⟩,
    fixed B S (by simpa using hda) (by simp) zero_le_one⟩
  exact fun _ hr ht => (not_lt.mpr (hr.2.2.trans (hda.trans hr.1.1)) ht).elim

/-- With independent densities positive almost everywhere on compact
intervals, efficient Bayesian truthful and interim-voluntary trade using
one integrable bilateral transfer exists exactly for disjoint interiors. -/
theorem balanced_iff (hb : B.Positive) (hs : S.Positive) :
    (∃ x p, Efficient a b c d x ∧ Voluntary B S x p p) ↔ ¬ max a c < min b d := by
  refine ⟨?_, disjoint_balanced B S⟩
  rintro ⟨x,p,hx,h⟩ ho
  have he := myerson_satterthwaite B S hb hs ho hx h
  simp [deficit] at he

end
end Vohra.Bargain
