module

public import Vohra.IC.Connected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Field

@[expose] public section

/-! Section 4.3.1. Hold all other reports fixed. A retailer values an assigned
quantity at minus the unmet part of its demand. A negative charge is a refund. -/

namespace Vohra.IC.Rationing
open Set Topology Filter
noncomputable section

abbrev D := ↥(Set.Ioc (0 : ℝ) 1)

def value (t : D) (q : ℝ) := min 0 (q - t.val)

variable {g : D → ℝ} {p q : D → ℝ}

theorem continuous_price (hg : Continuous g) (hp : Honest (table value g) p) : Continuous p := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let lo (s : D) := value t (g s) - value t (g t) + p t
  let hi (s : D) := value s (g s) - value s (g t) + p t
  have lower : Continuous lo :=
    ((continuous_const.min (hg.sub continuous_const)).sub continuous_const).add continuous_const
  have upper : Continuous hi :=
    ((continuous_const.min (hg.sub continuous_subtypeVal)).sub
      (continuous_const.min (continuous_const.sub continuous_subtypeVal))).add continuous_const
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (lower.tendsto' t (p t) (by simp [lo])) (upper.tendsto' t (p t) (by simp [hi]))
  · intro s
    have := hp t s
    unfold table at this
    unfold lo
    linarith
  · intro s
    have := hp s t
    unfold table at this
    unfold hi
    linarith

theorem gap_local (hg : Continuous g) (hp : Honest (table value g) p)
    (hq : Honest (table value g) q) {t : D} (ne : g t ≠ t.val) :
    ∀ᶠ s in 𝓝 t, p s - q s = p t - q t := by
  have ht := hg.tendsto t
  have hv := (show Continuous (fun t : D => t.val) from continuous_subtypeVal).tendsto t
  rcases lt_or_gt_of_ne ne with a | a
  · filter_upwards [ht.eventually_lt hv a, ht.eventually_lt_const a, hv.eventually_const_lt a]
      with s b c d
    have e (r : D → ℝ) (hr : Honest (table value g) r) : r s - r t = g s - g t := by
      have l := hr t s
      have u := hr s t
      simp only [table, value, min_eq_right (sub_nonpos.mpr a.le), min_eq_right (sub_nonpos.mpr b.le),
        min_eq_right (sub_nonpos.mpr c.le), min_eq_right (sub_nonpos.mpr d.le)] at l u
      linarith
    linarith [e p hp, e q hq]
  · filter_upwards [hv.eventually_lt ht a, ht.eventually_const_lt a, hv.eventually_lt_const a]
      with s b c d
    have e (r : D → ℝ) (hr : Honest (table value g) r) : r s = r t := by
      have l := hr t s
      have u := hr s t
      simp only [table, value, min_eq_left (sub_nonneg.mpr a.le), min_eq_left (sub_nonneg.mpr b.le),
        min_eq_left (sub_nonneg.mpr c.le), min_eq_left (sub_nonneg.mpr d.le)] at l u
      linarith
    rw [e p hp, e q hq]

/-- With other reports fixed and private demand in (0,1], if a continuous quantity rule meets the
report exactly at most once, any two charges making honesty minimize unmet demand plus charge
differ by a constant. -/
theorem unique (hg : Continuous g)
    (fix : ∀ s t, g s = s.val → g t = t.val → s = t) :
    RevenueEquivalent (table value g) := by
  intro p q hp hq
  have : PreconnectedSpace D := Subtype.preconnectedSpace isPreconnected_Ioc
  let f (t : D) := p t - q t
  have cont : Continuous f := (continuous_price hg hp).sub (continuous_price hg hq)
  have exceptional (a b : D) (ne : f a ≠ f b) : ∃ t, g t = t.val ∧ f t = f a := by
    by_contra! h
    let S := {t | f t = f a}
    have closed : IsClosed S := isClosed_eq cont continuous_const
    have op : IsOpen S := by
      apply isOpen_iff_mem_nhds.mpr
      intro t e
      have nf : g t ≠ t.val := fun k => h t k e
      exact (gap_local hg hp hq nf).mono fun _ eq => eq.trans e
    have full := (show IsClopen S from ⟨closed, op⟩).eq_univ ⟨a, rfl⟩
    exact ne (show f b = f a from (show b ∈ S by rw [full]; trivial)).symm
  let a : D := ⟨1, zero_lt_one, le_rfl⟩
  refine ⟨f a, fun t => ?_⟩
  suffices f t = f a by unfold f at *; linarith
  by_contra k
  obtain ⟨s, hs, es⟩ := exceptional t a k
  obtain ⟨r, hr, er⟩ := exceptional a t (Ne.symm k)
  exact k (es.symm.trans ((congrArg f (fix s r hs hr)).trans er))

/-- The allocated quantity lies between the report and a common threshold,
and equals the report only at the threshold. -/
structure Between (g : D → ℝ) (c : ℝ) : Prop where
  low : ∀ t, t.val < c → t.val < g t ∧ g t ≤ c
  high : ∀ t, c < t.val → c ≤ g t ∧ g t < t.val
  equal : ∀ t, t.val = c → g t = c

def charge (c : ℝ) (g : D → ℝ) (t : D) := max 0 (g t - c)

theorem Between.honest {c : ℝ} (h : Between g c) :
    Honest (table value g) (charge c g) := by
  intro t s
  simp only [table, value, charge]
  rcases lt_trichotomy t.val c with k | k | k
  · obtain ⟨a, b⟩ := h.low t k
    rw [min_eq_left (sub_nonneg.mpr a.le), max_eq_left (sub_nonpos.mpr b)]
    exact sub_le_sub (min_le_left _ _) (le_max_left _ _)
  · rw [h.equal t k, k, sub_self, min_self, max_self]
    exact sub_le_sub (min_le_left _ _) (le_max_left _ _)
  · obtain ⟨a, b⟩ := h.high t k
    rw [min_eq_right (sub_nonpos.mpr b.le), max_eq_right (sub_nonneg.mpr a)]
    linarith [min_le_right (0 : ℝ) (g s - t.val), le_max_right (0 : ℝ) (g s - c)]

/-- For private demand in (0,1] with other reports fixed, if quantity varies continuously between
the report and a fixed threshold and equals the report only at that threshold, charging for the
quantity above the threshold makes honesty minimize unmet demand plus charge and fixes all
truthful charges up to a constant. -/
theorem rationing {c : ℝ} (hg : Continuous g) (h : Between g c) :
    Honest (table value g) (charge c g) ∧ RevenueEquivalent (table value g) := by
  have fix (t : D) (e : g t = t.val) : t.val = c := by
    rcases lt_trichotomy t.val c with k | k | k
    · exact ((h.low t k).1.ne e.symm).elim
    · exact k
    · exact ((h.high t k).2.ne e).elim
  exact ⟨h.honest, unique hg (fun s t a b => Subtype.ext ((fix s a).trans (fix t b).symm))⟩

def Regime (g : D → ℝ) : Prop :=
  (∀ t, g t < t.val) ∨ (∀ t, t.val < 1 → t.val < g t) ∧ (∀ t, t.val = 1 → g t = 1) ∨
    (Monotone g ∧ ∃ x : D, g x = x.val ∧
      (∀ t, t < x → t.val < g t) ∧ ∀ t, x < t → g t < t.val)

/-- For private demand in (0,1] with other reports fixed, charges making honesty minimize unmet
demand plus charge exist and are unique up to a constant if quantity varies continuously in [0,1]
and stays strictly below the report, stays strictly above until equality at 1, or is nondecreasing
with one crossing from strictly above to strictly below (4.3.5). -/
theorem three_cases (hg : Continuous g) (range : ∀ t, g t ∈ Icc (0 : ℝ) 1) (r : Regime g) :
    Implementable (table value g) ∧ RevenueEquivalent (table value g) := by
  have someThreshold : ∃ c, Between g c := by
    rcases r with low | ⟨over, top⟩ | ⟨mono, x, e, left, right⟩
    · exact ⟨0, fun t k => ((t.property.1).asymm k).elim,
        fun t _ => ⟨(range t).1, low t⟩, fun t k => (t.property.1.ne k.symm).elim⟩
    · exact ⟨1, fun t k => ⟨over t k, (range t).2⟩,
        fun t k => (k.not_ge t.property.2).elim, top⟩
    · refine ⟨x.val, fun t k => ?_, fun t k => ?_, ?_⟩
      · exact ⟨left t k, (mono (show t ≤ x from k.le)).trans_eq e⟩
      · exact ⟨e.symm.trans_le (mono (show x ≤ t from k.le)), right t k⟩
      · intro t k
        exact (congrArg g (Subtype.ext k : t = x)).trans e
  obtain ⟨c, hc⟩ := someThreshold
  exact ⟨⟨charge c g, hc.honest⟩, (rationing hg hc).2⟩

def proportional (s : ℝ) (t : D) := t.val / (t.val + s)

/-- For a retailer with private demand t in (0,1] and fixed total demand s ≥ 0 from others,
charging max(0, share + s − 1) for the share t/(t + s) makes honesty minimize unmet demand plus
charge and fixes truthful charges up to a constant (4.3.6). -/
theorem proportional_rule {s : ℝ} (hs : 0 ≤ s) :
    Honest (table value (proportional s)) (charge (1 - s) (proportional s)) ∧
    RevenueEquivalent (table value (proportional s)) := by
  have pos (t : D) := add_pos_of_pos_of_nonneg t.property.1 hs
  apply rationing
  · exact continuous_subtypeVal.div (continuous_subtypeVal.add continuous_const)
      fun t => (pos t).ne'
  constructor
  · intro t k
    unfold proportional
    constructor
    · apply (lt_div_iff₀ (pos t)).mpr
      linarith [mul_lt_mul_of_pos_left k t.property.1]
    · apply (div_le_iff₀ (pos t)).mpr
      linarith [mul_le_mul_of_nonneg_right k.le hs]
  · intro t k
    unfold proportional
    constructor
    · apply (le_div_iff₀ (pos t)).mpr
      linarith [mul_le_mul_of_nonneg_right k.le hs]
    · apply (div_lt_iff₀ (pos t)).mpr
      linarith [mul_lt_mul_of_pos_left k t.property.1]
  · intro t e
    unfold proportional
    rw [e, sub_add_cancel, div_one]

/-- For a retailer with private demand in (0,1] receiving exactly the reported amount, honesty
minimizes unmet demand plus charge both for free and with a refund of one minus the report, so
truthful charges can differ by more than a constant (Example 10). -/
theorem exact_demand :
    Honest (table value (fun t => t.val)) (fun _ => 0) ∧
    Honest (table value (fun t => t.val)) (fun t => t.val - 1) ∧
    ¬RevenueEquivalent (table value (fun t => t.val)) := by
  have free : Honest (table value (fun t => t.val)) (fun _ => 0) := by
    intro t s
    simp [table, value]
  have refund : Honest (table value (fun t => t.val)) (fun t => t.val - 1) := by
    intro t s
    simp only [table, value, sub_self, min_self]
    linarith [min_le_right (0 : ℝ) (s.val - t.val)]
  refine ⟨free, refund, fun h => ?_⟩
  obtain ⟨c, k⟩ := h _ _ free refund
  have a := k ⟨1, zero_lt_one, le_rfl⟩
  have b := k ⟨1/2, by norm_num, by norm_num⟩
  dsimp at a b
  linarith

end
end Vohra.IC.Rationing
