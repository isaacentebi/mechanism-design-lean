module

public import Vohra.BudgetLimit.Compare

@[expose] public section

namespace Vohra.BudgetLimit
open MeasureTheory Set
noncomputable section

variable {F : Law} {r c b u : ℝ} {n : ℕ} {A B : ℝ → ℝ}

/-- The reserve excludes only nonpositive adjusted scores, so
withholding below it weakly beats every nonnegative allocation there. -/
theorem below (h : Regular F) (hr : 0 ≤ r) (hrc : r ≤ c) (hc : c ≤ 1)
    (root : score F c r = 0) (zero : ∀ t ∈ Ico (0:ℝ) r, A t = 0)
    (nn : ∀ t ∈ unit, 0 ≤ B t) :
    0 ≤ ∫ t in (0:ℝ)..r, score F c t * gap F A B t := by
  apply intervalIntegral.integral_nonneg hr
  intro t ht
  rcases ht.2.eq_or_lt with he|hl
  · rw [he, root, zero_mul]
  have ht' : t ∈ unit := ⟨ht.1,ht.2.trans (hrc.trans hc)⟩
  have neg := h.score_lt ⟨hr.trans hrc,hc⟩ ht' ⟨hr,hrc.trans hc⟩ (hl.le.trans hrc) hl
  rw [root] at neg
  apply mul_nonneg_of_nonpos_of_nonpos neg.le
  rw [gap, zero t ⟨ht.1,hl⟩, mul_zero]
  exact sub_nonpos.mpr (mul_nonneg (h.pos _ ht').le (nn _ ht'))

/-- For a regular unit-interval law, a monotone rule withholding below
the zero of the adjusted score, constant above the pooling cutoff and
serving at least as much upper-tail mass between them as a nonnegative
monotone rival, earns weakly more virtual revenue less the multiplier
times the top normalized charge. -/
theorem comparison (h : Regular F) (hr : 0 ≤ r) (hrc : r ≤ c) (hc : c ≤ 1)
    (root : score F c r = 0) (ma : MonotoneOn A unit)
    (zero : ∀ t ∈ Ico (0:ℝ) r, A t = 0) (flat : ∀ t ∈ Icc c 1, A t = A 1)
    (mb : MonotoneOn B unit) (nn : ∀ t ∈ unit, 0 ≤ B t)
    (tails : ∀ s ∈ Icc r c, mass F B s ≤ mass F A s) :
    revenue F B - eta F c * top B ≤ revenue F A - eta F c * top A := by
  have rmem : r ∈ unit := ⟨hr,hrc.trans hc⟩
  have cmem : c ∈ unit := ⟨hr.trans hrc,hc⟩
  have bot : (0:ℝ) ∈ unit := left_mem_Icc.mpr zero_le_one
  have upper : (1:ℝ) ∈ unit := right_mem_Icc.mpr zero_le_one
  have sub : Icc r c ⊆ unit := Icc_subset_Icc hr hc
  have mon : MonotoneOn (score F c) (Icc r c) := by
    refine StrictMonoOn.monotoneOn ?_
    intro x hx y hy hxy
    exact h.score_lt cmem (sub hx) (sub hy) hx.2 hxy
  have hn := mon (left_mem_Icc.mpr hrc) (right_mem_Icc.mpr hrc) hrc
  rw [root] at hn
  have hgap := gap_int F ma mb
  have int : IntervalIntegrable (fun t => score F c t * gap F A B t) volume 0 1 :=
    hgap.continuousOn_mul (by rw [uIcc_of_le zero_le_one]; exact h.score_cont c)
  obtain ⟨s, hs, middle⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
    hrc root.ge mon (restrict_int hgap rmem cmem)
  have tail : 0 ≤ ∫ t in s..1, gap F A B t := by
    rw [tail_gap F ma mb (sub hs)]
    exact sub_nonneg.mpr (tails s hs)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (restrict_int hgap (sub hs) cmem) (restrict_int hgap cmem upper)] at tail
  have nonneg := mul_nonneg hn tail
  rw [mul_add, ← middle] at nonneg
  apply sub_nonneg.mp
  rw [← h.weighted_gap c ma mb, ← intervalIntegral.integral_add_adjacent_intervals
    (restrict_int int bot cmem) (restrict_int int cmem upper),
    ← intervalIntegral.integral_add_adjacent_intervals
    (restrict_int int bot rmem) (restrict_int int rmem cmem)]
  linarith only [nonneg, below h hr hrc hc root zero nn, h.above cmem ma mb flat]

/-- With regular density, positive bidder count and cutoffs satisfying
the budget and reserve equations, a monotone candidate with the stated
top price and binding middle tails beats every feasible rival, even
allowing a nonnegative bottom utility that relaxes the rival's budget. -/
theorem bound (h : Regular F) (hn : 0 < n) (cut : Cutoffs F n b r c)
    (ma : MonotoneOn (chance F n r c) unit)
    (price_eq : top (chance F n r c) = price F n r c)
    (tight : ∀ s ∈ Icc r c, (n:ℝ) * mass F (chance F n r c) s = 1 - F.cdf s ^ n)
    (hu : 0 ≤ u) (alt : Feasible F n (b + u) B) :
    revenue F B - u ≤ revenue F (chance F n r c) := by
  have hc : c ∈ unit := ⟨cut.low.trans cut.le,cut.high⟩
  have zero : ∀ t ∈ Ico (0:ℝ) r, chance F n r c t = 0 := by
    intro t ht
    rw [chance, ite_eq_left ht.2]
  have flat : ∀ t ∈ Icc c 1, chance F n r c t = chance F n r c 1 := by
    intro t ht
    rw [chance, ite_eq_right (not_lt.mpr (cut.le.trans ht.1)), ite_eq_right (not_lt.mpr ht.1),
      chance, ite_eq_right (not_lt.mpr (cut.le.trans cut.high)), ite_eq_right (not_lt.mpr cut.high)]
  have tails : ∀ s ∈ Icc r c, mass F B s ≤ mass F (chance F n r c) s := by
    intro s hs
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hn)
    rw [tight s hs]
    exact alt.tails s (Icc_subset_Icc cut.low cut.high hs)
  have cmp := comparison h cut.low cut.le cut.high cut.reserve ma zero flat alt.mono alt.nn tails
  have eta_top : eta F c * top (chance F n r c) = eta F c * b := by
    rcases cut.bind with one|bind
    · rw [one, eta, cdf_one]
      ring
    rw [price_eq, bind]
  rw [eta_top] at cmp
  obtain ⟨lo,hi⟩ := h.multiplier hc
  linarith only [cmp, mul_le_mul_of_nonneg_left alt.budget lo,
    mul_le_of_le_one_left hu hi]

end
end Vohra.BudgetLimit
