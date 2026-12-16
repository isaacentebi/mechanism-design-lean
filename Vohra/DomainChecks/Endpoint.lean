module

public import Vohra.DomainChecks.Lotteries
public import Vohra.ContinuousValues.Prices

@[expose] public section

/-! Page 62, immediately after Theorem 4.3.1. On the unit interval,
only the top type values the object and only a top report receives it.
The value of receiving nothing is always zero. -/

namespace Vohra.DomainChecks.Endpoint
open IC IC.Geometry Set Filter Topology
noncomputable section

def interval : Set ℝ := Icc 0 1

def low : interval := ⟨0,left_mem_Icc.mpr zero_le_one⟩
def high : interval := ⟨1,right_mem_Icc.mpr zero_le_one⟩

def give (t : ℝ) : Bool := decide (t = 1)
def value (t : ℝ) (i : Bool) : ℝ := if i then (if t = 1 then 1 else 0) else 0
def price (c : ℝ) (i : Bool) : ℝ := if i then c else 0
def charge (c : ℝ) (t : interval) := price c (give t.val)

def payoffs := restricted interval value give

/-- Both pure-outcome values are convex on the closed unit interval,
including the value that jumps upward at the top type. -/
theorem convex (i : Bool) : ConvexOn ℝ interval (fun t => value t i) := by
  cases i
  · exact convexOn_const (0 : ℝ) (convex_Icc _ _)
  refine ⟨convex_Icc _ _,?_⟩
  intro s hs t ht a b ha hb e
  have sl : s ≤ 1 := hs.2
  have tl : t ≤ 1 := ht.2
  rcases ha.eq_or_lt with hz | pa
  · simp [← hz,show b = 1 by linarith]
  rcases hb.eq_or_lt with hz | pb
  · simp [← hz,show a = 1 by linarith]
  simp only [value,ite_true,smul_eq_mul]
  by_cases h : a * s + b * t = 1
  · have sx : s = 1 := le_antisymm sl (by nlinarith [mul_le_mul_of_nonneg_left tl hb])
    have tx : t = 1 := le_antisymm tl (by nlinarith [mul_le_mul_of_nonneg_left sl ha])
    simp [sx,tx,e]
  · rw [ite_eq_right h]
    split_ifs <;> linarith

/-- For one quasilinear buyer with private type in [0,1], only type 1 valuing the object at 1, all
other values zero and only report 1 winning, charging losers zero makes truth optimal exactly when
the winner pays between 0 and 1 inclusive. -/
theorem price_iff (c : ℝ) : Honest payoffs (charge c) ↔ c ∈ interval := by
  constructor
  · intro h
    have a := h low high
    have b := h high low
    norm_num [charge,payoffs,restricted,value,price,give,low,high] at a b
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hl,hu⟩ t r
    simp only [charge,payoffs,restricted,value,price,give,decide_eq_true_eq]
    split_ifs <;> linarith

/-- For one quasilinear buyer with private type in [0,1], only type 1 valuing the object at 1 and
all other values zero, awarding it only at report 1 for any price in [0,1] and charging losers zero
gives every truthful type at least the outside payoff of zero. -/
theorem participation {c : ℝ} (hc : c ∈ interval) :
    IR payoffs (charge c) ∧ ∀ t : interval, t.val ≠ 1 → charge c t = 0 := by
  constructor
  · intro t
    simp only [charge,payoffs,restricted,value,price,give,decide_eq_true_eq]
    split_ifs <;> linarith [hc.2]
  · intro t h
    simp [charge,give,price,h]

/-- For one quasilinear buyer with private type in [0,1], only type 1 valuing the object at 1, all
other values zero and only report 1 winning, real charges are truthful exactly when all losers pay
the same amount and the winner pays between 0 and 1 more, inclusive. -/
theorem all_prices (p : interval → ℝ) :
    Honest payoffs p ↔ p high - p low ∈ interval ∧
      ∀ t : interval, t.val ≠ 1 → p t = p low := by
  constructor
  · intro h
    have a := h low high
    have b := h high low
    norm_num [payoffs,restricted,value,give,low,high] at a b
    refine ⟨?_,?_⟩
    · unfold interval
      simp only [mem_Icc,low,high]
      constructor <;> linarith
    · intro t ht
      have u := h low t
      have v := h t low
      norm_num [payoffs,restricted,value,give,low,ht] at u v
      unfold low
      linarith
  · rintro ⟨hc,h⟩ t r
    have eq (s : interval) : p s = charge (p high - p low) s + p low := by
      by_cases hs : s.val = 1
      · have he : s = high := Subtype.ext hs
        rw [he]
        simp [charge,price,give,high]
      · simp [charge,price,give,hs,h s hs]
    have hu := (price_iff _).mpr hc t r
    rw [eq r,eq t]
    linarith

/-- At every losing report the assigned value is constant, while at the
winning endpoint it fails even lower semicontinuity from inside the interval. -/
theorem discontinuity :
    (∀ t : interval, t.val ≠ 1 → Continuous (fun x => value x (give t))) ∧
    ¬ LowerSemicontinuousWithinAt (fun x => value x (give 1)) interval 1 := by
  constructor
  · intro t h
    simp [value,give,h,continuous_const]
  · intro h
    have pos := eventually_nhdsWithin_iff.mp (h 0 (by norm_num [value,give]))
    have left : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
    obtain ⟨x,hx,hx'⟩ := (left.and (pos.filter_mono nhdsWithin_le_nhds)).exists
    have he := hx' (show x ∈ interval from ⟨hx.1,hx.2.le⟩)
    simp [value,give,hx.2.ne] at he

/-- At the winning endpoint the assigned value is discontinuous even
relative to the feasible type interval. -/
theorem not_continuous : ¬ ContinuousWithinAt (fun x => value x (give 1)) interval 1 :=
  fun h => discontinuity.2 h.lowerSemicontinuousWithinAt

/-- On the segment from the winning report one to zero, the assigned
object value fails the lower semicontinuity used in the page 62 repair. -/
theorem segment_jump :
    ¬ LowerSemicontinuousWithinAt (fun r => value (line 1 0 r) (give 1)) interval 0 := by
  intro h
  have pos := eventually_nhdsWithin_iff.mp (h 0 (by norm_num [value,give]))
  have right : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨x,hx,hx'⟩ := (right.and (pos.filter_mono nhdsWithin_le_nhds)).exists
  have he := hx' (show x ∈ interval from ⟨hx.1.le,hx.2⟩)
  have hn : line (1 : ℝ) 0 x ≠ 1 := by simp [line,hx.1.ne']
  simp [value,give,hn] at he

/-- For one quasilinear buyer with private type in [0,1], only type 1 valuing the object at 1, all
other values zero and only report 1 winning, charging losers zero and the winner either 0 or 1 makes
truth and participation optimal with a zero outside option, so convex values alone fail to fix price
differences. -/
theorem counterexample :
    Convex ℝ interval ∧ (∀ i, ConvexOn ℝ interval (fun t => value t i)) ∧
    Function.Surjective (fun t : interval => give t) ∧
    Honest payoffs (charge 0) ∧ Honest payoffs (charge 1) ∧
    IR payoffs (charge 0) ∧ IR payoffs (charge 1) ∧
    ¬ RevenueEquivalent payoffs ∧ ¬ ConvexValues interval value give := by
  have a := (price_iff 0).mpr low.property
  have b := (price_iff 1).mpr high.property
  refine ⟨convex_Icc _ _,convex,?_,a,b,(participation low.property).1,
    (participation high.property).1,?_,?_⟩
  · rintro (_|_)
    · exact ⟨low,by norm_num [low,give]⟩
    · exact ⟨high,by norm_num [high,give]⟩
  · intro h
    obtain ⟨c,hc⟩ := h _ _ a b
    have l := hc low
    have u := hc high
    norm_num [charge,price,give,low,high] at l u
    linarith
  · intro h
    exact segment_jump (h.lower 1 high.property 0 low.property)

end
end Vohra.DomainChecks.Endpoint
