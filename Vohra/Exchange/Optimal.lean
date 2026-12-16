module

public import Vohra.Exchange.Mechanism

@[expose] public section

/-! Section 6.4.1. Iron the two virtual values separately. The seller's
virtual value is the negative of her virtual cost. The broker trades on
a weakly nonnegative sum, including ties. -/

namespace Vohra.Exchange
open Finset Optimal
noncomputable section

variable {S B : Type} [Fintype S] [Fintype B] {F : Law S} {G : Law B}
  {c u : S → ℝ} {v w : B → ℝ} {x y p q : Sheet S B}

structure OptimalBroker (F : Law S) (G : Law B) (c : S → ℝ) (v : B → ℝ)
    (x p q : Sheet S B) : Prop where
  feasible : Probability x
  truthful : Truthful c v x x p q
  voluntary : Voluntary c v x x p q
  bayesian : Bayesian F G c v x x p q
  participation : Participation F G c v x x p q
  noTrade : ∀ s b, x s b = 0 → p s b = 0 ∧ q s b = 0
  best : ∀ z r t, Probability z → Bayesian F G c v z z r t → Participation F G c v z z r t →
    revenue F G r t ≤ revenue F G p q
  bestWithDisposal : (∀ s, 0 ≤ c s) → ∀ z y r t, Possible z y →
    Bayesian F G c v z y r t → Participation F G c v z y r t →
    revenue F G r t ≤ revenue F G p q

private theorem score_bound (F : Law S) (G : Law B) (h : Possible x y)
    (hu : x = y ∨ ∀ s, u s ≤ 0) :
    surplus F G u w (G.rows x) (F.cols y) ≤ benchmark u w F G := by
  rw [surplus_eq]
  apply F.jointMean_mono
  intro s b
  obtain ⟨lo, mid, hi⟩ := h s b
  have cmp : u s * x s b ≤ u s * y s b := by
    rcases hu with e | k
    · rw [e]
    exact mul_le_mul_of_nonpos_left mid (k s)
  calc
    _ ≤ u s * y s b + w b * y s b := add_le_add_left cmp _
    _ = (u s + w b) * y s b := (add_mul _ _ _).symm
    _ ≤ max (u s + w b) 0 * y s b := mul_le_mul_of_nonneg_right (le_max_left _ _) lo
    _ ≤ max (u s + w b) 0 := mul_le_of_le_one_right (le_max_right _ _) (mid.trans hi)

variable [LinearOrder S] [LinearOrder B]

omit [Fintype B] [LinearOrder B] in
private theorem ironed_nonpos (hc : StrictAnti c) (nn : ∀ s, 0 ≤ c s)
    (hu : Ironed F.mass (virtual F.mass (-c)) u) (s : S) : u s ≤ 0 := by
  have raw (t : S) : virtual F.mass (-c) t ≤ 0 := by
    have tail : 0 ≤ tailMass F.mass t := sum_nonneg fun j _ => (F.pos j).le
    have inc := sub_nonneg.mpr (hc.neg.monotone (le_next t))
    exact sub_nonpos.mpr ((neg_nonpos.mpr (nn t)).trans
      (div_nonneg (mul_nonneg inc tail) (F.pos t).le))
  by_contra! h
  let z : S → ℝ := fun t => if u t = u s then 1 else 0
  have pool : Pooled u z := fun i j e => by simp only [z, e]
  have pos : 0 < ∑ t, F.mass t * u t * z t := by
    apply sum_pos'
    · intro t _
      by_cases e : u t = u s
      · simpa [z, e] using (mul_pos (F.pos t) h).le
      · simp [z, e]
    · exact ⟨s, mem_univ _, by simpa [z] using mul_pos (F.pos s) h⟩
  rw [hu.exact_on_pools z pool] at pos
  exact (not_lt.mpr (sum_nonpos fun t _ => mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (F.pos t).le (raw t))
    (show 0 ≤ z t from by unfold z; split <;> simp))) pos

/-- Under independent finite full-support laws, strictly decreasing costs and strictly increasing values, ironing bounds every Bayesian truthful interim-voluntary rule's revenue by the expected positive part of the score sum, including disposal when costs are nonnegative. -/
theorem ironed_bound (hc : StrictAnti c) (hv : StrictMono v)
    (hu : Ironed F.mass (virtual F.mass (-c)) u) (hw : Ironed G.mass (virtual G.mass v) w)
    (h : Possible x y) (cond : x = y ∨ ∀ s, 0 ≤ c s)
    (hp : Bayesian F G c v x y p q) (hr : Participation F G c v x y p q) :
    revenue F G p q ≤ benchmark u w F G := by
  obtain ⟨ha, hd⟩ := interim_monotone F G hc hv hp
  calc
    _ ≤ virtualGain F G c v (G.rows x) (F.cols y) := broker_bound F G hp hr
    _ ≤ surplus F G u w (G.rows x) (F.cols y) := add_le_add (hu.bound _ ha) (hw.bound _ hd)
    _ ≤ _ := score_bound F G h (cond.imp_right fun nn => ironed_nonpos hc nn hu)

/-- For one seller and one buyer with independent full-support finite private types, strictly
decreasing costs and strictly increasing values in report order and risk-neutral quasilinear
payoffs, trading one object when ironed virtual value covers ironed virtual cost and charging
discrete envelope prices is truthful and voluntary at every profile and earns the expected
positive part of that difference, the most any Bayesian truthful broker with unrestricted
transfers and interim participation relative to no trade can earn without disposal or with
disposal if costs are nonnegative. -/
theorem ironed_broker (hc : StrictAnti c) (hv : StrictMono v)
    (hu : Ironed F.mass (virtual F.mass (-c)) u) (hw : Ironed G.mass (virtual G.mass v) w) :
    let x := trade u w
    let p := sellerCharge c x
    let q := buyerCharge v x
    OptimalBroker F G c v x p q ∧ revenue F G p q = benchmark u w F G := by
  intro x p q
  have hx := trade_probability u w
  obtain ⟨ht, hir, hz⟩ := trade_incentives hc hv hx (trade_increasing hu.mono hw.mono)
  obtain ⟨ha, hd⟩ := trade_pooled u w F G
  have e : revenue F G p q = benchmark u w F G := by
    calc
      _ = virtualGain F G c v (G.rows x) (F.cols x) := broker_identity F G c v x
      _ = surplus F G u w (G.rows x) (F.cols x) :=
        (congrArg₂ (· + ·) (hu.exact_on_pools _ ha) (hw.exact_on_pools _ hd)).symm
      _ = _ := trade_surplus u w F G
  refine ⟨⟨hx, ht, hir, ht.bayesian F G, hir.participation F G, hz, ?_, ?_⟩, e⟩
  · intro z r t valid hp hr
    exact (ironed_bound hc hv hu hw valid.possible (.inl rfl) hp hr).trans_eq e.symm
  · intro nn z y r t valid hp hr
    exact (ironed_bound hc hv hu hw valid (.inr nn) hp hr).trans_eq e.symm

/-- For one seller and one buyer with independent full-support finite private types, strictly
decreasing costs and strictly increasing values in report order and risk-neutral quasilinear
payoffs, a broker can trade one object when ironed virtual value covers ironed virtual cost and
use discrete envelope prices to earn the expected positive part of that difference, the maximum
under Bayesian truthfulness, unrestricted transfers and interim participation relative to no
trade, even with disposal if costs are nonnegative. -/
theorem optimal_broker (F : Law S) (G : Law B) (hc : StrictAnti c) (hv : StrictMono v) :
    ∃ u w, let x := trade u w
           let p := sellerCharge c x
           let q := buyerCharge v x
           Ironed F.mass (virtual F.mass (-c)) u ∧ Ironed G.mass (virtual G.mass v) w ∧
           OptimalBroker F G c v x p q ∧ revenue F G p q = benchmark u w F G := by
  obtain ⟨u, hu⟩ := ironing_exists F.pos (virtual F.mass (-c))
  obtain ⟨w, hw⟩ := ironing_exists G.pos (virtual G.mass v)
  exact ⟨u, w, hu, hw, ironed_broker hc hv hu hw⟩

/-- With independent finite full-support laws, strictly decreasing costs and strictly increasing values, any optimal broker in the stated class attains the maximum of the corrected interim virtual-surplus program at the actual sale and purchase probabilities. -/
theorem OptimalBroker.solves (hc : StrictAnti c) (hv : StrictMono v)
    (h : OptimalBroker F G c v x p q) :
    Schedule F G (G.rows x) (F.cols x) ∧
    revenue F G p q = virtualGain F G c v (G.rows x) (F.cols x) ∧
    ∀ a d, Schedule F G a d → virtualGain F G c v a d ≤ revenue F G p q := by
  have cmp (a d) (ok : Schedule F G a d) : virtualGain F G c v a d ≤ revenue F G p q := by
    obtain ⟨z, r, t, hz, _, _, hp, hr, e⟩ := (broker_program F G hc hv _).mpr ⟨ok, le_rfl⟩
    exact e.trans (h.best z r t hz hp hr)
  have ⟨ok, le⟩ := (broker_program F G hc hv _).mp
    ⟨x, p, q, h.feasible, rfl, rfl, h.bayesian, h.participation, le_rfl⟩
  exact ⟨ok, le_antisymm le (cmp _ _ ok), cmp⟩

/-- When finite independent full-support laws have monotone signed virtual values, costs strictly decrease and values strictly increase, the optimal broker trades exactly at weakly nonnegative virtual gains and earns their expected positive part. -/
theorem regular_broker (hc : StrictAnti c) (hv : StrictMono v)
    (hu : Monotone (virtual F.mass (-c))) (hw : Monotone (virtual G.mass v)) :
    let u := virtual F.mass (-c)
    let w := virtual G.mass v
    let x := trade u w
    let p := sellerCharge c x
    let q := buyerCharge v x
    OptimalBroker F G c v x p q ∧ revenue F G p q = benchmark u w F G :=
  ironed_broker hc hv ⟨hu, fun _ _ => le_rfl, fun _ _ => rfl⟩
    ⟨hw, fun _ _ => le_rfl, fun _ _ => rfl⟩

end
end Vohra.Exchange
