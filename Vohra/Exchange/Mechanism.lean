module

public import Vohra.Exchange.Incentives

@[expose] public section

/-! The broker uses a single trade decision. At each fixed report of the
other party, charge the discrete envelope price for that decision. -/

namespace Vohra.Exchange
open Finset Optimal
noncomputable section

variable {S B : Type} (u : S → ℝ) (w : B → ℝ)

/-- The seller's score is signed, so its negative is the ironed virtual cost. -/
def trade (s : S) (b : B) : ℝ := if 0 ≤ u s + w b then 1 else 0

theorem trade_probability : Probability (trade u w) := by
  intro s b
  unfold trade
  split <;> simp

variable [Fintype S] [Fintype B] (F : Law S) (G : Law B)

/-- Expected positive part of the signed score sum. -/
def benchmark := F.jointMean G (fun s b => max (u s + w b) 0)

/-- Under independent finite type distributions, trading whenever the two scores sum to at least
zero yields expected score equal to the expected positive part of their sum. -/
theorem trade_surplus :
    surplus F G u w (G.rows (trade u w)) (F.cols (trade u w)) = benchmark u w F G := by
  rw [surplus_eq]
  unfold benchmark
  congr 1
  funext s b
  rw [← add_mul, trade]
  split
  · rename_i h
    rw [mul_one, max_eq_left h]
  · rename_i h
    rw [mul_zero, max_eq_right (le_of_not_ge h)]

/-- With independent finite types and trade at nonnegative total scores, equal scores give equal
interim trade chances among sellers and among buyers. -/
theorem trade_pooled :
    Pooled u (G.rows (trade u w)) ∧ Pooled w (F.cols (trade u w)) := by
  constructor
  · intro s t e
    exact sum_congr rfl fun b _ => by simp [trade, e]
  · intro b t e
    exact sum_congr rfl fun s _ => by simp [trade, e]

variable [LinearOrder S] [LinearOrder B]
  {c : S → ℝ} {v : B → ℝ} {x : Sheet S B} {u w}

def Increasing (x : Sheet S B) : Prop :=
  (∀ b, Monotone (fun s => x s b)) ∧ (∀ s, Monotone (x s))

omit [Fintype S] [Fintype B] in
/-- If both parties’ scores are nondecreasing in their own ordered reports, trading whenever the two
scores sum to at least zero is nondecreasing in each report with the other fixed. -/
theorem trade_increasing (hu : Monotone u) (hw : Monotone w) : Increasing (trade u w) := by
  have step {a b : ℝ} (h : a ≤ b) :
      (if 0 ≤ a then (1 : ℝ) else 0) ≤ if 0 ≤ b then 1 else 0 := by
    by_cases k : 0 ≤ a
    · simp [k, k.trans h]
    · rw [ite_eq_right k]
      split <;> simp
  exact ⟨fun _ _ _ e => step (add_le_add_left (hu e) _),
    fun _ _ _ e => step (add_le_add_right (hw e) _)⟩

def sellerCharge (c : S → ℝ) (x : Sheet S B) : Sheet S B :=
  fun s b => price (-c) (fun t => x t b) s

def buyerCharge (v : B → ℝ) (x : Sheet S B) : Sheet S B :=
  fun s b => price v (x s) b

omit [LinearOrder B] in
private theorem price_mean (v : S → ℝ) (x : Sheet S B) (s : S) (G : Law B) :
    G.mean (fun b => price v (fun t => x t b) s) = price v (G.rows x) s := by
  simp only [price_eq, Law.rows, Law.mean, mul_sub, mul_sum, sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun b _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun b _ => by ring

/-- For any finite ordered seller and buyer supports with independent full-support laws, the profile charges have expected revenue equal to the virtual surplus of the common trade rule. -/
theorem broker_identity (c : S → ℝ) (v : B → ℝ) (x : Sheet S B) :
    revenue F G (sellerCharge c x) (buyerCharge v x) =
      virtualGain F G c v (G.rows x) (F.cols x) := by
  have ep : G.rows (sellerCharge c x) = price (-c) (G.rows x) :=
    funext fun s => price_mean _ x s G
  have eq : F.cols (buyerCharge v x) = price v (F.cols x) :=
    funext fun b => price_mean v (fun b s => x s b) b F
  rw [revenue_eq, ep, eq, Law.mean, Law.mean, virtual_identity F.pos, virtual_identity G.pos]
  rfl

omit [Fintype B] [LinearOrder B] in
private theorem zero_price {v z : S → ℝ} (hz : Monotone z) (nn : ∀ s, 0 ≤ z s)
    {s : S} (e : z s = 0) : price v z s = 0 := by
  rw [price_eq, e, mul_zero, sum_eq_zero]
  · simp
  · intro t ht
    have k := le_antisymm ((hz (mem_filter.mp ht).2.le).trans_eq e) (nn t)
    rw [k, mul_zero]

/-- With finite private types ordered by strictly decreasing cost and strictly increasing value, any valid trade probability increasing in both reports and priced by the discrete envelopes is dominant-strategy truthful, individually rational at every profile and makes no transfers without trade. -/
theorem trade_incentives (hc : StrictAnti c) (hv : StrictMono v)
    (hx : Probability x) (hm : Increasing x) :
    Truthful c v x x (sellerCharge c x) (buyerCharge v x) ∧
    Voluntary c v x x (sellerCharge c x) (buyerCharge v x) ∧
    ∀ s b, x s b = 0 → sellerCharge c x s b = 0 ∧ buyerCharge v x s b = 0 := by
  refine ⟨⟨fun b => price_IC hc.neg (hm.1 b), fun s => price_IC hv (hm.2 s)⟩,
    ⟨fun b => price_IR hc.neg fun s => (hx s b).1,
     fun s => price_IR hv fun b => (hx s b).1⟩, fun s b e => ?_⟩
  exact ⟨zero_price (hm.1 b) (fun t => (hx t b).1) e,
    zero_price (hm.2 s) (fun t => (hx s t).1) e⟩

end
end Vohra.Exchange
