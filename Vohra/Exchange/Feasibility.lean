module

public import Vohra.Exchange.Routing

@[expose] public section

/-! Section 6.4.1. Exact reduced form for bilateral trade. The supports need
not have the same size, and the proposed interim schedules need not yet
satisfy any incentive conditions. -/

namespace Vohra.Exchange
open Finset LP.Transport Border
noncomputable section

variable {S B : Type} [Fintype S] [Fintype B] (F : Law S) (G : Law B)
  {a : S → ℝ} {d : B → ℝ}

def Bounds (a : S → ℝ) (d : B → ℝ) : Prop :=
  (∀ s, 0 ≤ a s ∧ a s ≤ 1) ∧ (∀ b, 0 ≤ d b ∧ d b ≤ 1)

theorem interim_bounds {x y : Sheet S B} (h : Possible x y) : Bounds (G.rows x) (F.cols y) := by
  obtain ⟨hx, hy⟩ := h.bounds
  exact ⟨fun s => ⟨G.mean_nonneg fun b => (hx s b).1,
    (G.mean_mono fun b => (hx s b).2).trans_eq (G.mean_const 1)⟩,
    fun b => ⟨F.mean_nonneg fun s => (hy s b).1,
    (F.mean_mono fun s => (hy s b).2).trans_eq (F.mean_const 1)⟩⟩

section Sets
variable [DecidableEq S] [DecidableEq B]

def Room (a : S → ℝ) (d : B → ℝ) (u : Finset S) (v : Finset B) : Prop :=
  mass F.mass (fun s => 1 - a s) u + mass G.mass d v ≤
    1 - outside F.mass u * outside G.mass v

/-- Under independent finite laws, each retention and delivery bound says that purchases by the selected buyers cannot exceed sales by the selected sellers plus the probability of those buyers meeting other sellers. -/
theorem room_iff (u : Finset S) (v : Finset B) :
    Room F G a d u v ↔ mass G.mass d v ≤
      mass F.mass a u + outside F.mass u * ∑ b ∈ v, G.mass b := by
  have e : outside F.mass u + ∑ s ∈ u, F.mass s = 1 :=
    (sum_compl_add_sum _ _).trans F.total
  have k : outside G.mass v = 1 - ∑ b ∈ v, G.mass b :=
    eq_sub_iff_add_eq.mpr ((sum_compl_add_sum _ _).trans G.total)
  simp only [Room, mass, mul_sub, mul_one, sum_sub_distrib, k]
  constructor <;> intro h <;> linarith

namespace Routing

private theorem requested (k : Finset (S ⊕ B)) (u : Finset S) (v : Finset B)
    (hs : ∀ s, Sum.inl s ∈ k ↔ s ∈ u) (hb : ∀ b, Sum.inr b ∈ k ↔ b ∈ v) :
    ∑ i ∈ k, demand F G a d i =
      mass F.mass (fun s => 1 - a s) u + mass G.mass d v := by
  have e : k = univ.filter (fun i => i ∈ k) := by ext; simp
  rw [e, sum_filter, Fintype.sum_sum_type]
  simp [demand, hs, hb, mass]

private theorem available (k : Finset (S ⊕ B)) (u : Finset S) (v : Finset B)
    (hs : ∀ s, Sum.inl s ∈ k ↔ s ∈ u) (hb : ∀ b, Sum.inr b ∈ k ↔ b ∈ v) :
    ∑ r ∈ sources recipient k, supply F G r = 1 - outside F.mass u * outside G.mass v := by
  have all : ∑ r, supply F G r = 1 := by
    rw [Fintype.sum_prod_type]
    simp [supply, ← mul_sum, G.total, F.total]
  have missed : (sources recipient k)ᶜ = uᶜ ×ˢ vᶜ := by
    ext ⟨s,b⟩
    simp [sources_iff, Bool.exists_bool, recipient, hs, hb]
  have other : ∑ r ∈ (sources recipient k)ᶜ, supply F G r = outside F.mass u * outside G.mass v := by
    rw [missed, sum_product]
    simp only [supply, outside, ← mul_sum, ← sum_mul]
  rw [← all, ← other]
  exact eq_sub_iff_add_eq.mpr (sum_add_sum_compl _ _)

/-- For independent finite draws with positive type probabilities, the flow cut tests are equivalent
to requiring that for every pair of type subsets, weighted seller retention plus buyer receipt never
exceeds the probability that a selected type appears. -/
theorem cuts_iff :
    Cuts recipient (supply F G) (demand F G a d) ↔ ∀ u v, Room F G a d u v := by
  constructor
  · intro test u v
    classical
    let k := univ.filter (Sum.elim (fun s => s ∈ u) (fun b => b ∈ v))
    have hs (s : S) : Sum.inl s ∈ k ↔ s ∈ u := by simp [k]
    have hb (b : B) : Sum.inr b ∈ k ↔ b ∈ v := by simp [k]
    unfold Room
    rw [← requested F G k u v hs hb, ← available F G k u v hs hb]
    exact test k
  · intro test k
    let u := univ.filter (fun s => Sum.inl s ∈ k)
    let v := univ.filter (fun b => Sum.inr b ∈ k)
    have hs (s : S) : Sum.inl s ∈ k ↔ s ∈ u := by simp [u]
    have hb (b : B) : Sum.inr b ∈ k ↔ b ∈ v := by simp [v]
    rw [requested F G k u v hs hb, available F G k u v hs hb]
    exact test u v

end Routing

/-- For one seller and one buyer with independent full-support laws on finite type sets,
randomized trade in one object with disposal can realize given interim surrender and receipt
probabilities exactly when, for every pair of type subsets including empty sets, the chances of a
selected seller keeping the object and a selected buyer receiving it sum to at most the chance
that a selected type appears. -/
theorem disposal_iff :
    DisposalReduced F G a d ↔ Bounds a d ∧ ∀ u v, Room F G a d u v := by
  have e (h : Bounds a d) : DisposalReduced F G a d ↔ ∀ u v, Room F G a d u v := by
    have nn : 0 ≤ Routing.demand F G a d := by
      rintro (s | b)
      · exact mul_nonneg (F.pos _).le (sub_nonneg.mpr (h.1 s).2)
      · exact mul_nonneg (G.pos _).le (h.2 b).1
    rw [Routing.routing_iff, feasible_iff (fun r => (Routing.positive F G r).le) nn, Routing.cuts_iff]
  constructor
  · intro h
    have bounds : Bounds a d := by
      obtain ⟨x, y, hx, rfl, rfl⟩ := h
      exact interim_bounds F G hx
    exact ⟨bounds, (e bounds).mp h⟩
  · exact fun h => (e h.1).mpr h.2

/-- For one seller and one buyer with independent full-support laws on finite type sets,
randomized trade in one object without disposal can realize given interim sale and purchase
probabilities exactly when expected sales equal expected purchases and, for every pair of type
subsets including empty sets, the chances of a selected seller keeping the object and a selected
buyer receiving it sum to at most the chance that a selected type appears. -/
theorem trade_feasibility :
    TradeReduced F G a d ↔ Bounds a d ∧ F.mean a = G.mean d ∧ ∀ u v, Room F G a d u v := by
  rw [trade_balance, disposal_iff]
  exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

end Sets

variable [LinearOrder S] [LinearOrder B]

/-- The order on seller reports is the order of minus cost. -/
def Lower (u : Finset S) : Prop := u = ∅ ∨ ∃ r, u = univ.filter (fun t => t ≤ r)

def TradeCutoffs (a : S → ℝ) (d : B → ℝ) : Prop :=
  ∀ u v, Lower u → Upper v → Room F G a d u v

/-- Under independent finite full-support laws, with interim sale increasing in minus cost and purchase increasing in value, it suffices to test lower seller tails and upper buyer tails, allowing either to be empty. -/
theorem trade_cutoffs_iff (ha : Monotone a) (hd : Monotone d) :
    (∀ u v, Room F G a d u v) ↔ TradeCutoffs F G a d := by
  refine ⟨fun h u v _ _ => h u v, fun h u v => ?_⟩
  have dec : Monotone (α := Sᵒᵈ) (fun s => 1 - a s) :=
    fun _ _ e => sub_le_sub_left (ha e) _
  obtain ⟨u', hu, hu'⟩ := best_tail (T := Sᵒᵈ) (fun s => (F.pos s).le) dec (outside G.mass v)
  obtain ⟨v', hv, hv'⟩ := best_tail (fun b => (G.pos b).le) hd (outside F.mass u')
  have left : mass F.mass (fun s => 1 - a s) u + outside G.mass v * outside F.mass u ≤
      mass F.mass (fun s => 1 - a s) u' + outside G.mass v * outside F.mass u' := hu' u
  have right := hv' v
  have final := h u' v' hu hv
  unfold Room at final ⊢
  linarith

def Schedule (a : S → ℝ) (d : B → ℝ) : Prop :=
  Monotone a ∧ Monotone d ∧ Bounds a d ∧ F.mean a = G.mean d ∧ TradeCutoffs F G a d

/-- For independent finite ordered types with positive probabilities, nondecreasing interim
schedules permit trade without disposal exactly when they lie in [0,1], agree in expectation and
satisfy the joint bounds for lower seller tails and upper buyer tails, allowing empty tails. -/
theorem schedule_iff :
    Schedule F G a d ↔ Monotone a ∧ Monotone d ∧ TradeReduced F G a d := by
  unfold Schedule
  rw [trade_feasibility]
  exact and_congr_right fun ha => and_congr_right fun hd => by rw [trade_cutoffs_iff F G ha hd]

end
end Vohra.Exchange
