module

public import Vohra.Bargain.Market

@[expose] public section

/-! Page 3 and §2.3. Messages can be complete plans for a multistage
bargain. A protocol specifies the trade probability and the expected
transfers given each message pair. The buyer pays p and the seller
receives z. Both measure utility relative to keeping the initial rights. -/

namespace Vohra.Bargain
open MeasureTheory Set Vohra.Continuous
noncomputable section

/-- A possibly randomized bilateral mechanism with arbitrary message sets. -/
structure Protocol (M N : Type*) where
  x : M → N → ℝ
  p : M → N → ℝ
  z : M → N → ℝ
  prob : ∀ m n, x m n ∈ Icc (0 : ℝ) 1

/-- One fixed pair of strategies, with values outside the type intervals
irrelevant to the induced rule on the market. -/
structure Play (M N : Type*) where
  game : Protocol M N
  buyer : ℝ → M
  seller : ℝ → N

/-- Best response and participation at every type. A deviation is tested
whenever it has a finite expected payoff under the true type's belief. -/
structure InterimBest {M : Type*} (T : Set ℝ) (μ : ℝ → Measure ℝ)
    (u : ℝ → M → ℝ → ℝ) (σ : ℝ → M) : Prop where
  chosen : ∀ t ∈ T, Integrable (u t (σ t)) (μ t)
  best : ∀ t ∈ T, ∀ m, Integrable (u t m) (μ t) →
    (∫ s, u t m s ∂μ t) ≤ ∫ s, u t (σ t) s ∂μ t
  willing : ∀ t ∈ T, 0 ≤ ∫ s, u t (σ t) s ∂μ t

variable {M N : Type*} {a b c d : ℝ}

/-- For any conditional beliefs, simulating a reported type's action
preserves the selected best response and willingness to participate. -/
theorem InterimBest.simulate {T : Set ℝ} {μ : ℝ → Measure ℝ}
    {u : ℝ → M → ℝ → ℝ} {σ : ℝ → M} (h : InterimBest T μ u σ) :
    InterimBest T μ (fun t r => u t (σ r)) id :=
  ⟨h.chosen, fun t ht r => h.best t ht (σ r), h.willing⟩

namespace Play
variable (P : Play M N)

def x : Rule := fun r => P.game.x (P.buyer r.1) (P.seller r.2)
def p : Rule := fun r => P.game.p (P.buyer r.1) (P.seller r.2)
def z : Rule := fun r => P.game.z (P.buyer r.1) (P.seller r.2)

def buyerPayoff (v : ℝ) (m : M) (s : ℝ) :=
  v * P.game.x m (P.seller s) - P.game.p m (P.seller s)

def sellerPayoff (s : ℝ) (n : N) (v : ℝ) :=
  P.game.z (P.buyer v) n - s * P.game.x (P.buyer v) n

/-- The first belief is the buyer's law of costs at each value and the
second is the seller's law of values at each cost. -/
def Conditional (V C : Set ℝ) (μ ν : ℝ → Measure ℝ) :=
  InterimBest V μ P.buyerPayoff P.buyer ∧ InterimBest C ν P.sellerPayoff P.seller

/-- Independent type densities give the same opposing law at every own type. -/
abbrev Bayesian (B : Law a b) (S : Law c d) :=
  P.Conditional (Icc a b) (Icc c d) (fun _ => S.μ) (fun _ => B.μ)

/-- Ask the two parties for types and submit the selected pair of messages. -/
def direct : Play ℝ ℝ where
  game := ⟨fun v s => P.x (v,s), fun v s => P.p (v,s), fun v s => P.z (v,s),
    fun v s => P.game.prob (P.buyer v) (P.seller s)⟩
  buyer := id
  seller := id

/-- Under any type-dependent beliefs, even with correlation, a voluntary
pure Bayesian equilibrium gives a truthful voluntary direct simulation
with identical trade probabilities and transfers at every report pair. -/
theorem conditional_revelation {V C : Set ℝ} {μ ν : ℝ → Measure ℝ}
    (h : P.Conditional V C μ ν) :
    P.direct.Conditional V C μ ν ∧
    P.direct.x = P.x ∧ P.direct.p = P.p ∧ P.direct.z = P.z :=
  ⟨⟨h.1.simulate, h.2.simulate⟩, rfl, rfl, rfl⟩

/-- The selected messages realize every available gain from trade. -/
def NoWaste (a b c d : ℝ) : Prop :=
  ∀ v ∈ Icc a b, ∀ s ∈ Icc c d,
    (v - s) * P.game.x (P.buyer v) (P.seller s) = max 0 (v - s)

/-- Pointwise maximization of gains forces trade when value exceeds cost. -/
theorem trades (h : P.NoWaste a b c d) {v s : ℝ}
    (hv : v ∈ Icc a b) (hs : s ∈ Icc c d) (lt : s < v) : P.x (v,s) = 1 := by
  have e := h v hv s hs
  rw [max_eq_right (sub_pos.mpr lt).le] at e
  exact mul_left_cancel₀ (sub_pos.mpr lt).ne' (e.trans (mul_one _).symm)

/-- Pointwise maximization of gains rules out trade when cost exceeds value. -/
theorem keeps (h : P.NoWaste a b c d) {v s : ℝ}
    (hv : v ∈ Icc a b) (hs : s ∈ Icc c d) (lt : v < s) : P.x (v,s) = 0 := by
  have e := h v hv s hs
  rw [max_eq_left (sub_neg.mpr lt).le] at e
  exact (mul_eq_zero.mp e).resolve_left (sub_neg.mpr lt).ne

/-- With a measurable induced trade probability, maximizing gains at
every type pair is equivalent to efficient direct trade with arbitrary ties. -/
theorem efficient_iff (hx : Measurable P.x) :
    Efficient a b c d P.x ↔ P.NoWaste a b c d := by
  constructor
  · intro h v hv s hs
    change (v - s) * P.x (v,s) = _
    rcases lt_trichotomy v s with lt | rfl | lt
    · rw [h.keep _ ⟨hv, hs⟩ lt, mul_zero, max_eq_left (sub_neg.mpr lt).le]
    · simp
    · rw [h.trade _ ⟨hv, hs⟩ lt, mul_one, max_eq_right (sub_pos.mpr lt).le]
  · intro h
    exact ⟨hx, fun _ _ => P.game.prob _ _, fun _ hr => P.trades h hr.1 hr.2,
      fun _ hr => P.keeps h hr.1 hr.2⟩

/-- If every message pair pays the seller exactly the buyer's charge,
the induced direct transfers balance at every report pair. -/
theorem balanced (h : ∀ m n, P.game.z m n = P.game.p m n) : P.z = P.p :=
  funext fun _ => h _ _

variable (B : Law a b) (S : Law c d)

/-- For independent interval laws and jointly integrable transfers,
the direct deficit is exactly mean seller receipts minus mean buyer charges
in the original play. -/
theorem budget (hp : Integrable P.p (B.μ.prod S.μ)) (hz : Integrable P.z (B.μ.prod S.μ)) :
    deficit B S P.p P.z =
      (∫ r, P.game.z (P.buyer r.1) (P.seller r.2) ∂(B.μ.prod S.μ)) -
      ∫ r, P.game.p (P.buyer r.1) (P.seller r.2) ∂(B.μ.prod S.μ) :=
  integral_sub hz hp

/-- If the selected messages need no external money at any allowed type
pair, integrable transfers under independent interval laws also need none
in expectation after direct simulation. -/
theorem no_subsidy (hp : Integrable P.p (B.μ.prod S.μ)) (hz : Integrable P.z (B.μ.prod S.μ))
    (h : ∀ v ∈ Icc a b, ∀ s ∈ Icc c d,
      P.game.z (P.buyer v) (P.seller s) ≤ P.game.p (P.buyer v) (P.seller s)) :
    deficit B S P.p P.z ≤ 0 := by
  rw [P.budget B S hp hz]
  apply sub_nonpos.mpr
  apply integral_mono_ae hz hp
  filter_upwards [Bargain.ae_box B S] with r hr using h _ hr.1 _ hr.2

end Play
end
end Vohra.Bargain
