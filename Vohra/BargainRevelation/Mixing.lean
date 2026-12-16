module

public import Vohra.BargainRevelation.Ties

@[expose] public section

/-! A mixed strategy can use arbitrary probability distributions, including
continuous ones. Only the lotteries used by the strategy need to be listed.
A pure deviation can still choose any original message. -/

namespace Vohra.Bargain
open MeasureTheory Set Function Vohra.Continuous
noncomputable section

/-- Each index names a lottery over pure messages. -/
structure Lotteries (I A : Type*) [MeasurableSpace A] where
  law : I → Measure A
  prob : ∀ i, IsProbabilityMeasure (law i)

attribute [instance] Lotteries.prob

variable {I J A D : Type*} [MeasurableSpace A] [MeasurableSpace D]

/-- At each type the listed lotteries use messages with well-defined
conditional payoffs almost surely, the chosen lottery is voluntary and
no pure message with finite expected payoff beats it. -/
structure MixedBest (L : Lotteries I A) (T : Set ℝ) (μ : Measure ℝ)
    (u : ℝ → A → ℝ → ℝ) (defined : ℝ → A → Prop) (σ : ℝ → I) : Prop where
  valid : ∀ t ∈ T, ∀ i, ∀ᵐ m ∂L.law i, defined t m
  finite : ∀ t ∈ T, ∀ i, Integrable (uncurry (u t)) ((L.law i).prod μ)
  best : ∀ t ∈ T, ∀ m, defined t m → Integrable (u t m) μ →
    (∫ s, u t m s ∂μ) ≤ ∫ r, u t r.1 r.2 ∂((L.law (σ t)).prod μ)
  willing : ∀ t ∈ T, 0 ≤ ∫ r, u t r.1 r.2 ∂((L.law (σ t)).prod μ)

/-- With independent message draws and an opposing probability law,
integrable payoffs and optimality against pure deviations imply optimality
against every listed lottery, preserving interim participation. -/
theorem MixedBest.combine {L : Lotteries I A} {T : Set ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {u : ℝ → A → ℝ → ℝ} {defined : ℝ → A → Prop}
    {σ : ℝ → I} (h : MixedBest L T μ u defined σ) (U : ℝ → I → ℝ → ℝ)
    (hu : ∀ t i s, U t i s = ∫ m, u t m s ∂L.law i) :
    InterimBest T (fun _ => μ) U σ := by
  have eq (t : ℝ) (ht : t ∈ T) (i : I) :
      (∫ s, U t i s ∂μ) = ∫ r, u t r.1 r.2 ∂((L.law i).prod μ) := by
    simp only [hu]
    exact (integral_prod_symm _ (h.finite t ht i)).symm
  constructor
  · intro t ht
    rw [show U t (σ t) = _ from funext (hu t (σ t))]
    exact (h.finite t ht (σ t)).integral_prod_right
  · intro t ht i _
    rw [eq t ht, eq t ht]
    let k := ∫ r, u t r.1 r.2 ∂((L.law (σ t)).prod μ)
    have hi := h.finite t ht i
    rw [show (∫ r, u t r.1 r.2 ∂((L.law i).prod μ)) = _ from integral_prod _ hi]
    have hle : (∫ m, ∫ s, u t m s ∂μ ∂L.law i) ≤ ∫ _, k ∂L.law i := by
      apply integral_mono_ae hi.integral_prod_left (integrable_const k)
      filter_upwards [h.valid t ht i, hi.prod_right_ae] with m hd hm using h.best t ht m hd hm
    simpa only [integral_const, probReal_univ, one_smul] using hle
  · intro t ht
    rw [eq t ht]
    exact h.willing t ht

/-- Two families of independent message lotteries for an underlying game.
The trade probability and both transfers have means at each listed pair. -/
structure Mixing (I J A D : Type*) [MeasurableSpace A] [MeasurableSpace D] where
  game : Protocol A D
  left : Lotteries I A
  right : Lotteries J D
  trade : ∀ i j, Integrable (uncurry game.x) ((left.law i).prod (right.law j))
  paid : ∀ i j, Integrable (uncurry game.p) ((left.law i).prod (right.law j))
  received : ∀ i j, Integrable (uncurry game.z) ((left.law i).prod (right.law j))

namespace Mixing
variable (G : Mixing I J A D)

def pairLaw (i : I) (j : J) := (G.left.law i).prod (G.right.law j)

instance (i : I) (j : J) : IsProbabilityMeasure (G.pairLaw i j) := by
  unfold pairLaw
  infer_instance

/-- Average the original mechanism over the two independent message draws. -/
def averaged : Protocol I J where
  x i j := ∫ r, G.game.x r.1 r.2 ∂G.pairLaw i j
  p i j := ∫ r, G.game.p r.1 r.2 ∂G.pairLaw i j
  z i j := ∫ r, G.game.z r.1 r.2 ∂G.pairLaw i j
  prob i j := by
    refine ⟨integral_nonneg (fun _ => (G.game.prob _ _).1), ?_⟩
    have le : (∫ r, G.game.x r.1 r.2 ∂G.pairLaw i j) ≤ ∫ _, (1 : ℝ) ∂G.pairLaw i j :=
      integral_mono (G.trade i j) (integrable_const _) (fun _ => (G.game.prob _ _).2)
    simpa using le

def play (σ : ℝ → I) (τ : ℝ → J) : Play I J := ⟨G.averaged, σ, τ⟩

/-- A pure buyer message against the seller's random message at the given cost. -/
def asBuyer (τ : ℝ → J) (v : ℝ) (m : A) (s : ℝ) : ℝ :=
  ∫ n, v * G.game.x m n - G.game.p m n ∂G.right.law (τ s)

/-- A pure seller message against the buyer's random message at the given value. -/
def asSeller (σ : ℝ → I) (s : ℝ) (n : D) (v : ℝ) : ℝ :=
  ∫ m, G.game.z m n - s * G.game.x m n ∂G.left.law (σ v)

variable (σ : ℝ → I) (τ : ℝ → J)

/-- Against independent message draws with integrable outcomes, the buyer's
utility in the averaged game equals its mean utility in the original game. -/
theorem buyer_eq (v : ℝ) (i : I) (s : ℝ) :
    (G.play σ τ).buyerPayoff v i s = ∫ m, G.asBuyer τ v m s ∂G.left.law i := by
  change v * (∫ r, uncurry G.game.x r ∂G.pairLaw i (τ s)) -
    (∫ r, uncurry G.game.p r ∂G.pairLaw i (τ s)) = _
  rw [← integral_const_mul, pairLaw, ← integral_sub ((G.trade i (τ s)).const_mul v)
    (G.paid i (τ s))]
  exact integral_prod _ (((G.trade i (τ s)).const_mul v).sub (G.paid i (τ s)))

/-- Against independent message draws with integrable outcomes, the seller's
utility in the averaged game equals its mean utility in the original game. -/
theorem seller_eq (s : ℝ) (j : J) (v : ℝ) :
    (G.play σ τ).sellerPayoff s j v = ∫ n, G.asSeller σ s n v ∂G.right.law j := by
  change (∫ r, uncurry G.game.z r ∂G.pairLaw (σ v) j) -
    s * (∫ r, uncurry G.game.x r ∂G.pairLaw (σ v) j) = _
  rw [← integral_const_mul, pairLaw, ← integral_sub (G.received (σ v) j)
    ((G.trade (σ v) j).const_mul s)]
  exact integral_prod_symm _ ((G.received (σ v) j).sub ((G.trade (σ v) j).const_mul s))

end Mixing
end
end Vohra.Bargain
