module

public import Vohra.BargainRevelation.Mixing

@[expose] public section

/-! Page 3. In a mixed equilibrium the two message draws are independent
conditional on the reports. The direct procedure draws each reported type's
message and applies the same protocol. -/

namespace Vohra.Bargain.Mixing
open MeasureTheory Set Function Vohra.Continuous
noncomputable section

variable {I J A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
  {a b c d : ℝ} (G : Mixing I J A D) (σ : ℝ → I) (τ : ℝ → J)

/-- At each type pair almost every realization of the messages achieves
the available surplus. -/
def EfficientDraws (a b c d : ℝ) :=
  ∀ v ∈ Icc a b, ∀ s ∈ Icc c d, ∀ᵐ r ∂G.pairLaw (σ v) (τ s),
    (v - s) * G.game.x r.1 r.2 = max 0 (v - s)

/-- For independent message lotteries with integrable trade probabilities,
the averaged trade is efficient at every type pair exactly when almost every
message pair is efficient at each such pair of types. -/
theorem efficient_iff :
    (G.play σ τ).NoWaste a b c d ↔ G.EfficientDraws σ τ a b c d := by
  apply forall_congr'
  intro v
  apply forall_congr'
  intro _
  apply forall_congr'
  intro s
  apply forall_congr'
  intro _
  let ν := G.pairLaw (σ v) (τ s)
  have hi : Integrable (uncurry G.game.x) ν := G.trade (σ v) (τ s)
  have bound : (fun r : A × D => (v - s) * uncurry G.game.x r) ≤ᵐ[ν]
      fun _ => max 0 (v - s) := by
    apply Filter.Eventually.of_forall
    intro r
    have h := G.game.prob r.1 r.2
    rcases le_total v s with hvs | hvs
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hvs) h.1).trans (le_max_left _ _)
    · exact (mul_le_of_le_one_right (sub_nonneg.mpr hvs) h.2).trans (le_max_right _ _)
  have eq := integral_eq_iff_of_ae_le (hi.const_mul (v - s)) (integrable_const _) bound
  rw [integral_const_mul, integral_const, probReal_univ, one_smul] at eq
  exact eq

variable (B : Law a b) (S : Law c d)

/-- At almost every opposing cost the buyer's pure message has a finite
mean payoff over the opponent's draw. -/
def buyerDefined (v : ℝ) (m : A) :=
  ∀ᵐ s ∂S.μ, Integrable (fun n => v * G.game.x m n - G.game.p m n) (G.right.law (τ s))

/-- At almost every opposing value the seller's pure message has a finite
mean payoff over the opponent's draw. -/
def sellerDefined (s : ℝ) (n : D) :=
  ∀ᵐ v ∂B.μ, Integrable (fun m => G.game.z m n - s * G.game.x m n) (G.left.law (σ v))

/-- Both parties use voluntary best responses to the other party's mixed strategy. -/
def Bayesian :=
  MixedBest G.left (Icc a b) S.μ (G.asBuyer τ) (G.buyerDefined τ S) σ ∧
  MixedBest G.right (Icc c d) B.μ (G.asSeller σ) (G.sellerDefined σ B) τ

/-- Under independent interval laws and independent message draws, a
voluntary mixed equilibrium with integrable payoffs is a voluntary pure
equilibrium of the game whose messages name lotteries. -/
theorem bayesian (h : G.Bayesian σ τ B S) : (G.play σ τ).Bayesian B S :=
  ⟨h.1.combine _ (G.buyer_eq σ τ), h.2.combine _ (G.seller_eq σ τ)⟩

/-- For independent interval densities and private random draws, a voluntary
mixed equilibrium with integrable payoffs, measurable induced trade and
jointly integrable mean transfers gives the same truthful voluntary direct rule. -/
theorem voluntary (h : G.Bayesian σ τ B S) (hx : Measurable (G.play σ τ).x)
    (hp : Integrable (G.play σ τ).p (B.μ.prod S.μ))
    (hz : Integrable (G.play σ τ).z (B.μ.prod S.μ)) :
    Voluntary B S (G.play σ τ).x (G.play σ τ).p (G.play σ τ).z :=
  (G.play σ τ).voluntary B S (G.bayesian σ τ B S h) hx hp hz

/-- For independent interval densities and private random draws, an efficient
voluntary mixed equilibrium with integrable payoffs and jointly integrable
mean transfers gives efficient truthful voluntary trade with those transfers. -/
theorem revelation (h : G.Bayesian σ τ B S) (he : G.EfficientDraws σ τ a b c d)
    (hp : Integrable (G.play σ τ).p (B.μ.prod S.μ))
    (hz : Integrable (G.play σ τ).z (B.μ.prod S.μ)) :
    ∃ q, Efficient a b c d q ∧ Voluntary B S q (G.play σ τ).p (G.play σ τ).z :=
  (G.play σ τ).efficient_revelation B S (G.bayesian σ τ B S h)
    ((G.efficient_iff σ τ).mpr he) hp hz

/-- With private random draws and jointly integrable mean transfers,
the expected deficit of the original mixed play equals the direct deficit. -/
theorem budget (hp : Integrable (G.play σ τ).p (B.μ.prod S.μ))
    (hz : Integrable (G.play σ τ).z (B.μ.prod S.μ)) :
    let shortfall := fun r : ℝ × ℝ =>
      ∫ w, G.game.z w.1 w.2 - G.game.p w.1 w.2 ∂G.pairLaw (σ r.1) (τ r.2)
    Integrable shortfall (B.μ.prod S.μ) ∧
      deficit B S (G.play σ τ).p (G.play σ τ).z = ∫ r, shortfall r ∂(B.μ.prod S.μ) := by
  intro shortfall
  have eq : shortfall = (G.play σ τ).z - (G.play σ τ).p := by
    funext r
    exact integral_sub (G.received (σ r.1) (τ r.2)) (G.paid (σ r.1) (τ r.2))
  rw [eq]
  exact ⟨hz.sub hp, rfl⟩

/-- With private random draws and jointly integrable mean transfers,
if almost every message pair covers the seller's receipt at each type
pair then direct simulation needs no subsidy under independent interval laws. -/
theorem no_subsidy (hp : Integrable (G.play σ τ).p (B.μ.prod S.μ))
    (hz : Integrable (G.play σ τ).z (B.μ.prod S.μ))
    (h : ∀ v ∈ Icc a b, ∀ s ∈ Icc c d, ∀ᵐ r ∂G.pairLaw (σ v) (τ s),
      G.game.z r.1 r.2 ≤ G.game.p r.1 r.2) :
    deficit B S (G.play σ τ).p (G.play σ τ).z ≤ 0 := by
  apply (G.play σ τ).no_subsidy B S hp hz
  intro v hv s hs
  exact integral_mono_ae (G.received (σ v) (τ s)) (G.paid (σ v) (τ s)) (h v hv s hs)

end
end Vohra.Bargain.Mixing
