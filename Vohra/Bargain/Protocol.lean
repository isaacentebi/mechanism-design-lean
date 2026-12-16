module

public import Vohra.Bargain.Misses
public import Vohra.BargainRevelation.All

@[expose] public section

/-! Page 3. Combine the revelation principle and the financing proof.
The protocol's transfers, the induced choice probabilities and the
expectations all refer to the same selected equilibrium. -/

namespace Vohra.Bargain
open MeasureTheory Set Vohra.Continuous
noncomputable section

variable {a b c d : ℝ} (B : Law a b) (S : Law c d)
variable {M N : Type*} (P : Play M N)

/-- For independent private values with densities positive almost
everywhere on overlapping compact intervals, any efficient voluntary
Bayesian equilibrium of an arbitrary bilateral protocol with quasilinear
payoffs and integrable transfers needs a positive expected subsidy. -/
theorem Play.deficit_pos (hb : B.Positive) (hs : S.Positive)
    (hover : max a c < min b d) (h : P.Bayesian B S) (he : P.NoWaste a b c d)
    (hp : Integrable P.p (B.μ.prod S.μ)) (hz : Integrable P.z (B.μ.prod S.μ)) :
    0 < deficit B S P.p P.z := by
  obtain ⟨_,hx,ht⟩ := P.efficient_revelation B S h he hp hz
  exact myerson_satterthwaite B S hb hs hover hx ht

/-- Under independent densities positive almost everywhere on overlapping
compact intervals, voluntary Bayesian equilibrium with quasilinear payoffs,
jointly measurable trade, integrable transfers and no mean subsidy misses
strict gains with positive probability, whatever the message spaces. -/
theorem Play.misses (hb : B.Positive) (hs : S.Positive)
    (hover : max a c < min b d) (h : P.Bayesian B S) (hx : Measurable P.x)
    (hp : Integrable P.p (B.μ.prod S.μ)) (hz : Integrable P.z (B.μ.prod S.μ))
    (hf : deficit B S P.p P.z ≤ 0) :
    0 < ∫ r, miss P.x r ∂(B.μ.prod S.μ) :=
  missed_agreements B S hb hs hover ⟨hx,fun _ _ => P.game.prob _ _⟩
    (P.voluntary B S h hx hp hz) hf

variable {I J A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
  (G : Mixing I J A D) (σ : ℝ → I) (τ : ℝ → J)

/-- With independent densities positive almost everywhere on overlapping
compact intervals, a voluntary Bayesian equilibrium with private independent
random messages, integrable quasilinear payoffs and transfers, and efficiency
almost surely at each type pair has strictly positive mean deficit. -/
theorem Mixing.deficit_pos (hb : B.Positive) (hs : S.Positive)
    (hover : max a c < min b d) (h : G.Bayesian σ τ B S) (he : G.EfficientDraws σ τ a b c d)
    (hp : Integrable (G.play σ τ).p (B.μ.prod S.μ))
    (hz : Integrable (G.play σ τ).z (B.μ.prod S.μ)) :
    0 < deficit B S (G.play σ τ).p (G.play σ τ).z := by
  obtain ⟨_,hx,ht⟩ := G.revelation σ τ B S h he hp hz
  exact myerson_satterthwaite B S hb hs hover hx ht

/-- With independent densities positive almost everywhere on overlapping
compact intervals, voluntary Bayesian equilibrium in independent private
message lotteries with integrable quasilinear payoffs and transfers, measurable
mean trade and no mean subsidy misses strict gains with positive probability. -/
theorem Mixing.misses (hb : B.Positive) (hs : S.Positive)
    (hover : max a c < min b d) (h : G.Bayesian σ τ B S) (hx : Measurable (G.play σ τ).x)
    (hp : Integrable (G.play σ τ).p (B.μ.prod S.μ))
    (hz : Integrable (G.play σ τ).z (B.μ.prod S.μ))
    (hf : deficit B S (G.play σ τ).p (G.play σ τ).z ≤ 0) :
    0 < ∫ r, miss (G.play σ τ).x r ∂(B.μ.prod S.μ) :=
  (G.play σ τ).misses B S hb hs hover (G.bayesian σ τ B S h) hx hp hz hf

end
end Vohra.Bargain
