module

public import Vohra.GrovesConverse.Charges
public import Vohra.Contour.Formula

@[expose] public section

/-! Page 80, the piecewise smooth relaxation. Each path piece is
parameterized on [0,1]. Its values share a Lipschitz bound and are
simultaneously differentiable almost everywhere. The report map,
allocation and charges themselves need no continuity or measurability. -/

namespace Vohra.GrovesConverse
open Efficiency Function IC Set MeasureTheory Filter
open scoped NNReal
noncomputable section

variable {T A I : Type} {v : T → A → ℝ} {g : T → A} {p q : T → ℝ}

/-- The uniform bound and the common exceptional set matter if
there are infinitely many outcomes. -/
def Piece (v : T → A → ℝ) (s t : T) : Prop :=
  ∃ (x : ℝ → T) (L : ℝ≥0), x 0 = s ∧ x 1 = t ∧
    (∀ a, LipschitzOnWith L (fun r => v (x r) a) (Icc 0 1)) ∧
    ∀ᵐ r ∂volume, r ∈ Ioo (0:ℝ) 1 → ∀ a, DifferentiableAt ℝ (fun y => v (x y) a) r

def Joined (v : T → A → ℝ) : Prop :=
  ∀ s t, Relation.ReflTransGen (Piece v) s t

def utility (v : T → A → ℝ) (g : T → A) (p : T → ℝ) (x : ℝ → T) (r : ℝ) :=
  v (x r) (g (x r)) - p (x r)

/-- Along any path where every outcome’s private value has the same
Lipschitz bound, the truthful quasilinear payoff satisfies that bound
under every truthful price schedule. -/
theorem utility_lipschitz (hp : Honest (table v g) p) {x : ℝ → T} {L : ℝ≥0}
    (hl : ∀ a, LipschitzOnWith L (fun r => v (x r) a) (Icc 0 1)) :
    LipschitzOnWith L (utility v g p x) (Icc 0 1) := by
  have one (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
      utility v g p x s - utility v g p x t ≤ L * dist s t := by
    have hu := hp (x t) (x s)
    have h := (hl (g (x s))).dist_le_mul s hs t ht
    rw [Real.dist_eq] at h
    unfold utility
    unfold table at hu
    linarith [(le_abs_self _).trans h]
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq,abs_le]
  have h := one t s ht hs
  rw [dist_comm] at h
  exact ⟨by linarith,one s t hs ht⟩

/-- At each time when the truthful payoff and the current outcome’s
private value are differentiable, their derivatives coincide for a
quasilinear buyer who never profits by lying. -/
theorem utility_deriv (hp : Honest (table v g) p) {x : ℝ → T} {r : ℝ}
    (hd : DifferentiableAt ℝ (fun y => v (x y) (g (x r))) r)
    (hu : DifferentiableAt ℝ (utility v g p x) r) :
    deriv (utility v g p x) r = deriv (fun y => v (x y) (g (x r))) r := by
  have hm : IsLocalMin (fun y => utility v g p x y - v (x y) (g (x r))) r := by
    apply Eventually.of_forall
    intro y
    have h := hp (x y) (x r)
    simp only [utility]
    unfold table at h
    linarith
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hu.hasDerivAt.sub hd.hasDerivAt))

/-- Along a path with a common Lipschitz bound on private values and
simultaneous differentiability almost everywhere, two truthful charges
for a quasilinear buyer change by the same amount between endpoints. -/
theorem piece_difference (hp : Honest (table v g) p) (hq : Honest (table v g) q)
    {s t : T} (h : Piece v s t) : p t - q t = p s - q s := by
  obtain ⟨x,L,rfl,rfl,hl,hd⟩ := h
  have hx (b : T → ℝ) (hb : Honest (table v g) b) :
      AbsolutelyContinuousOnInterval (utility v g b x) 0 1 :=
    (show LipschitzOnWith L (utility v g b x) (uIcc 0 1)
      from by rw [uIcc_of_le zero_le_one]; exact utility_lipschitz hb hl).absolutelyContinuousOnInterval
  have h1 := hx p hp
  have h2 := hx q hq
  have he : deriv (utility v g p x) =ᵐ[volume.restrict (uIoc 0 1)]
      deriv (utility v g q x) := by
    rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [h1.ae_differentiableAt,h2.ae_differentiableAt,hd,volume.ae_ne (1:ℝ)]
      with r hpr hqr hdr hr hmem
    have hu := uIoc_subset_uIcc hmem
    rw [uIoc_of_le zero_le_one] at hmem
    have hrd := hdr ⟨hmem.1,lt_of_le_of_ne hmem.2 hr⟩ (g (x r))
    exact (utility_deriv hp hrd (hpr hu)).trans (utility_deriv hq hrd (hqr hu)).symm
  have hval := intervalIntegral.integral_congr_ae_restrict he
  rw [h1.integral_deriv_eq_sub,h2.integral_deriv_eq_sub] at hval
  unfold utility at hval
  linarith

/-- If any two types can be joined by finitely many paths on each of
which private values share a Lipschitz bound and are simultaneously
differentiable almost everywhere, any two truthful charges for the same
quasilinear rule differ by a constant. -/
theorem path_revenue (hv : Joined v) : RevenueEquivalent (table v g) := by
  intro p q hp hq
  rcases isEmpty_or_nonempty T with ht | hne
  · exact ⟨0,fun t => isEmptyElim t⟩
  let s := Classical.choice hne
  refine ⟨p s - q s,fun t => ?_⟩
  suffices hh : p t - q t = p s - q s by linarith
  induction hv s t with
  | refl => rfl
  | tail _ h ih => exact (piece_difference hp hq h).trans ih

/-- For an efficient allocation to finitely many quasilinear private-value
agents, truth is weakly dominant exactly for Groves charges if any two
reports of each agent can be joined by finitely many paths on each of
which values share a Lipschitz bound and are simultaneously differentiable
almost everywhere. -/
theorem paths_iff [Fintype I] [DecidableEq I] {V : I → T → A → ℝ}
    {G : (I → T) → A} {B : I → (I → T) → ℝ}
    (hg : Efficient V G) (hv : ∀ i, Joined (V i)) :
    DSIC V G B ↔ IsGroves V G B :=
  dsic_iff hg fun i _ => path_revenue (hv i)

end
end Vohra.GrovesConverse
