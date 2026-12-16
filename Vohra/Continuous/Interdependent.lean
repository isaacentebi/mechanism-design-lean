module

public import Vohra.Continuous.Conditional
public import Vohra.Continuous.Auction
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-! Section 6.2.7, p. 135.  Top crossing includes the seller's outside
option of not allocating.  At ties, each eligible top bidder gets the same
chance.  A bidder who raises a winning signal must remain eligible. -/

namespace Vohra.Continuous.Signal
open MeasureTheory Set Function
open Vohra.Optimal (Rule offers share winners)
noncomputable section

variable {a b : ℝ} {I : Type} [DecidableEq I] {v x : Rule I ℝ}

def charges (a : ℝ) (v x : Rule I ℝ) : Rule I ℝ :=
  fun r i => price (offers v i r) (offers x i r) a (r i)

theorem offers_charges (a : ℝ) (v x : Rule I ℝ) (i : I) (r : I → ℝ) :
    offers (charges a v x) i r = price (offers v i r) (offers x i r) a := by
  funext t
  change price (offers v i (update r i t)) (offers x i (update r i t)) a (update r i t i) = _
  rw [Optimal.offers_update, Optimal.offers_update, update_self]

theorem charges_EPIC (hv : Ordered a b v) (hx : MonotoneRule a b x) :
    EPIC a b v x (charges a v x) := by
  intro i r hr
  rw [offers_charges]
  exact price_truthful (hv i r hr).1 (hv i r hr).2.monotoneOn (hx i r hr)

variable [Fintype I]

theorem charges_voluntary (hv : Ordered a b v) (hf : Feasible a b x) (hx : MonotoneRule a b x) :
    Voluntary a b v x (charges a v x) := by
  intro i r hr t ht
  rw [offers_charges]
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  exact price_IR (hv i r hr).1 (hv i r hr).2.monotoneOn (hx i r hr)
    ((hf.2 _ (hr.update i ha)).1 i) ht

/-- Jointly continuous values and a measurable feasible allocation give measurable derivative-weighted envelope payments. -/
theorem charges_measurable (hc : ∀ i, Continuous fun r => v r i) (hx : Feasible a b x)
    (i : I) : Measurable fun r => charges a v x r i := by
  have hm : Continuous (uncurry (offers v i)) := by
    apply (hc i).comp (f := fun z : (I → ℝ) × ℝ => update z.1 i z.2)
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · simpa [hj] using (continuous_snd : Continuous (@Prod.snd (I → ℝ) ℝ))
    simpa [comp_def, update_of_ne hj] using
      ((continuous_apply j).comp (continuous_fst : Continuous (@Prod.fst (I → ℝ) ℝ)))
  have hq : Measurable (uncurry (offers x i)) :=
    (hx.1 i).comp ((measurable_replace i).comp measurable_swap)
  have he (r : I → ℝ) : charges a v x r i =
      v r i * x r i - ∫ t in a..r i, deriv (offers v i r) t * offers x i r t := by
    simp [charges, price, offers]
  simp_rw [he]
  refine ((hc i).measurable.fun_mul (hx.1 i)).fun_sub
    (measurable_interval measurable_const (measurable_pi_apply i) ?_)
  exact (measurable_deriv_with_param hm).fun_mul hq

/-- With jointly continuous values strictly increasing and absolutely continuous in own signal on the compact box, a feasible own-monotone allocation gives integrable derivative-weighted charges under the joint law. -/
theorem charges_integrable (M : Model I a b) (hc : ∀ i, Continuous fun r => v r i)
    (hv : Ordered a b v) (hf : Feasible a b x) (hx : MonotoneRule a b x) :
    M.FiniteMean (charges a v x) := by
  intro i
  have hbox : IsCompact (univ.pi fun _ : I => Icc a b) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C,hC⟩ := hbox.exists_bound_of_continuousOn (hc i).continuousOn
  refine Integrable.of_bound (charges_measurable hc hf i).aestronglyMeasurable C ?_
  filter_upwards [M.support] with r hr
  have ht := hr i
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  obtain ⟨hac,hv'⟩ := hv i r hr
  have hq := hx i r hr
  have hb (t : ℝ) (ht : t ∈ Icc a b) :
      |offers v i r t * offers x i r (r i)| ≤ C := by
    rw [← Real.norm_eq_abs, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (hf.norm_le (hr.update i (hr i)) i)).trans (hC _ (mem_univ_pi.mpr (hr.update i ht)))
  have hu := price_IR hac hv'.monotoneOn hq ((hf.2 _ (hr.update i ha)).1 i) ht
  have hl := (rent_bounds hac hv'.monotoneOn hq ha ht ht.1).2
  rw [Real.norm_eq_abs, charges]
  refine (abs_le_max_abs_abs ?_ (sub_nonneg.mp hu)).trans (max_le (hb a ha) (hb _ ht))
  unfold price
  linarith

def TopCrossing (a b : ℝ) (w : Rule I ℝ) : Prop :=
  ∀ i r, InBox a b r → ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t →
    i ∈ winners (w (update r i s)) →
    0 ≤ w (update r i t) i ∧ ∀ j, j ≠ i → w (update r i t) j < w (update r i t) i

/-- If a weakly leading eligible bidder becomes strictly first and remains eligible after an own-signal increase, then equal division among highest nonnegative scores is nondecreasing in each bidder's own signal. -/
theorem crossing_monotone {w : Rule I ℝ} (hc : TopCrossing a b w) :
    MonotoneRule a b (fun r => share (w r)) := by
  intro i r hr s hs t ht hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  change share (w (update r i s)) i ≤ share (w (update r i t)) i
  by_cases hw : i ∈ winners (w (update r i s))
  · obtain ⟨hn,hm⟩ := hc i r hr s hs t ht hst hw
    have hs' : winners (w (update r i t)) = {i} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨Optimal.mem_winners.mpr ⟨hn, fun j => ?_⟩, fun j hj => ?_⟩
      · rcases eq_or_ne j i with rfl | hne
        · exact le_rfl
        exact (hm j hne).le
      by_contra hne
      exact (hm j hne).not_ge ((Optimal.mem_winners.mp hj).2 i)
    have h1 := (Optimal.award_feasible (fun j (_ : Unit) => w (update r i s) j)).2 (fun _ => ())
    have h2 : share (w (update r i s)) i ≤ 1 :=
      (Finset.single_le_sum (f := share (w (update r i s))) (fun j _ => Optimal.share_nn _ j)
        (Finset.mem_univ i)).trans h1
    simpa [share, hs'] using h2
  rw [share, ite_eq_right hw]
  exact Optimal.share_nn _ _

namespace Model
variable (M : Model I a b)

def auction (v : Rule I ℝ) : Rule I ℝ := fun r => share (M.score v r)

def OptimalAuction (v x p : Rule I ℝ) : Prop :=
  Feasible a b x ∧ M.FiniteMean p ∧ EPIC a b v x p ∧ Voluntary a b v x p ∧
  ∀ y z, Feasible a b y → M.FiniteMean z → EPIC a b v y z → Voluntary a b v y z →
    M.revenue z ≤ M.revenue p

/-- With positive conditional densities obeying iterated expectation, strictly increasing absolutely continuous own values and integrable scores, feasible ex-post truthful auctions using integrable normalized envelope charges earn exactly expected conditional virtual surplus. -/
theorem charges_revenue (hf : M.Positive) (hv : Ordered a b v)
    (hw : M.FiniteMean (M.score v)) (hx : Feasible a b x)
    (hp : M.FiniteMean (charges a v x)) (h : EPIC a b v x (charges a v x)) :
    M.revenue (charges a v x) = M.surplus v x := by
  rw [M.revenue_identity hf hv hw hx hp h]
  simp [offers_charges, price]

/-- For finitely many risk-neutral bidders with quasilinear payoffs and signals on one compact
interval, the equal lottery at the highest nonnegative conditional virtual value with
derivative-weighted envelope charges is truthful and voluntary at every profile and maximizes
expected revenue among one-item auctions with these guarantees, measurable allocations and
integrable charges if conditional densities obey iterated expectation and are positive almost
everywhere for almost every rival profile, jointly continuous values rise strictly and are
absolutely continuous in own signal, scores are measurable and integrable and winning chances
never decrease with own signal. -/
theorem optimal_of_monotone (hf : M.Positive) (hc : ∀ i, Continuous fun r => v r i) (hv : Ordered a b v)
    (hm : ∀ i, Measurable fun r => M.score v r i) (hw : M.FiniteMean (M.score v))
    (hx' : MonotoneRule a b (M.auction v)) :
    M.OptimalAuction v (M.auction v) (charges a v (M.auction v)) := by
  have hx : Feasible a b (M.auction v) := share_feasible hm
  have hd := charges_EPIC hv hx'
  have hp := charges_integrable M hc hv hx hx'
  refine ⟨hx, hp, hd, charges_voluntary hv hx hx', ?_⟩
  intro y z hy hz h hIR
  rw [M.charges_revenue hf hv hw hx hp hd]
  refine (M.revenue_bound hf hv hw hy hz h hIR).trans ?_
  apply integral_mono_ae (integrable_finsetSum _ fun i _ => M.weighted_integrable hw hy i)
    (integrable_finsetSum _ fun i _ => M.weighted_integrable hw hx i)
  filter_upwards [M.support] with r hr
  exact Optimal.share_best (M.score v r) (y r) (hy.2 r hr).1 (hy.2 r hr).2

/-- For finitely many risk-neutral bidders with quasilinear payoffs and signals on one compact
interval, the equal lottery at the highest nonnegative conditional virtual value with
derivative-weighted envelope charges is truthful and voluntary at every profile and maximizes
expected revenue among one-item auctions with these guarantees, measurable allocations and
integrable charges if conditional densities obey iterated expectation and are positive almost
everywhere for almost every rival profile, jointly continuous values rise strictly and are
absolutely continuous in own signal, scores are measurable and integrable and raising any
winner’s signal keeps their score nonnegative and strictly above all rivals’ scores. -/
theorem optimal (hf : M.Positive) (hc : ∀ i, Continuous fun r => v r i) (hv : Ordered a b v)
    (hm : ∀ i, Measurable fun r => M.score v r i) (hw : M.FiniteMean (M.score v))
    (ht : TopCrossing a b (M.score v)) :
    M.OptimalAuction v (M.auction v) (charges a v (M.auction v)) :=
  M.optimal_of_monotone hf hc hv hm hw (crossing_monotone ht)

end Model
end
end Vohra.Continuous.Signal
