module

public import Vohra.Continuous.Interdependent
public import Vohra.Continuous.Examples

@[expose] public section

/-! Section 6.2.7, p. 135.  Check crossing from primitives when
each independent uniform signal also enters every other buyer's value. -/

namespace Vohra.Continuous
open MeasureTheory Set Function
open Vohra.Optimal (Rule offers)
noncomputable section

/-- On a compact type interval a nonincreasing ratio of survival probability to density makes the linear private virtual value strictly increasing. -/
theorem Law.hazard_regular {a b : ℝ} (F : Law a b)
    (h : AntitoneOn (fun t => (1 - F.cdf t) / F.pdf t) (Icc a b)) :
    StrictMonoOn F.virtual (Icc a b) := by
  intro s hs t ht hst
  unfold Law.virtual
  have he := h hs ht hst.le
  dsimp only at he
  linarith

namespace Signal.Linear

variable {I : Type} [Fintype I] [DecidableEq I]

def model (I : Type) [Fintype I] [DecidableEq I] := independent (fun _ : I => uniform)

def value (α : ℝ) : Rule I ℝ := fun r i => r i + α * ((∑ j, r j) - r i)

omit [DecidableEq I] in
theorem value_continuous (α : ℝ) (i : I) : Continuous fun r => value α r i := by
  unfold value
  fun_prop

theorem own (α : ℝ) (i : I) (r : I → ℝ) :
    offers (value α) i r = fun t => t + α * ∑ j ∈ Finset.univ \ {i}, r j := by
  funext t
  rw [offers, value, update_self, Finset.sum_update_of_mem (Finset.mem_univ _)]
  ring

theorem ordered (α : ℝ) : Ordered 0 1 (value (I := I) α) := by
  intro i r _
  rw [own]
  constructor
  · have hid : LipschitzWith 1 (fun t : ℝ => t) := by
      intro s t
      simp
    exact (hid.add (LipschitzWith.const _)).lipschitzOnWith.absolutelyContinuousOnInterval
  intro s _ t _ hst
  exact add_lt_add_left hst _

/-- With independent unit uniforms and value equal to own signal plus a common coefficient times the other signals' sum, each conditional virtual value is twice own signal minus one plus the same term from the others. -/
theorem score_eq (α : ℝ) (r : I → ℝ) (i : I) :
    (model I).score (value α) r i = 2 * r i - 1 + α * ((∑ j, r j) - r i) := by
  change virtual uniform (offers (value α) i r) (r i) = _
  rw [virtual, show offers (value α) i r (r i) = value α r i by simp [offers], own,
    ((hasDerivAt_id' (r i)).add_const _).deriv, mul_one]
  have h := uniform_virtual (r i)
  unfold Law.virtual at h
  unfold value
  linarith

theorem score_continuous (α : ℝ) (i : I) :
    Continuous fun r => (model I).score (value α) r i := by
  simp_rw [score_eq]
  fun_prop

/-- For independent unit uniforms with own signal plus a common coefficient times the sum of other signals, any coefficient below two makes the conditional scores satisfy top crossing including the seller's reserve. -/
theorem crossing {α : ℝ} (hα : α < 2) :
    TopCrossing 0 1 ((model I).score (value α)) := by
  intro i r _ s _ t _ hst hw
  obtain ⟨hn,hm⟩ := Optimal.mem_winners.mp hw
  constructor
  · simp only [score_eq, update_self, Finset.sum_update_of_mem (Finset.mem_univ i)] at hn ⊢
    linarith
  intro j hj
  specialize hm j
  simp only [score_eq, update_self, update_of_ne hj,
    Finset.sum_update_of_mem (Finset.mem_univ i)] at hm ⊢
  linarith [mul_pos (sub_pos.mpr hα) (sub_pos.mpr hst)]

private theorem tie_monotone :
    MonotoneRule 0 1 ((model I).auction (value 2)) := by
  have he : (model I).score (value 2) = fun r _ => 2 * (∑ j, r j) - 1 := by
    funext r i
    rw [score_eq]
    ring
  have hw {c : ℝ} (hc : 0 ≤ c) :
      Optimal.winners (fun _ : I => c) = Finset.univ := by
    ext j
    simp [Optimal.mem_winners, hc]
  intro i r _ s _ t _ hst
  simp only [Optimal.offers, Model.auction, he, Finset.sum_update_of_mem (Finset.mem_univ i)]
  by_cases hn : 0 ≤ 2 * (s + ∑ j ∈ Finset.univ \ {i}, r j) - 1
  · have hn' : 0 ≤ 2 * (t + ∑ j ∈ Finset.univ \ {i}, r j) - 1 := by linarith
    simp only [Optimal.share, hw hn, hw hn', le_refl]
  have hl : i ∉ Optimal.winners (fun _ : I => 2 * (s + ∑ j ∈ Finset.univ \ {i}, r j) - 1) :=
    fun h => hn (Optimal.mem_winners.mp h).1
  rw [Optimal.share, ite_eq_right hl]
  exact Optimal.share_nn _ _

/-- For finitely many risk-neutral bidders with quasilinear payoffs, independent uniform signals
on [0,1] and values equal to each bidder’s own signal plus a common factor c ≤ 2 times the sum
of rivals’ signals, an equal lottery at the highest nonnegative conditional virtual value with
normalized envelope charges makes honesty optimal and payoffs nonnegative at every profile and
maximizes expected revenue among one-item auctions with these guarantees, measurable allocations
and integrable charges. -/
theorem optimal {α : ℝ} (hα : α ≤ 2) :
    (model I).OptimalAuction (value α) ((model I).auction (value α))
      (charges 0 (value α) ((model I).auction (value α))) := by
  have hm : MonotoneRule 0 1 ((model I).auction (value α)) := by
    rcases hα.eq_or_lt with rfl | h
    · exact tie_monotone
    exact crossing_monotone (crossing h)
  refine (model I).optimal_of_monotone ?_ (value_continuous α) (ordered α)
    (fun i => (score_continuous α i).measurable) ?_ hm
  · intro i
    exact Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ _ => zero_lt_one
  intro i
  have hk : IsCompact (univ.pi fun _ : I => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (score_continuous α i).continuousOn
  exact .of_bound (score_continuous α i).measurable.aestronglyMeasurable C
    ((model I).support.mono fun r hr => hC r (mem_univ_pi.mpr hr))

/-- For two risk-neutral bidders with quasilinear payoffs, independent uniform signals on [0,1]
and values equal to each bidder’s own signal plus a common factor c > 2 times the other signal,
raising a report from 0 to 1 against ½ loses the item under equal sharing at the highest
nonnegative conditional virtual value, so no payments make honesty optimal at every profile. -/
theorem crossing_failure {α : ℝ} (hα : 2 < α) :
    ¬ ∃ p, EPIC 0 1 (value α) ((model Bool).auction (value α)) p := by
  let r : Bool → ℝ := fun _ => 1 / 2
  have hr : InBox 0 1 r := fun _ => by norm_num [r]
  let w := fun t => (model Bool).score (value α) (update r true t)
  have he (t : ℝ) : w t true = 2 * t - 1 + α / 2 := by
    simp [w, score_eq, r]
    ring
  have hf (t : ℝ) : w t false = α * t := by
    simp [w, score_eq, r]
  have h0 : Optimal.winners (w 0) = {true} := by
    ext j
    rw [Optimal.mem_winners, Finset.mem_singleton]
    cases j
    · simp only [Bool.false_eq_true, iff_false]
      exact fun h => by linarith [h.2 true, he 0, hf 0]
    simp only [iff_true]
    refine ⟨by linarith [he 0], ?_⟩
    intro k
    cases k <;> linarith [he 0, hf 0]
  have h1 : true ∉ Optimal.winners (w 1) := by
    rw [Optimal.mem_winners]
    intro h
    linarith [h.2 false, he 1, hf 1]
  rintro ⟨p,hp⟩
  have h := (hp true r hr).monotone ((ordered α true r hr).2)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  change Optimal.share (w 0) true ≤ Optimal.share (w 1) true at h
  norm_num [Optimal.share, h0, h1] at h

/-- For two risk-neutral bidders with quasilinear payoffs, independent uniform signals on [0,1]
and values equal to each bidder’s own signal plus a common factor c times the other signal, the
equal lottery at the highest nonnegative conditional virtual value with normalized envelope
charges is truthful and voluntary at every profile and maximizes expected revenue among one-item
auctions with these guarantees, measurable allocations and integrable charges exactly when c ≤
2. -/
theorem optimal_iff (α : ℝ) :
    (model Bool).OptimalAuction (value α) ((model Bool).auction (value α))
      (charges 0 (value α) ((model Bool).auction (value α))) ↔ α ≤ 2 := by
  refine ⟨fun h => ?_, optimal⟩
  exact le_of_not_gt fun hα => crossing_failure hα ⟨_, h.2.2.1⟩

end Signal.Linear
end
end Vohra.Continuous
