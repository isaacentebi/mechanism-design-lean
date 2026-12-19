module

public import Vohra.Regret.Report
public import Vohra.IC.Bayesian
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Chapters 4.2 and 4.6. A stated belief lists possible rival reports and their weights.
The bidder's own entry in each profile is ignored, even when it differs from the true type.
The same weights apply to every action available at this decision. -/

namespace Vohra.Beliefs
open Profiles Function
variable {m n k : ℕ} (M : Market m n k) (p : Charges m n)
  (i : Fin m) (t : Fin n) (states : List (ℚ × Profile m n))

/-- Weighted payoff for reporting s when the bidder's private type is t. -/
def expected (s : Fin n) : ℚ :=
  (states.map fun w =>
    let r := update w.2 i s
    w.1 * (M.value i t (M.give r) - p i r)).sum

/-- Return a best report, keeping truth on a tie. -/
def best : Fin n := Regret.selectBest (expected M p i t states) t id

/-- Nonnegative rational weights with unit total mass. -/
def IsLaw (states : List (ℚ × Profile m n)) : Prop :=
  (∀ w ∈ states, 0 ≤ w.1) ∧ (states.map Prod.fst).sum = 1

/-- Gross value of the outcome from report s in one listed state. -/
noncomputable def value (s : Fin n) (j : Fin states.length) : ℝ :=
  M.realValue i t (M.give (update (states.get j).2 i s))

/-- Charge collected from the bidder after that report in that state. -/
noncomputable def bill (s : Fin n) (j : Fin states.length) : ℝ :=
  realCharges p i (update (states.get j).2 i s)

/-- Weighted sum of real value minus charge with exactly the listed weights. -/
noncomputable def net (s : Fin n) : ℝ :=
  ∑ j : Fin states.length, (states.get j).1 *
    (value M i t states s j - bill p i states s j)

/-- In a finite private-value market, for any rational charges and list of rival reports
with rational weights, the computed payoff equals the weighted sum of real value minus
charge after replacing the bidder’s own entry by the chosen report in every state. -/
theorem expected_cast (s : Fin n) :
    (expected M p i t states s : ℝ) = net M p i t states s := by
  unfold expected net value bill Market.realValue realCharges
  conv_lhs => rw [← List.ofFn_get states]
  simp only [List.map_ofFn, Fin.sum_ofFn, comp_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub]

/-- For any finite private-value market with rational charges and any fixed rational
weights on rival reports, the selected report maximizes weighted value minus charge
and is the true type whenever honesty ties for best. -/
theorem best_spec :
    (∀ s, net M p i t states s ≤ net M p i t states (best M p i t states)) ∧
    (net M p i t states (best M p i t states) ≤ net M p i t states t →
      best M p i t states = t) := by
  simp only [← expected_cast, Rat.cast_le]
  exact (Regret.selectBest_spec (expected M p i t states) t id).2

/-- In a finite private-value market with rational bills and weighted rival reports,
the selected report is truthful exactly when truth maximizes weighted value minus bill. -/
theorem best_eq_truth_iff :
    best M p i t states = t ↔ ∀ s, net M p i t states s ≤ net M p i t states t := by
  obtain ⟨le,keep⟩ := best_spec M p i t states
  exact ⟨fun h => by rw [h] at le; exact le, fun h => keep (h _)⟩

/-- In a finite private-value market with rational bills and weighted rival reports,
the best report's computed gain over truth is zero exactly when honest reporting
weakly maximizes weighted value minus bill. -/
theorem zero_iff :
    expected M p i t states (best M p i t states) - expected M p i t states t = 0 ↔
      ∀ s, net M p i t states s ≤ net M p i t states t := by
  rw [sub_eq_zero, ← best_eq_truth_iff]
  constructor
  · intro eq
    apply (best_spec M p i t states).2
    rw [← expected_cast, eq, expected_cast]
  · intro eq
    rw [eq]

/-- With rational charges and fixed weighted rival reports in a finite private-value market,
the selected report differs from truth exactly when it strictly improves the weighted
real payoff over truth. -/
theorem profitable_iff :
    best M p i t states ≠ t ↔
      net M p i t states t < net M p i t states (best M p i t states) := by
  constructor
  · intro hn
    exact lt_of_not_ge (fun h => hn ((best_spec M p i t states).2 h))
  · intro h eq
    rw [eq] at h
    exact lt_irrefl _ h

/-- For a finite private-value market with rational bills and weighted
rival reports, the computed honest payoff is nonnegative exactly when truthful participation
beats or ties exit for zero in weighted value minus charge. -/
theorem participation_iff :
    0 ≤ expected M p i t states t ↔ 0 ≤ net M p i t states t := by
  rw [← expected_cast, Rat.cast_nonneg]

/-- For a fixed finite private-value market, rational charges and a common weighted
list of truthful rival reports for all own types, selecting truth at every type is
equivalent to the Bayesian incentive inequalities of Section 4.6. -/
theorem bayesian_iff :
    (∀ a, best M p i a states = a) ↔
      IC.Bayesian (fun j : Fin states.length => ((states.get j).1 : ℝ))
        (fun a => value M i a states) (bill p i states) := by
  simp only [best_eq_truth_iff]
  rfl

/-- With a single rival profile of weight one and rational private values and charges,
the computed payoff equals the bidder's real value minus charge with the chosen report
and that fixed profile of rivals. -/
theorem point (r : Profile m n) (s : Fin n) :
    net M p i t [(1,r)] s =
      M.realValue i t (M.give (update r i s)) - realCharges p i (update r i s) := by
  simp [← expected_cast, expected, Market.realValue, realCharges]

private theorem isLaw_point (r : Profile m n) : IsLaw [(1,r)] := by
  simp [IsLaw]

/-- With finite rational private values and charges, truth weakly dominates all reports
exactly when the checker selects truth for every bidder and type under every rational
probability law on rival reports, including every point mass. -/
theorem dominant_iff :
    IC.DSIC M.realValue M.give (realCharges p) ↔
      ∀ a x w, IsLaw w → best M p a x w = x := by
  constructor
  · intro h a x w hw
    apply (best_eq_truth_iff M p a x w).mpr
    intro s
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h a (w.get j).2 x s)
        (Rat.cast_nonneg.mpr (hw.1 _ (w.get_mem j)))
  · intro h a r x s
    simpa only [point, IC.slice, IC.table] using
      (best_eq_truth_iff M p a x [(1,r)]).mp (h a x _ (isLaw_point r)) s

/-- In a finite market with rational private values and charges, truthful participation
beats or ties exit for zero at every profile exactly when computed truthful payoffs
are nonnegative for every bidder and type under every rational law on rival reports. -/
theorem participates_iff :
    Participates M (realCharges p) ↔
      ∀ a x w, IsLaw w → 0 ≤ expected M p a x w x := by
  constructor
  · intro h a x w hw
    apply (participation_iff M p a x w).mpr
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (Rat.cast_nonneg.mpr (hw.1 _ (w.get_mem j)))
    simpa only [update_self, value, bill] using h a (update (w.get j).2 a x)
  · intro h a r
    simpa only [point, update_eq_self] using
      (participation_iff M p a (r a) [(1,r)]).mp (h a (r a) _ (isLaw_point r))

/-- In a finite market with rational private values and bills, under any rational law
on rival reports, the expected gain of every alternative report is at most the largest
single-profile gain calculated by the full market checker. -/
theorem gain_le_worst (h : IsLaw states) (s : Fin n) :
    expected M p i t states s - expected M p i t states t ≤
      Regret.profileGain M p (Regret.worstProfile M p) := by
  let G := Regret.profileGain M p (Regret.worstProfile M p)
  suffices ∀ w : List (ℚ × Profile m n), (∀ x ∈ w, 0 ≤ x.1) →
      expected M p i t w s - expected M p i t w t ≤ (w.map Prod.fst).sum * G by
    simpa [h.2, G] using this states h.1
  intro w
  induction w with
  | nil => simp [expected]
  | cons a w ih =>
    intro hw
    have le := Regret.le_worstProfile M p i (update a.2 i t) s
    simp only [payoff, update_self, update_idem] at le
    have step := mul_le_mul_of_nonneg_left le (hw a (by simp))
    have tail := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    simp only [expected, List.map_cons, List.sum_cons, add_mul] at tail ⊢
    rw [add_sub_add_comm, ← mul_sub]
    exact add_le_add step tail

/-- If the finite market checker gives a profitable lie, its gain is attained by the
best report under a point mass on those rival reports with the same rational private
values and charges. -/
theorem witness_sharp {a : Fin m} {r : Profile m n} {s : Fin n}
    (h : Regret.worstProfile M p = some (a,r,s)) :
    let w : List (ℚ × Profile m n) := [(1,r)]
    expected M p a (r a) w (best M p a (r a) w) - expected M p a (r a) w (r a)
      = Regret.profileGain M p (Regret.worstProfile M p) := by
  intro w
  apply le_antisymm (gain_le_worst M p a (r a) w (isLaw_point r) _)
  have le := (best_spec M p a (r a) w).1 s
  rw [← expected_cast, ← expected_cast, Rat.cast_le] at le
  rw [h]
  simpa only [w, expected, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, one_mul, Regret.profileGain, payoff] using
    sub_le_sub le (le_refl (expected M p a (r a) w (r a)))

section Clues
variable {S : Type} [Fintype S] (mass : S → ℝ)
  (w : S → List (ℚ × Profile m n))

/-- The expected gain from a deterministic rule mapping each clue to a report. -/
noncomputable def gain (report : S → Fin n) : ℝ :=
  ∑ z, mass z * (net M p i t (w z) (report z) - net M p i t (w z) t)

/-- With finite clues of nonnegative weight and fixed rationally weighted rival reports for
each clue in a finite private-value market, choosing the checker's best report after each
clue maximizes weighted value minus charge over all clue-dependent reporting rules. -/
theorem policy_optimal (hm : ∀ z, 0 ≤ mass z) (policy : S → Fin n) :
    gain M p i t mass w policy ≤ gain M p i t mass w (fun z => best M p i t (w z)) := by
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (sub_le_sub ((best_spec M p i t (w z)).1 _) le_rfl) (hm z)

/-- For finite clues with nonnegative weights and fixed weighted rival reports per clue
in a finite rational private-value market, no clue-dependent report beats truth precisely
when the checker keeps truth at every clue of positive weight. -/
theorem no_policy_gain_iff (hm : ∀ z, 0 ≤ mass z) :
    (∀ policy, gain M p i t mass w policy ≤ 0) ↔
      ∀ z, 0 < mass z → best M p i t (w z) = t := by
  classical
  constructor
  · intro h z hz
    apply (best_eq_truth_iff M p i t (w z)).mpr
    intro s
    have le := h (fun y => if y = z then s else t)
    rw [gain, Finset.sum_eq_single z] at le
    · simp only [ite_true] at le
      exact le_of_not_gt fun hs => (mul_pos hz (sub_pos.mpr hs)).not_ge le
    · intro y _ hne
      simp [hne]
    · simp
  · intro h f
    apply Finset.sum_nonpos
    intro z _
    rcases (hm z).eq_or_lt with hz | hz
    · simp [← hz]
    exact mul_nonpos_of_nonneg_of_nonpos hz.le
      (sub_nonpos.mpr ((best_eq_truth_iff M p i t (w z)).mp (h z hz) _))

/-- In a finite rational private-value market with fixed weighted rival reports per clue
and finite clues of nonnegative weight, even a randomized report chosen only from the
clue cannot earn more weighted payoff than the checker's best report at each clue. -/
theorem randomized_bound (hm : ∀ z, 0 ≤ mass z) (policy : S → Fin n → ℝ)
    (hp : ∀ z s, 0 ≤ policy z s) (h1 : ∀ z, ∑ s, policy z s = 1) :
    (∑ z, mass z * (∑ s, policy z s *
      (net M p i t (w z) s - net M p i t (w z) t))) ≤
      gain M p i t mass w (fun z => best M p i t (w z)) := by
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (hm z)
  calc
    _ ≤ ∑ s, policy z s *
        (net M p i t (w z) (best M p i t (w z)) - net M p i t (w z) t) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (sub_le_sub ((best_spec M p i t (w z)).1 s) le_rfl) (hp z s)
    _ = _ := by rw [← Finset.sum_mul, h1, one_mul]

end Clues

end Vohra.Beliefs
