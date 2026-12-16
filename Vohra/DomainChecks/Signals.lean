module

public import Vohra.IC.Crossing
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Page 76. The order of quantifiers in uniform ordering matters.
The examples on the unit square have strict dependence on both signals.
Bidder one is false and bidder two is true. -/

namespace Vohra.DomainChecks.Signals
open IC IC.Interdependent Function Set
noncomputable section

/-- For any number of quasilinear agents with a common nonempty partially ordered signal set and
values linear in own quantity, if strict signal and marginal value rankings agree for each agent at
each fixed profile of other signals, real charges make truth optimal ex post exactly when each
agent’s quantity never falls as their own signal rises with all others fixed. -/
theorem pointwise_order {I S : Type} [DecidableEq I] [PartialOrder S] [Nonempty S]
    (v : Marginal I S) (q : (I → S) → I → ℝ)
    (h : ∀ i r s t, s < t ↔ v i (update r i s) < v i (update r i t)) :
    (∃ p, EPIC (utility v) q p) ↔ ∀ i r, Monotone fun t => q (update r i t) i := by
  rw [epic_value]
  constructor
  · intro order i r s t st
    rcases st.eq_or_lt with rfl | lt
    · exact le_rfl
    · exact order i r _ _ ((h i r s t).mp lt)
  · intro order i r s t st
    exact order i r ((h i r s t).mpr st).le

abbrev S := ↥(Icc (0 : ℝ) 1)
def z : S := ⟨0, le_rfl, zero_le_one⟩
def m : S := ⟨1/2, by norm_num, by norm_num⟩
def o : S := ⟨1, zero_le_one, le_rfl⟩
local instance : Nonempty S := ⟨z⟩
def bids (s t : S) (i : Bool) : S := if i then t else s

def allIncreasing {I : Type} [DecidableEq I] (v : Marginal I S) :=
  ∀ i j r, StrictMono fun t => v i (update r j t)

/-- For unit-interval signals, strict increase in every signal implies both
uniform-order formulations and in particular strict own-value monotonicity. -/
theorem ordered {I : Type} [DecidableEq I] {v : Marginal I S} (h : allIncreasing v) :
    Increasing v ∧ (∀ i r s t, s < t ↔ v i (update r i s) < v i (update r i t)) ∧
    (∀ i s t, s < t ↔ ∀ r, v i (update r i s) < v i (update r i t)) := by
  refine ⟨fun i r => h i i r, fun i r s t => (h i i r).lt_iff_lt.symm, ?_⟩
  intro i s t
  exact ⟨fun st r => h i i r st,fun a => (h i i (fun _ => z)).lt_iff_lt.mp (a _)⟩

def inter : Marginal Bool S := fun i r => (r i).val + (r false).val + (r true).val

/-- For two quasilinear bidders with signals s and t in [0,1], winning values 2s + t and s + 2t and
losing value zero, giving one object to the higher-valued bidder with ties going to bidder one
admits ex-post truthful prices even though bidder one’s strict lead can reverse when neither signal
falls. -/
theorem crossing_not_necessary :
    (∀ i r, 0 ≤ inter i r) ∧ allIncreasing inter ∧ Highest inter (priority inter) ∧
    (∃ p, EPIC (utility inter) (award (priority inter)) p) ∧ ¬ PrintedCrossing inter := by
  have inc : allIncreasing inter := by
    intro i j r s t st
    have le : s.val < t.val := st
    cases i <;> cases j <;> simp [inter,st] <;> linarith
  refine ⟨fun i r => add_nonneg (add_nonneg (r i).property.1 (r false).property.1)
    (r true).property.1, inc, priority_highest _, (crossing_iff (ordered inc).1).mpr ?_, ?_⟩
  · intro r r' h k w
    have a : (r false).val ≤ (r' false).val := h
    have b : (r' true).val ≤ (r true).val := k
    unfold inter at *
    linarith
  · intro h
    have ho : z ≤ o := show (0 : ℝ) ≤ 1 from zero_le_one
    have a := h (bids m z) (bids m o) le_rfl ho (by norm_num [inter, bids, m, z])
    norm_num [inter, bids, m, o] at a

def lead (c : ℝ) : Marginal Bool S := fun i r =>
  if i then c + (r false).val + (r true).val else (r false).val + 2 * (r true).val

/-- For nonnegative c both values are nonnegative and strictly increase in
both signals, with bidder two's lead equal to c less their own signal. -/
theorem lead_values {c : ℝ} (hc : 0 ≤ c) :
    (∀ i r, 0 ≤ lead c i r) ∧ allIncreasing (lead c) ∧
    (∀ r, lead c true r - lead c false r = c - (r true).val) := by
  refine ⟨?_,?_,?_⟩
  · intro i r
    cases i <;> simp [lead] <;> linarith [(r false).property.1,(r true).property.1]
  · intro i j r s t st
    cases i <;> cases j <;> simp [lead,st]
  · intro r
    simp [lead]
    ring

/-- For two quasilinear bidders with signals s and t in [0,1], winning values s + 2t and 1/2 + s + t
and losing value zero, bidder one’s strict lead never reverses when neither signal falls, yet no
real charges make awarding one object to a highest-valued bidder truthful ex post under any tie
rule. -/
theorem crossing_not_sufficient :
    (∀ i r, 0 ≤ lead (1/2) i r) ∧ allIncreasing (lead (1/2)) ∧
    PrintedCrossing (lead (1/2)) ∧
    lead (1/2) false (bids z z) < lead (1/2) true (bids z z) ∧
    lead (1/2) true (bids z o) < lead (1/2) false (bids z o) ∧
    ∀ winner, Highest (lead (1/2)) winner →
      ¬ ∃ p, EPIC (utility (lead (1/2))) (award winner) p := by
  obtain ⟨hn,hi,hgap⟩ := lead_values (c := 1/2) (by norm_num)
  have low : lead (1/2) false (bids z z) < lead (1/2) true (bids z z) := by
    norm_num [lead,bids,z]
  have high : lead (1/2) true (bids z o) < lead (1/2) false (bids z o) := by
    norm_num [lead,bids,z,o]
  refine ⟨hn,hi,?_,low,high,?_⟩
  · intro r r' _ h hw
    have h' : (r true).val ≤ (r' true).val := h
    linarith [hgap r,hgap r']
  · intro winner hw h
    have w0 : winner (bids z z) = true := by
      have hh := hw (bids z z) true
      cases he : winner (bids z z) with
      | false => rw [he] at hh; exact (low.not_ge hh).elim
      | true => rfl
    have he (t : S) : update (bids z z) true t = bids z t := by
      funext i
      cases i <;> simp [bids]
    have w1 := (wins_iff (ordered hi).1 winner).mp h true (bids z z) z o
      (show (0 : ℝ) ≤ 1 from zero_le_one) (by rw [he]; exact w0)
    have hh := hw (bids z o) false
    rw [he] at w1
    rw [w1] at hh
    exact high.not_ge hh

def weakTop {I : Type} [DecidableEq I] (v : Marginal I S) :=
  ∀ i r s t, s < t → (∀ j, v j (update r i s) ≤ v i (update r i s)) →
    ∀ j, v j (update r i t) ≤ v i (update r i t)

/-- For two quasilinear bidders with signals s and t in [0,1], winning values s + 2t and 1 + s + t
and losing value zero, raising a weak leader’s own signal always preserves a weak lead, yet awarding
one object to the higher-valued bidder with ties going to bidder one admits no ex-post truthful
prices. -/
theorem weak_tie_example :
    (∀ i r, 0 ≤ lead 1 i r) ∧ allIncreasing (lead 1) ∧ Highest (lead 1) (priority (lead 1)) ∧
    weakTop (lead 1) ∧ ¬ TopCrossing (lead 1) ∧
    ¬ ∃ p, EPIC (utility (lead 1)) (award (priority (lead 1))) p := by
  obtain ⟨hn,hi,_⟩ := lead_values (c := 1) zero_le_one
  have bad : ¬ ∃ p, EPIC (utility (lead 1)) (award (priority (lead 1))) p := by
    rw [crossing_iff (ordered hi).1]
    intro h
    have ho : z ≤ o := show (0 : ℝ) ≤ 1 from zero_le_one
    have a := h (bids z o) (bids z z) le_rfl ho (by norm_num [lead,bids,o,z])
    norm_num [lead,bids,z] at a
  refine ⟨hn,hi,priority_highest _,?_,fun h => bad
    (top_crossing (ordered hi).1 h (priority_highest _)),bad⟩
  intro i r s t _ win j
  have h := win j
  cases i <;> cases j <;> simp [lead] at h ⊢ <;> linarith [t.property.2]

end
end Vohra.DomainChecks.Signals
