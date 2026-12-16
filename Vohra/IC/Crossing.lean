module

public import Vohra.IC.Interdependent

@[expose] public section

/-! Section 4.5. We specify the tie rule because winning at a tie can
affect the incentive constraints. -/
namespace Vohra.IC.Interdependent

open Function
noncomputable section

variable {I S : Type} [LinearOrder S] [Nonempty S]

/-- For one object, a common nonempty linearly ordered signal set, losing worth zero and winning
values strictly increasing in own signal, real charges can make honesty maximize value minus
charge against truthful opponents exactly when raising only a winner’s signal never changes the
winner. -/
theorem wins_iff [DecidableEq I] {v : Marginal I S} (hv : Increasing v)
    (winner : (I → S) → I) :
    (∃ p, EPIC (utility v) (award winner) p) ↔
      ∀ i r s t, s ≤ t → winner (update r i s) = i → winner (update r i t) = i := by
  rw [epic_mono hv]
  constructor
  · intro h i r s t st a
    by_contra b
    have := h i r st
    norm_num [award, a, b] at this
  · intro h i r s t st
    by_cases a : winner (update r i s) = i
    · simp [award, a, h i r s t st a]
    · simp only [award, ite_eq_right a]
      split <;> norm_num

def priority (v : Marginal Bool S) (r : Bool → S) :=
  if v true r ≤ v false r then false else true

def Crossing (v : Marginal Bool S) :=
  ∀ r r', r false ≤ r' false → r' true ≤ r true →
    v true r ≤ v false r → v true r' ≤ v false r'

variable {v : Marginal Bool S}

omit [LinearOrder S] [Nonempty S] in
/-- For two bidders with arbitrary real winning values depending on both signals, choosing
the bidder with the higher value and favoring the first bidder at ties always selects a
highest-value bidder. -/
theorem priority_highest (v : Marginal Bool S) : Highest v (priority v) := by
  intro r j
  unfold priority
  split
  · cases j <;> first | exact le_rfl | assumption
  · rename_i h
    cases j <;> first | exact le_rfl | exact le_of_not_ge h

omit [LinearOrder S] [Nonempty S] in
@[simp] theorem priority_iff {r : Bool → S} :
    priority v r = false ↔ v true r ≤ v false r := by
  simp [priority]

/-- For two bidders with common nonempty linearly ordered signals, zero value for losing and
winning values strictly increasing in own signal, awarding one object to the higher-valued bidder
with ties to the first allows truthful ex-post prices under quasilinear utility exactly when the
first bidder’s weak lead survives any weak rise in the first signal and weak fall in the second
(corrected 4.5.2). -/
theorem crossing_iff (hv : Increasing v) :
    (∃ p, EPIC (utility v) (award (priority v)) p) ↔ Crossing v := by
  rw [wins_iff hv]
  constructor
  · intro h r r' a b c
    have x := h false r _ _ a (by simpa using c)
    apply priority_iff.mp
    by_contra k
    have y := h true r' _ _ b (by simpa [priority] using k)
    have e : update r' true (r true) = update r false (r' false) := by
      funext i
      cases i <;> simp
    rw [e, x] at y
    contradiction
  · intro h i r s t st k
    cases i
    · exact priority_iff.mpr (h _ _ (by simpa using st) (by simp) (priority_iff.mp k))
    · by_contra a
      have l : priority v (update r true t) = false := by simpa using a
      have n := h (update r true t) (update r true s) (by simp) (by simp [st])
        (priority_iff.mp l)
      rw [priority_iff.mpr n] at k
      contradiction

def PrintedCrossing (v : Marginal Bool S) :=
  ∀ r r', r false ≤ r' false → r true ≤ r' true →
    v true r < v false r → v true r' ≤ v false r'

/-- For two bidders valuing a win at their own real signal and a loss at zero, awarding one object
to the highest signal with ties to the first bidder admits charges making honesty maximize value
minus charge against a truthful rival even though moving from (1,0) to (1,2) reverses the lead
without either signal falling (4.5.2). -/
theorem printed_crossing_counterexample :
    let own : Marginal Bool ℝ := fun i r => r i
    Increasing own ∧ Highest own (priority own) ∧
    (∃ p, EPIC (utility own) (award (priority own)) p) ∧ ¬PrintedCrossing own := by
  intro own
  have hv : Increasing own := by
    intro i r s t st
    simpa [own] using st
  refine ⟨hv, priority_highest _, (crossing_iff hv).mpr ?_, ?_⟩
  · intro r r' a b c
    exact b.trans (c.trans a)
  · intro h
    have := h (fun i => if i then 0 else 1) (fun i => if i then 2 else 1)
      (by norm_num) (by norm_num) (by norm_num [own])
    norm_num [own] at this

namespace Partial

inductive Signal where
  | a | b
  deriving DecidableEq
open Signal
instance : Nonempty Signal := ⟨a⟩
instance : PartialOrder Signal where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

def worth : Marginal Bool Signal :=
  fun _ r => if r false = r true then 1 else 0

def win (r : Bool → Signal) := if r false = r true then true else false

/-- For two bidders with two incomparable signals, a win worth 1 on matches and zero otherwise and
a loss worth zero, awarding one object to the second on matches and the first otherwise is
monotone under dominance across rival signals, yet no prices make honesty maximize value minus
price against a truthful rival (4.5.1). -/
theorem partial_counterexample :
    (∀ i s t, s < t ↔ ∀ r, worth i (update r i s) < worth i (update r i t)) ∧
    (∀ i r, Monotone fun t => award win (update r i t) i) ∧
    ¬ ∃ p, EPIC (utility worth) (award win) p := by
  refine ⟨?_, ?_, ?_⟩
  · intro i s t
    constructor
    · intro h
      exact False.elim (h.ne (show s = t from h.le))
    · intro h
      have u := h (fun _ => s)
      cases i <;> cases s <;> cases t <;> norm_num [worth] at u
  · intro i r s t e
    have : s = t := e
    exact this ▸ le_rfl
  · rw [epic_value]
    intro h
    have u := h false (fun _ => a) b a (by norm_num [worth])
    norm_num [award, win] at u

end Partial

end
end Vohra.IC.Interdependent
