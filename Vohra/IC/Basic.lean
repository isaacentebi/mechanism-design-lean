module

public import Vohra.Network.Flow
public import Mathlib.Logic.Function.Basic

@[expose] public section

/-! Chapter 4. Each row is a true type, each column a report. A positive payment
is a charge. An arc goes from the report to the true type, as on page 40. -/

namespace Vohra.IC
open Network Quiver
attribute [local instance] Network.complete
variable {T A I R : Type}

abbrev Table (T R : Type) := T → T → R

def table (v : T → A → R) (g : T → A) : Table T R := fun t s => v t (g s)

def arc [Sub R] (U : Table T R) (s t : T) := U t t - U t s

def gain [Sub R] (U : Table T R) (p : T → R) (t s : T) :=
  (U t s - p s) - (U t t - p t)

def Honest [Sub R] [LE R] (U : Table T R) (p : T → R) : Prop :=
  ∀ t s, U t s - p s ≤ U t t - p t

def IR [Sub R] [Zero R] [LE R] (U : Table T R) (p : T → R) : Prop :=
  ∀ t, 0 ≤ U t t - p t

def Implementable (U : Table T ℝ) : Prop := ∃ p, Honest U p

/-- §4.4 uses utility differences, summing over the same outcome at two successive types. -/
def CyclicallyMonotone (U : Table T ℝ) : Prop :=
  NoNegative (fun s t => U t t - U s t)

variable {U : Table T ℝ} {p : T → ℝ}

theorem honest_iff : Honest U p ↔ Potential (arc U) p := by
  constructor
  · intro h i j _
    unfold arc
    linarith [h j i]
  · intro h t s
    have := h (show s ⟶ t from ())
    unfold arc at this
    linarith

/-- For one agent with any private types and other reports fixed, some real charges make honesty
maximize value minus charge exactly when the gross losses from lying sum to at least zero around
every finite cycle of types (4.2.1). -/
theorem rochet (U : Table T ℝ) : Implementable U ↔ NoNegative (arc U) := by
  unfold Implementable
  simp_rw [honest_iff]
  exact feasible_iff (connected_complete T)

/-- For one agent with any private types and other reports fixed, real charges can make honesty
maximize value minus charge exactly when passing each outcome to the preceding type in any finite
cycle never increases total value (§4.4). -/
theorem cyclic_iff (U : Table T ℝ) : Implementable U ↔ CyclicallyMonotone U := by
  rw [CyclicallyMonotone, ← feasible_iff (connected_complete T)]
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨fun t => U t t - p t, ?_⟩
    intro s t _
    linarith [hp s t]
  · rintro ⟨u,hu⟩
    refine ⟨fun t => U t t - u t, ?_⟩
    intro t s
    linarith [hu (show t ⟶ s from ())]

theorem cycle_gain_aux (U : Table T ℝ) (p : T → ℝ) {a b : T} (r : Route a b) :
    cost (fun s t => gain U p t s) r = p b - p a - cost (arc U) r := by
  induction r with
  | nil => simp
  | cons r e ih =>
    rw [cost_cons, cost_cons, ih]
    unfold gain arc
    ring

/-- On a finite cycle of reports, with private real values and quasilinear payoffs, the sum of the gains from those lies equals minus the cycle cost for every payment schedule. -/
theorem cycle_gain (U : Table T ℝ) (p : T → ℝ) {i : T} (r : Route i i) :
    cost (fun s t => gain U p t s) r = -cost (arc U) r := by
  simp [cycle_gain_aux]

/-- With private real values and quasilinear payoffs, a negative cycle forces at least one strictly profitable lie for every fixed payment schedule. -/
theorem profitable {i : T} {r : Route i i} (hn : cost (arc U) r < 0) (p : T → ℝ) :
    ∃ t s, 0 < gain U p t s := by
  by_contra! h
  have hp : Honest U p := fun t s => sub_nonpos.mp (h t s)
  exact (not_lt.mpr ((rochet U).mp ⟨p,hp⟩ i r)) hn

theorem Honest.two_cycle (h : Honest U p) (s t : T) :
    U t s + U s t ≤ U s s + U t t := by linarith [h s t, h t s]

/-- With other reports fixed and private values determined by type and outcome, if honesty
maximizes value minus charge then reports giving the same outcome pay the same price (4.2.3). -/
theorem taxation {v : T → A → ℝ} {g : T → A} (h : Honest (table v g) p)
    {s t : T} (he : g s = g t) : p s = p t := by
  have a := h s t
  have b := h t s
  simp only [table, he] at a b
  linarith

/-- On a nonempty finite set of private types, if honesty maximizes value minus charge, shifting
all charges by one common amount can preserve honesty and bring the lowest truthful payoff to
zero. -/
theorem normalize_IR [Fintype T] [Nonempty T] (h : Honest U p) :
    ∃ c : ℝ, Honest U (fun t => p t + c) ∧ IR U (fun t => p t + c) ∧
      ∃ s, U s s - (p s + c) = 0 := by
  obtain ⟨s,_,hs⟩ := Finset.exists_min_image Finset.univ (fun t => U t t - p t)
    Finset.univ_nonempty
  refine ⟨U s s - p s, fun t r => ?_, fun t => ?_, s, by ring⟩
  · linarith [h t r]
  · linarith [hs t (Finset.mem_univ _)]

section Profiles
variable [DecidableEq I]

def slice (v : I → T → A → ℝ) (g : (I → T) → A) (i : I) (r : I → T) : Table T ℝ :=
  table (v i) (fun s => g (Function.update r i s))

def DSIC (v : I → T → A → ℝ) (g : (I → T) → A) (P : I → (I → T) → ℝ) : Prop :=
  ∀ i r, Honest (slice v g i r) (fun s => P i (Function.update r i s))

/-- For any number of agents sharing a nonempty type space and earning private value minus charge,
real charges based on all reports can make honesty dominant exactly when each agent’s gross losses
from lying sum to at least zero around every finite cycle of own types with others’ reports fixed
(4.2.1). -/
theorem dominant_iff [Nonempty T] (v : I → T → A → ℝ) (g : (I → T) → A) :
    (∃ P, DSIC v g P) ↔ ∀ i r, NoNegative (arc (slice v g i r)) := by
  constructor
  · rintro ⟨P,hP⟩ i r
    exact (rochet _).mp ⟨_, hP i r⟩
  · intro h
    have hi : ∀ i r, ∃ p, Honest (slice v g i r) p := fun i r => (rochet _).mpr (h i r)
    choose q hq using hi
    let a := Classical.choice (inferInstance : Nonempty T)
    refine ⟨fun i r => q i (Function.update r i a) (r i), ?_⟩
    intro i r t s
    simpa [slice, table] using hq i (Function.update r i a) t s

end Profiles
end Vohra.IC
