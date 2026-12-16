module

public import Vohra.IC.Ordered
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-! Section 4.5. The true value may depend on all signals. The other
agents report their true signals in each ex-post comparison. -/

namespace Vohra.IC.Interdependent
open Function Network
attribute [local instance] Network.complete
noncomputable section

variable {I S A : Type}

private theorem ordered_key {B : Type} [LinearOrder B] (v q : S → ℝ)
    (key : S → B) (inject : Injective key)
    (h : ∀ a b, key a ≤ key b → v a ≤ v b ∧ q a ≤ q b) :
    Implementable (fun t r => v t * q r) := by
  let : LinearOrder S := LinearOrder.lift' key inject
  have monotone (a b : S) (le : a ≤ b) := h a b le
  apply ordered_bounds_implement
  · intro a b
    rcases le_total a b with k | k
    · obtain ⟨a', b'⟩ := monotone _ _ k
      linarith [mul_nonneg (sub_nonneg.mpr a') (sub_nonneg.mpr b')]
    · obtain ⟨a', b'⟩ := monotone _ _ k
      linarith [mul_nonneg (sub_nonneg.mpr a') (sub_nonneg.mpr b')]
  · intro a b c ab bc
    obtain ⟨l, m⟩ := monotone _ _ ab
    obtain ⟨n, o⟩ := monotone _ _ bc
    unfold arc
    constructor <;> linarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr o),
      mul_nonneg (sub_nonneg.mpr n) (sub_nonneg.mpr m)]

/-- For marginal value times quantity, a private real value need not
identify a unique signal. Quantities may vary arbitrarily at equal values. -/
theorem marginal_iff (v q : S → ℝ) :
    Implementable (fun t r => v t * q r) ↔ ∀ s t, v s < v t → q s ≤ q t := by
  classical
  constructor
  · rintro ⟨p, hp⟩ s t e
    by_contra! k
    have := hp.two_cycle s t
    linarith [mul_pos (sub_pos.mpr e) (sub_pos.mpr k)]
  intro h
  let : LinearOrder S := linearOrderOfSTO WellOrderingRel
  let key (s : S) := toLex (v s, toLex (q s, s))
  have inject : Injective key := fun _ _ e =>
    congrArg (fun z => (ofLex (ofLex z).2).2) e
  apply ordered_key v q key inject
  intro a b le
  simp only [key, Prod.Lex.toLex_le_toLex] at le
  rcases le with lt | ⟨e, lt | ⟨f, _⟩⟩
  · exact ⟨lt.le, h _ _ lt⟩
  · exact ⟨e.le, lt.le⟩
  · exact ⟨e.le, f.le⟩

variable [DecidableEq I]

def conditional (v : I → (I → S) → A → ℝ) (g : (I → S) → A)
    (i : I) (r : I → S) (t s : S) := v i (update r i t) (g (update r i s))

def EPIC (v : I → (I → S) → A → ℝ) (g : (I → S) → A)
    (p : I → (I → S) → ℝ) : Prop :=
  ∀ i r, Honest (conditional v g i r) (fun s => p i (update r i s))

theorem epic_iff [Nonempty S] (v : I → (I → S) → A → ℝ) (g : (I → S) → A) :
    (∃ p, EPIC v g p) ↔ ∀ i r, Implementable (conditional v g i r) := by
  constructor
  · exact fun ⟨p, hp⟩ i r => ⟨_, hp i r⟩
  · intro h
    choose p hp using h
    let x := Classical.choice (inferInstance : Nonempty S)
    refine ⟨fun i r => p i (update r i x) (r i), ?_⟩
    intro i r t s
    simpa [conditional] using hp i (update r i x) t s

/-- With interdependent values, any nonempty common signal set and
quasilinear utility, ex-post truthful charges exist exactly when every
agent's graph at every fixed profile of other true signals has no negative cycle. -/
theorem epic_cycles [Nonempty S] (v : I → (I → S) → A → ℝ) (g : (I → S) → A) :
    (∃ p, EPIC v g p) ↔ ∀ i r, NoNegative (arc (conditional v g i r)) := by
  simp only [epic_iff, rochet]

abbrev Marginal (I S : Type) := I → (I → S) → ℝ

def utility (v : Marginal I S) (i : I) (r : I → S) (x : I → ℝ) := v i r * x i

def ByValue (v : Marginal I S) (q : (I → S) → I → ℝ) :=
  ∀ i r s t, v i (update r i s) < v i (update r i t) →
    q (update r i s) i ≤ q (update r i t) i

/-- With quasilinear utility and value linear in own quantity, ex-post
truthful charges exist exactly when quantity never falls as the agent's
marginal value strictly rises at fixed other signals. -/
theorem epic_value [Nonempty S] (v : Marginal I S) (q : (I → S) → I → ℝ) :
    (∃ p, EPIC (utility v) q p) ↔ ByValue v q := by
  rw [epic_iff]
  exact forall_congr' fun i => forall_congr' fun r =>
    marginal_iff (fun t => v i (update r i t)) (fun s => q (update r i s) i)

variable [LinearOrder S] [Nonempty S] {v : Marginal I S}

def Increasing (v : Marginal I S) :=
  ∀ i r, StrictMono fun t => v i (update r i t)

/-- Theorem 4.5.1 on an ordered signal line. For strictly increasing own
marginal values at each fixed profile of others, ex-post truthful charges
exist exactly when the quantity rule is nondecreasing in each own signal. -/
theorem epic_mono (hv : Increasing v) (q : (I → S) → I → ℝ) :
    (∃ p, EPIC (utility v) q p) ↔ ∀ i r, Monotone (fun t => q (update r i t) i) := by
  rw [epic_value]
  constructor
  · intro h i r s t st
    rcases st.eq_or_lt with rfl | k
    · exact le_rfl
    · exact h i r s t (hv i r k)
  · exact fun h i r s t k => h i r ((hv i r).lt_iff_lt.mp k).le

def award (winner : (I → S) → I) (r : I → S) (i : I) : ℝ := if winner r = i then 1 else 0

def Highest (v : Marginal I S) (winner : (I → S) → I) :=
  ∀ r j, v j r ≤ v (winner r) r

def TopCrossing (v : Marginal I S) :=
  ∀ i r s t, s < t → (∀ j, v j (update r i s) ≤ v i (update r i s)) →
    ∀ j, j ≠ i → v j (update r i t) < v i (update r i t)

/-- For one object and strictly increasing own marginal values on a signal
line, an efficient rule is ex-post implementable if every weakly top
bidder becomes strictly top after raising its own signal, with arbitrary ties. -/
theorem top_crossing (hv : Increasing v) (hc : TopCrossing v)
    {winner : (I → S) → I} (high : Highest v winner) :
    ∃ p, EPIC (utility v) (award winner) p := by
  apply (epic_mono hv _).mpr
  intro i r s t st
  rcases st.eq_or_lt with rfl | k
  · exact le_rfl
  by_cases a : winner (update r i s) = i
  · have win : winner (update r i t) = i := by
      by_contra b
      have top (j : I) : v j (update r i s) ≤ v i (update r i s) := by
        simpa [a] using high (update r i s) j
      exact (hc i r s t k top _ b).not_ge (high _ i)
    simp [award, a, win]
  · simp only [award, ite_eq_right a]
    split <;> norm_num

end
end Vohra.IC.Interdependent
