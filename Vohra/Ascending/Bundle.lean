module

public import Vohra.Ascending.Basic
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-! Pages 103–104. In i-Bundle a bidder names just one best bundle.
A round can raise every conflicting bid at once or select one of them.
The descent argument is valid for any positive increment. -/

namespace Vohra.Ascending.Bundle
open Finset
noncomputable section

variable {I A B : Type} [Fintype B] [Nonempty B]
  {m : A → I → B} {v p q r : I → B → ℝ} {a : A} {b : I → B} {i : I} {x : B}
  {K U : Finset I} {δ : ℝ}

def rank (v p : I → B → ℝ) (i : I) : ℝ ×ₗ ℕ :=
  toLex (surplus v p i, (demand v p i).card)

theorem shrink (pq : p ≤ q) (eq : surplus v q i = surplus v p i) :
    demand v q i ⊆ demand v p i := by
  intro t ht
  have d := mem_demand.mp ht
  unfold Demands at d
  exact mem_demand.mpr (le_antisymm (net_le v p i t)
    (by linarith [show p i t ≤ q i t from pq i t]))

/-- With a finite nonempty set of bundles and real values, if no personalized price falls then
each buyer’s best net value cannot rise and, when it stays fixed, the number of bundles
attaining it cannot rise either. -/
theorem rank_anti (v : I → B → ℝ) (pq : p ≤ q) : rank v q ≤ rank v p :=
  fun i => Prod.Lex.toLex_le_toLex'.mpr
    ⟨surplus_anti v pq i, fun eq => card_le_card (shrink pq eq)⟩

/-- With real values and a finite nonempty menu, if no price falls and a previously best
bundle costs more, the buyer's best net payoff falls or stays fixed with fewer best bundles. -/
theorem rank_falls (pq : p ≤ q) (d : Demands v p i x) (lt : p i x < q i x) :
    rank v q i < rank v p i := by
  apply Prod.Lex.toLex_lt_toLex'.mpr
  refine ⟨surplus_anti v pq i, fun eq => card_lt_card ⟨shrink pq eq, fun sub => ?_⟩⟩
  have d' := mem_demand.mp (sub (mem_demand.mpr d))
  unfold Demands at d d'
  change surplus v q i = surplus v p i at eq
  linarith

variable [DecidableEq I] [DecidableEq B]

def raise (p : I → B → ℝ) (b : I → B) (K : Finset I) (δ : ℝ) (i : I) (x : B) :=
  p i x + if i ∈ K ∧ x = b i then δ else 0

omit [Fintype B] [Nonempty B] in
theorem raise_ge (p : I → B → ℝ) (b : I → B) (K : Finset I) (pos : 0 ≤ δ) :
    p ≤ raise p b K δ := by
  intro i x
  unfold raise
  split <;> simp [pos]

/-- (Lemma 5.4.7) With finitely many possible bundles, at least one available, and real values
and personalized prices, any positive increase on one chosen best bundle per selected buyer
makes each such buyer’s best value minus price fall or stay fixed with fewer tied bundles and
leaves everyone else’s choices unchanged. -/
theorem rank_decreases (pos : 0 < δ) (d : ∀ i ∈ K, Demands v p i (b i)) :
    rank v (raise p b K δ) ≤ rank v p ∧ (rank v (raise p b K δ) ≠ rank v p ↔ K.Nonempty) := by
  have le := raise_ge p b K pos.le
  refine ⟨rank_anti v le, ?_⟩
  constructor
  · intro neq
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no] at neq
    exact neq (by simp [show raise p b ∅ δ = p by funext i x; simp [raise]])
  · rintro ⟨i, hi⟩ eq
    have lt : p i (b i) < raise p b K δ i (b i) := by simp [raise, hi, pos]
    exact (rank_falls le (d i hi) lt).ne (congrFun eq i)

abbrev Mode (I : Type) := Finset I → Finset I → Prop
def Parallel : Mode I := fun U K => K = U
def Serial : Mode I := fun _ K => K.card = 1

def Selectable (mode : Mode I) :=
  ∀ U : Finset I, U.Nonempty → ∃ K, K.Nonempty ∧ K ⊆ U ∧ mode U K

omit [Fintype B] [Nonempty B] [DecidableEq I] [DecidableEq B] in
theorem parallel : Selectable (Parallel (I := I)) :=
  fun U ne => ⟨U, ne, Subset.refl U, rfl⟩

omit [Fintype B] [Nonempty B] [DecidableEq I] [DecidableEq B] in
theorem serial : Selectable (Serial (I := I)) := by
  intro U ne
  obtain ⟨i, hi⟩ := ne
  exact ⟨{i}, singleton_nonempty _, singleton_subset_iff.mpr hi, card_singleton _⟩

variable [Fintype I] [Fintype A] [Nonempty A] {mode : Mode I}

structure Round (m : A → I → B) (v p : I → B → ℝ) (a : A) (b : I → B) : Prop where
  seller : Supplies m p a
  buyers : ∀ i, Demands v p i (b i)

def conflicts (m : A → I → B) (v p : I → B → ℝ) (a : A) (b : I → B) :=
  (active v p).filter (fun i => m a i ≠ b i)

omit [Fintype A] [Nonempty A] [DecidableEq I] in
@[simp] theorem mem_conflicts :
    i ∈ conflicts m v p a b ↔ i ∈ active v p ∧ m a i ≠ b i := mem_filter

def Halt (m : A → I → B) (v p : I → B → ℝ) (a : A) :=
  ∃ b, Round m v p a b ∧ ∀ i ∈ active v p, m a i = b i

structure Move (m : A → I → B) (v : I → B → ℝ) (mode : Mode I)
    (p : I → B → ℝ) (a : A) (b : I → B) (K : Finset I) (δ : ℝ) : Prop
    extends Round m v p a b where
  positive : 0 < δ
  nonempty : K.Nonempty
  chosen : K ⊆ conflicts m v p a b
  policy : mode (conflicts m v p a b) K

def Step (m : A → I → B) (v : I → B → ℝ) (mode : Mode I)
    (p q : I → B → ℝ) (δ : ℝ) :=
  ∃ a b K, Move m v mode p a b K δ ∧ q = raise p b K δ

omit [DecidableEq B] [DecidableEq I] in
theorem round_exists (m : A → I → B) (v p : I → B → ℝ) : ∃ a b, Round m v p a b := by
  obtain ⟨a, ha⟩ := supply_exists m p
  choose b hb using demand_exists v p
  exact ⟨a, b, ha, hb⟩

omit [DecidableEq I] in
theorem Round.continue (h : Round m v p a b) (sel : Selectable mode) (pos : 0 < δ) :
    Halt m v p a ∨ ∃ K, Move m v mode p a b K δ := by
  by_cases done : ∀ i ∈ active v p, m a i = b i
  · exact .inl ⟨b, h, done⟩
  push Not at done
  obtain ⟨i, hi, miss⟩ := done
  obtain ⟨K, ne, sub, ok⟩ := sel (conflicts m v p a b) ⟨i, mem_conflicts.mpr ⟨hi, miss⟩⟩
  exact .inr ⟨K, h, pos, ne, sub, ok⟩

theorem Step.mono (h : Step m v mode p q δ) : p ≤ q := by
  obtain ⟨a, b, K, move, rfl⟩ := h
  exact raise_ge _ _ _ move.positive.le

/-- With finitely many buyers and bundles, a finite nonempty assignment set and real values and
personalized prices, if the seller maximizes receipts and each buyer bids for one best bundle by
value minus price, a positive raise on any nonempty subset of unmatched bids with positive
surplus lowers each selected buyer’s surplus or leaves fewer ties at the same surplus. -/
theorem Step.rank (h : Step m v mode p q δ) : Bundle.rank v q < Bundle.rank v p := by
  obtain ⟨a, b, K, move, rfl⟩ := h
  have both := rank_decreases (K := K) move.positive (fun i _ => move.buyers i)
  exact both.1.lt_of_ne (both.2.mpr move.nonempty)

/-- The predicate on increments can fix the price unit or allow
different positive raises at different times. -/
inductive Trace (m : A → I → B) (v : I → B → ℝ) (mode : Mode I)
    (allowed : ℝ → Prop) (start : I → B → ℝ) : ℕ → (I → B → ℝ) → Prop
  | refl : Trace m v mode allowed start 0 start
  | step {n p q δ} : Trace m v mode allowed start n p → Step m v mode p q δ →
      allowed δ → Trace m v mode allowed start (n+1) q

variable {allowed : ℝ → Prop} {n t : ℕ}

theorem Trace.trans (h : Trace m v mode allowed p n q) (j : Trace m v mode allowed q t r) :
    Trace m v mode allowed p (n+t) r := by
  induction j with
  | refl => exact h
  | step _ u ok ih => exact ih.step u ok

theorem Trace.mono (h : Trace m v mode allowed p n q) : p ≤ q := by
  induction h with
  | refl => exact le_rfl
  | step _ u _ ih => exact ih.trans u.mono

/-- (Lemma 5.4.8) In a finite bundle market with at least one assignment and real values and
personalized prices, if the seller maximizes receipts, each buyer bids for one best bundle by
value minus price and each round raises only a nonempty subset of unmatched bids with positive
surplus by a positive amount, over any nonempty run at least one buyer loses surplus or keeps it
with fewer ties and nobody improves by that comparison. -/
theorem Trace.rank (h : Trace m v mode allowed p n q) (pos : 0 < n) :
    Bundle.rank v q < Bundle.rank v p := by
  cases h with
  | refl => exact (lt_irrefl _ pos).elim
  | step prev u _ => exact u.rank.trans_le (rank_anti _ prev.mono)

end
end Vohra.Ascending.Bundle
