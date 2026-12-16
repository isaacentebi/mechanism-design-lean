module

public import Vohra.Ascending.Direction

@[expose] public section

/-! Boundary cases in the discussion of overdemand on pages 93–96.
The displayed reduced alternative does not even include the seller row
for an incompatible assignment. -/

namespace Vohra.Ascending
open Finset Efficiency.Packages
noncomputable section

/-- For finitely many buyers and bundles, a finite nonempty set of assignments and nonnegative
real values and personalized prices with the empty bundle free and worth zero, the restricted
allocation problem is infeasible exactly when the alternative system testing only revenue
maximizers that assign best bundles or nothing admits nonnegative price changes. -/
theorem nonnegative_alternative {I A B : Type} [Fintype I] [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] [DecidableEq I] [DecidableEq B]
    {m : A → I → B} {e : B} {v p : I → B → ℝ} (hv : Normal e v) (hp : Normal e p) :
    (¬∃ y δ, RP m e v p y δ) ↔ ∃ w r ρ, DRP m e v p w r ρ ∧ 0 ≤ ρ := by
  constructor
  · intro no
    by_cases ok : CanServe m e v p ∅
    · have bad := mt (rp_iff hv hp).mpr no
      have od : Overdemand m e v p := ⟨ok, mt (canServe_active hv hp).mp bad⟩
      obtain ⟨K, h⟩ := od.minimal
      exact ⟨_, _, _, (direction h).1, (direction h).2.2⟩
    exact ⟨0, -1, 0, ⟨by simp, by simp, by simp, fun a ha =>
      (ok ⟨a, ha, empty_subset _⟩).elim, by simp⟩, le_rfl⟩
  · rintro ⟨w, r, ρ, h, _⟩
    exact (alternative hv hp).mpr ⟨_, _, _, h⟩

namespace Single

def give (a : Bool) (_ : Unit) := a
def quote (c : ℝ) (_ : Unit) (x : Bool) := if x then c else 0
def values := quote 1
def high := quote 2

theorem market : Market give false values := by
  refine ⟨⟨?_, fun _ => rfl⟩, ?_, ?_⟩
  · rintro _ (_|_) <;> simp [values, quote]
  · rintro _ (_|_)
    · exact Whole.zero
    · exact Whole.one
  · intro a S
    exact ⟨if () ∈ S then a else false, fun i => by cases i; rfl⟩

theorem high_normal : Normal false high := by
  refine ⟨?_, fun _ => rfl⟩
  rintro _ (_|_) <;> norm_num [high, quote]

/-- For a buyer valuing one good at one and nothing at zero, selling at zero already clears the
market without overdemand when the buyer maximizes value minus price and the seller may withhold
the good. -/
theorem zero_clears : Clears give values 0 true ∧ ¬Overdemand give false values 0 := by
  have clear : Clears give values 0 true := by
    refine ⟨supplies_iff.mpr (by simp [sales]), fun i => demands_iff.mpr ?_⟩
    rintro (_|_) <;> simp [give, values, quote]
  exact ⟨clear, fun od => od.2 ((canServe_active market.values (normal_zero _)).mpr ⟨_, clear⟩)⟩

private theorem current : bound give values high = 2 := by
  have buy : Demands values high () false := by
    rw [demands_iff]
    rintro (_|_) <;> norm_num [values, high, quote]
  have sell : Supplies give high true := by
    rw [supplies_iff]
    rintro (_|_) <;> norm_num [sales, high, quote, give]
  rw [bound, ← show sales give high true = _ from sell]
  unfold Demands at buy
  simp [sales, ← buy]
  norm_num [values, high, quote, give]

/-- If a buyer values one good at one and nothing at zero and the seller may withhold it,
quoting two for the good and zero for nothing makes the seller want to sell and the buyer
decline, yet testing only revenue maximizers assigning a best bundle or nothing allows
nonnegative price changes even though none lowers the actual welfare bound. -/
theorem overpriced :
    Market give false values ∧ Normal false high ∧
    (¬∃ y δ, RP give false values high y δ) ∧
    (∃ w r ρ, DRP give false values high w r ρ ∧ 0 ≤ ρ) ∧
    ∀ q, high ≤ q → ∀ u r, Dual give values u r q → bound give values high ≤ r + ∑ i, u i := by
  have no : ¬∃ y δ, RP give false values high y δ := by
    rw [rp_iff market.values high_normal, clears_iff market.values high_normal, current,
      (zero_clears.1.optimal market.values (normal_zero _)).1]
    norm_num [values, quote, give]
  refine ⟨market, high_normal, no, (nonnegative_alternative market.values high_normal).mp no, ?_⟩
  intro q hq u r h
  have sold := h.revenue true
  have price : (2:ℝ) ≤ q () true := hq () true
  rw [current]
  simp [give] at sold
  exact le_add_of_le_of_nonneg (price.trans sold) (sum_nonneg (fun i _ => h.buyers i))

end Single
end
end Vohra.Ascending
