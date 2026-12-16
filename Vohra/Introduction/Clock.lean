module

public import Vohra.Introduction.Bargaining

@[expose] public section

/-! Page 3. Each exit threshold is a finite nonnegative real. At a
simultaneous exit the fixed party `tie` receives the right to avoid
liability. The sale price goes to the auctioneer. -/

namespace Vohra.Introduction
open Party
open scoped NNReal
noncomputable section

def Active (b : Costs) (i : Party) (p : ℝ≥0) : Prop := p < b i

def FirstExit (b : Costs) (p : ℝ≥0) : Prop :=
  (∀ q < p, ∀ i, Active b i q) ∧ ¬ ∀ i, Active b i p

def Terminal (tie : Party) (b : Costs) (p : ℝ≥0) (w : Party) : Prop :=
  FirstExit b p ∧ (Active b w p ∨ (w = tie ∧ ∀ i, ¬ Active b i p))

def winner (tie : Party) (b : Costs) : Party :=
  if b tie < b tie.other then tie.other else tie

def clock (tie : Party) (b : Costs) : Outcome :=
  ⟨(winner tie b).other, fun i => if i = winner tie b then (least b : ℝ) else 0⟩

/-- Starting at zero and checking all nonnegative prices, the first price
at which someone exits is exactly the smaller of the two thresholds. -/
theorem first_exit_iff (b : Costs) (p : ℝ≥0) : FirstExit b p ↔ p = least b := by
  have continuing (q : ℝ≥0) : (∀ i, Active b i q) ↔ q < least b := by
    rw [Party.both railroad, least_at b railroad, lt_min_iff]
    rfl
  simp only [FirstExit, continuing, not_lt]
  constructor
  · rintro ⟨h, hp⟩
    exact le_antisymm (le_of_not_gt fun hq => (lt_irrefl _ (h _ hq))) hp
  · rintro rfl
    exact ⟨fun _ h => h, le_rfl⟩

/-- With threshold exits and a fixed tie winner, the continuous clock
has a unique terminal price and buyer, even when both exit at zero. -/
theorem terminal_iff (tie : Party) (b : Costs) (p : ℝ≥0) (w : Party) :
    Terminal tie b p w ↔ p = least b ∧ w = winner tie b := by
  rw [Terminal, first_exit_iff]
  apply and_congr_right
  rintro rfl
  rw [Party.both tie, least_at b tie, winner]
  rcases lt_trichotomy (b tie) (b tie.other) with h | h | h
  · rcases w.either tie with rfl | hw <;>
      simp_all [Active, min_eq_left h.le]
  · rcases w.either tie with rfl | hw <;> simp_all [Active]
  · rcases w.either tie with rfl | hw <;>
      simp_all [Active, h.not_gt, min_eq_right h.le]

/-- The party taking liability always has a lowest threshold, including ties. -/
theorem loser_threshold (tie : Party) (b : Costs) : b (winner tie b).other = least b := by
  rw [winner, least_at b tie]
  split
  next h => rw [other_other, min_eq_left h.le]
  next h => exact (min_eq_right (le_of_not_gt h)).symm

/-- With distinct exits the higher threshold wins under either tie rule. -/
theorem wins (tie : Party) {b : Costs} {i : Party} (h : b i < b i.other) :
    winner tie b = i.other := by
  rcases (winner tie b).either i with hw | hw
  · have eq := loser_threshold tie b
    rw [hw, least_at b i, min_eq_left h.le] at eq
    exact (h.ne' eq).elim
  · exact hw

/-- For distinct thresholds the first to exit takes liability without an
auction charge and the other buys the exemption at that first exit price. -/
theorem earlier_exit (tie : Party) {b : Costs} {i : Party} (h : b i < b i.other) :
    Terminal tie b (b i) i.other ∧ (clock tie b).liable = i ∧
    (clock tie b).charge i = 0 ∧ (clock tie b).charge i.other = (b i : ℝ) := by
  simp [terminal_iff, clock, wins tie h, least_at b i, min_eq_left h.le]

/-- At equal thresholds there is no remaining active bidder, so the fixed
tie winner pays the common price and the other party takes liability. -/
theorem simultaneous (tie : Party) (p : ℝ≥0) :
    (∀ i, ¬ Active (fun _ => p) i p) ∧ Terminal tie (fun _ => p) p tie ∧
    (clock tie (fun _ => p)).liable = tie.other ∧
    (clock tie (fun _ => p)).charge tie = (p : ℝ) ∧
    (clock tie (fun _ => p)).charge tie.other = 0 := by
  simp [terminal_iff, Active, winner, least, clock]

/-- Under any fixed tie rule a zero exit threshold stops the clock
immediately and both parties pay zero, including when both exit at zero. -/
theorem zero_exit (tie : Party) {b : Costs} {i : Party} (h : b i = 0) :
    FirstExit b 0 ∧ ∀ j, (clock tie b).charge j = 0 := by
  have z : least b = 0 := by rw [least_at b i, h, min_eq_left zero_le]
  simp [first_exit_iff, clock, z]

/-- The auctioneer receives exactly the smaller threshold under any fixed
tie rule, so the auction requires no outside money. -/
theorem receipts (tie : Party) (b : Costs) :
    (clock tie b).revenue = (least b : ℝ) ∧ 0 ≤ (clock tie b).revenue := by
  have e : (clock tie b).revenue = (least b : ℝ) := by
    cases h : winner tie b <;> simp [Outcome.revenue, clock, h]
  exact ⟨e, e.symm ▸ (least b).coe_nonneg⟩

/-- If each party exits at its own prevention cost, the clock assigns
liability efficiently and society loses the smaller of the two costs. -/
theorem efficient_clock (tie : Party) (c : Costs) :
    Efficient c (clock tie c) ∧ (clock tie c).socialLoss c = (least c : ℝ) := by
  rw [efficient_iff, social_loss]
  simp [clock, loser_threshold]

end
end Vohra.Introduction
