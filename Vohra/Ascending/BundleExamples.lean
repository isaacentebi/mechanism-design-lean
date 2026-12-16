module

public import Vohra.Ascending.BundleEnd

@[expose] public section

/-! A single good and two buyers suffice to distinguish positive,
constant and unit increments in the auction on page 103. -/

namespace Vohra.Ascending.Bundle.OneGood
open Finset Efficiency.Packages
noncomputable section

abbrev Auction := Bool → Bool → ℝ
abbrev Allocation := Option Bool

def give (a : Allocation) (i : Bool) : Bool := decide (a = some i)

def bids (lo hi : ℝ) (i x : Bool) : ℝ :=
  if x then (if i then hi else lo) else 0

def values := bids 1 2
def tied := bids 1 1

theorem normalized : Normal false values ∧ Integral values ∧ ∀ i, Monotone (values i) := by
  refine ⟨⟨?_, fun _ => rfl⟩, ?_, ?_⟩
  · rintro (_|_) (_|_) <;> norm_num [values, bids]
  · rintro (_|_) (_|_)
    · exact Whole.zero
    · exact Whole.one
    · exact Whole.zero
    · exact ⟨2, by norm_num [values, bids]⟩
  · rintro (_|_) (_|_) (_|_) h <;> norm_num [values, bids] at h ⊢ <;> contradiction

private theorem first : Step give values Parallel 0 (bids 0 3) 3 := by
  let a := some false
  let b := fun _ : Bool => true
  have act : true ∈ active values 0 :=
    mem_active.mpr (lt_of_lt_of_le (by norm_num [values, bids]) (net_le values 0 true true))
  have eq : conflicts give values 0 a b = {true} := by
    ext i
    cases i <;> simp [mem_conflicts, a, give, b, mem_active.mp act]
  refine ⟨a, b, {true}, ⟨⟨?_, ?_⟩, by norm_num, singleton_nonempty _, eq.ge, eq.symm⟩, ?_⟩
  · rw [supplies_iff]
    simp [sales]
  · intro i
    rw [demands_iff]
    intro x
    cases i <;> cases x <;> norm_num [values, bids, b]
  · funext i x
    cases i <;> cases x <;> simp [bids, raise, b]

private theorem second : Step give values Parallel (bids 0 3) (bids 3 3) 3 := by
  let a := some true
  let b := fun i : Bool => !i
  have act : false ∈ active values (bids 0 3) :=
    mem_active.mpr (lt_of_lt_of_le (by norm_num [values, bids])
      (net_le values (bids 0 3) false true))
  have skip : Demands values (bids 0 3) true false := by
    rw [demands_iff]
    rintro (_|_) <;> norm_num [values, bids]
  have no : ¬0 < surplus values (bids 0 3) true := by
    unfold Demands at skip
    rw [← skip]
    norm_num [values, bids]
  have eq : conflicts give values (bids 0 3) a b = {false} := by
    ext i
    cases i <;> simp [mem_conflicts, a, give, b, mem_active.mp act, no]
  refine ⟨a, b, {false}, ⟨⟨?_, ?_⟩, by norm_num, singleton_nonempty _, eq.ge, eq.symm⟩, ?_⟩
  · rw [supplies_iff]
    rintro (_|(_|_)) <;> norm_num [sales, Fintype.sum_bool, bids, a, give]
  · rintro (_|_)
    · rw [demands_iff]
      rintro (_|_) <;> norm_num [values, bids, b]
    · exact skip
  · funext i x
    cases i <;> cases x <;> simp [bids, raise, b]

private theorem stopped : Halt give values (bids 3 3) (some false) := by
  have inactive (i : Bool) : Demands values (bids 3 3) i false := by
    rw [demands_iff]
    intro b
    cases i <;> cases b <;> norm_num [values, bids]
  refine ⟨fun _ => false, ⟨?_, inactive⟩, ?_⟩
  · rw [supplies_iff]
    rintro (_|(_|_)) <;> norm_num [sales, Fintype.sum_bool, bids, give]
  · intro i hi
    have d := inactive i
    unfold Demands at d
    have pos := mem_active.mp hi
    rw [← d] at pos
    norm_num [values, bids] at pos

/-- With two buyers valuing one good at one and two and nothing at zero, if each bids for a best
choice by value minus price and the seller maximizes receipts, starting personalized prices at
zero and raising all unmatched bids with positive surplus by three can end after two rounds with
the good going to the lower bidder. -/
theorem oversized :
    Normal false values ∧ Integral values ∧ (∀ i, Monotone (values i)) ∧
    Trace give values Parallel (fixed 3) 0 2 (bids 3 3) ∧ Halt give values (bids 3 3) (some false) ∧
    (∑ i, values i (give (some false) i)) < value give values univ := by
  have h : Trace give values Parallel (fixed 3) 0 1 (bids 0 3) := Trace.refl.step first rfl
  refine ⟨normalized.1, normalized.2.1, normalized.2.2, h.step second rfl,
    stopped, lt_of_lt_of_le ?_ (assignment_le give values univ (some true))⟩
  norm_num [Fintype.sum_bool, values, bids, give]

def Alive (p : Auction) := Normal false p ∧ ∀ i, p i true < 1

private theorem alive_demand {p : Auction} (h : Alive p) (i : Bool) :
    i ∈ active tied p ∧ ∀ x, Demands tied p i x ↔ x = true := by
  have strict : tied i false - p i false < tied i true - p i true := by
    simpa [tied, bids, h.1.empty] using h.2 i
  have pos := lt_of_lt_of_le strict (net_le tied p i true)
  constructor
  · exact mem_active.mpr (by simpa [tied, bids, h.1.empty] using pos)
  · rintro (_|_)
    · exact ⟨fun d => (strict.not_ge (demands_iff.mp d true)).elim, by simp⟩
    · exact ⟨fun _ => rfl, fun _ => demands_iff.mpr (by rintro (_|_); exact strict.le; exact le_rfl)⟩

private theorem alive_conflict {p : Auction} (h : Alive p) : ¬∃ a, Halt give tied p a := by
  rintro ⟨a, b, round, done⟩
  have win (i : Bool) : give a i = true :=
    (done i (alive_demand h i).1).trans ((alive_demand h i).2 _ |>.mp (round.buyers i))
  have lo : a = some false := of_decide_eq_true (win false)
  have hi : a = some true := of_decide_eq_true (win true)
  simp [lo] at hi

private theorem alive_step (p : {p // Alive p}) :
    ∃ (q : {p // Alive p}) (δ : ℝ), 0 < δ ∧ Step give tied Parallel p.val q.val δ := by
  let δ := (1 - max (p.val false true) (p.val true true)) / 2
  have gap (i : Bool) : p.val i true ≤ max (p.val false true) (p.val true true) := by
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have lt := max_lt (p.property.2 false) (p.property.2 true)
  have pos : 0 < δ := by unfold δ; linarith
  obtain ⟨a, b, round⟩ := round_exists give tied p.val
  obtain done | ⟨K, u⟩ := round.continue parallel pos
  · exact (alive_conflict p.property ⟨a, done⟩).elim
  have step : Step give tied Parallel p.val (raise p.val b K δ) δ := ⟨a, b, K, u, rfl⟩
  have hv : Normal false tied := by
    refine ⟨?_, fun _ => rfl⟩
    rintro (_|_) (_|_) <;> norm_num [tied, bids]
  refine ⟨⟨_, step.normal hv p.property.1, ?_⟩, δ, pos, step⟩
  intro i
  unfold raise δ
  split <;> linarith [gap i]

/-- With two buyers each valuing one good at one and nothing at zero, if each bids for a best
choice by value minus price and the seller maximizes receipts, starting personalized prices at
zero and raising all unmatched bids with positive surplus by varying positive amounts can keep
both buyers competing forever. -/
theorem never_stops :
    Normal false tied ∧ Integral tied ∧
    ∃ (p : ℕ → Auction) (δ : ℕ → ℝ), p 0 = 0 ∧
      ∀ n, 0 < δ n ∧ Step give tied Parallel (p n) (p (n+1)) (δ n) ∧
        ¬∃ a, Halt give tied (p n) a := by
  have hv : Normal false tied := by
    refine ⟨?_, fun _ => rfl⟩
    rintro (_|_) (_|_) <;> norm_num [tied, bids]
  have hi : Integral tied := by
    intro i x
    cases x
    · exact Whole.zero
    · simpa [tied, bids] using Whole.one
  choose next amount good using alive_step
  let start : {p // Alive p} := ⟨0, normal_zero _, fun _ => zero_lt_one⟩
  let path : ℕ → {p // Alive p} := Nat.rec start (fun _ z => next z)
  exact ⟨hv, hi, fun n => (path n).val, fun n => amount (path n), rfl, fun n =>
    ⟨(good (path n)).1, (good (path n)).2, alive_conflict (path n).property⟩⟩

end
end Vohra.Ascending.Bundle.OneGood
