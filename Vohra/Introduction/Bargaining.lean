module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Chapter 1, pages 1–3. One party must prevent damage. Each minimizes its
own prevention cost plus its net payment. A negative payment is a receipt.
The owner is the party that holds the liability before a bargain. -/

namespace Vohra.Introduction
open scoped NNReal
noncomputable section

inductive Party | railroad | farmer
  deriving DecidableEq

open Party

def Party.other : Party → Party
  | railroad => farmer
  | farmer => railroad

@[simp] theorem Party.other_other (i : Party) : i.other.other = i := by cases i <;> rfl
@[simp] theorem Party.other_ne (i : Party) : i.other ≠ i := by cases i <;> decide
@[simp] theorem Party.ne_other (i : Party) : i ≠ i.other := (other_ne i).symm

theorem Party.either (i j : Party) : i = j ∨ i = j.other := by
  cases i <;> cases j <;> simp [other]

theorem Party.both (i : Party) {P : Party → Prop} :
    (∀ j, P j) ↔ P i ∧ P i.other := by
  refine ⟨fun h => ⟨h i, h _⟩, ?_⟩
  rintro ⟨hi, hj⟩ j
  cases i <;> cases j <;> assumption

abbrev Costs := Party → ℝ≥0

def pair (R F : ℝ≥0) : Costs
  | railroad => R
  | farmer => F

def least (c : Costs) := min (c railroad) (c farmer)

theorem least_at (c : Costs) (i : Party) : least c = min (c i) (c i.other) := by
  cases i
  · rfl
  · exact min_comm _ _

structure Outcome where
  liable : Party
  charge : Party → ℝ

def Outcome.expense (o : Outcome) (i : Party) (cost : ℝ≥0) : ℝ :=
  (if i = o.liable then (cost : ℝ) else 0) + o.charge i

def Outcome.revenue (o : Outcome) := o.charge railroad + o.charge farmer

/-- Count the auctioneer's receipts as transfers when computing society's loss. -/
def Outcome.socialLoss (o : Outcome) (c : Costs) : ℝ :=
  o.expense railroad (c railroad) + o.expense farmer (c farmer) - o.revenue

def Efficient (c : Costs) (o : Outcome) : Prop := ∀ j, c o.liable ≤ c j

def Acceptable (c : Costs) (base o : Outcome) : Prop :=
  ∀ i, o.expense i (c i) ≤ base.expense i (c i)

def StrictGain (c : Costs) (base o : Outcome) : Prop :=
  ∀ i, o.expense i (c i) < base.expense i (c i)

/-- When exactly one party prevents damage, netting out all transfers
leaves precisely that party's prevention cost. -/
theorem social_loss (c : Costs) (o : Outcome) :
    o.socialLoss c = (c o.liable : ℝ) := by
  cases h : o.liable <;> simp [Outcome.socialLoss, Outcome.expense, Outcome.revenue, h]

/-- With one party responsible and any real transfers, assigning liability
to a cheapest party is equivalent to attaining the smaller prevention cost. -/
theorem efficient_iff (c : Costs) (o : Outcome) :
    Efficient c o ↔ o.socialLoss c = (least c : ℝ) := by
  rw [social_loss, NNReal.coe_inj, least_at c o.liable, Efficient, Party.both o.liable]
  simp

/-- At unequal costs efficiency uniquely identifies the cheaper party,
while equal costs allow either assignment. -/
theorem assignment (c : Costs) (o : Outcome) (i : Party) :
    (c i < c i.other → (Efficient c o ↔ o.liable = i)) ∧
    (c i = c i.other → Efficient c o) := by
  rw [efficient_iff, social_loss, NNReal.coe_inj, least_at c i]
  rcases o.liable.either i with h | h <;> rw [h] <;>
    exact ⟨fun e => by simp [min_eq_left e.le, e.ne'], fun e => by simp [e]⟩

/-- Without agreement the initial owner prevents the damage and no money changes hands. -/
def keep (owner : Party) : Outcome := ⟨owner, fun _ => 0⟩

/-- The initial owner pays the other party to take over prevention. -/
def trade (owner : Party) (p : ℝ) : Outcome :=
  ⟨owner.other, fun i => if i = owner then p else -p⟩

/-- At every transfer price the payer's charge equals the recipient's receipt. -/
theorem trade_balanced (owner : Party) (p : ℝ) : (trade owner p).revenue = 0 := by
  cases owner <;> simp [trade, Outcome.revenue]

/-- For either endowment and costless transfers, both weakly prefer a swap
exactly when the payment lies between the recipient's cost and the payer's. -/
theorem weak_range (c : Costs) (owner : Party) (p : ℝ) :
    Acceptable c (keep owner) (trade owner p) ↔
      (c owner.other : ℝ) ≤ p ∧ p ≤ c owner := by
  rw [Acceptable, Party.both owner]
  simp [keep, trade, Outcome.expense, ← sub_eq_add_neg, and_comm]

/-- For either endowment and costless transfers, both strictly prefer a
swap exactly when the price is strictly between their respective costs. -/
theorem strict_range (c : Costs) (owner : Party) (p : ℝ) :
    StrictGain c (keep owner) (trade owner p) ↔
      (c owner.other : ℝ) < p ∧ p < c owner := by
  rw [StrictGain, Party.both owner]
  simp [keep, trade, Outcome.expense, ← sub_eq_add_neg, and_comm]

/-- For either initial owner, a mutually acceptable costless swap exists
exactly when the recipient can prevent damage at no greater cost. -/
theorem weak_trade_iff (c : Costs) (owner : Party) :
    (∃ p, Acceptable c (keep owner) (trade owner p)) ↔ c owner.other ≤ c owner := by
  simp_rw [weak_range]
  exact ⟨fun ⟨_, a, b⟩ => a.trans b, fun h => ⟨_, le_rfl, h⟩⟩

/-- For either initial owner, an unexploited strict gain from a costless
swap exists exactly when the original assignment wastes resources. -/
theorem strict_trade_iff (c : Costs) (owner : Party) :
    (∃ p, StrictGain c (keep owner) (trade owner p)) ↔ ¬ Efficient c (keep owner) := by
  simp_rw [strict_range]
  rw [Efficient, Party.both owner]
  simp only [keep, le_refl, true_and, not_le]
  exact ⟨fun ⟨_, a, b⟩ => a.trans b, fun h => exists_between (α := ℝ) h⟩

/-- With one party responsible and unrestricted costless transfers, an
assignment is efficient exactly when both parties cannot strictly improve
without reducing the money available to third parties. -/
theorem no_joint_improvement (c : Costs) (o : Outcome) :
    Efficient c o ↔ ¬ ∃ d : Outcome, o.revenue ≤ d.revenue ∧ StrictGain c o d := by
  constructor
  · rintro he ⟨d, hr, h⟩
    have hs : d.socialLoss c < o.socialLoss c := by
      unfold Outcome.socialLoss
      linarith only [h railroad, h farmer, hr]
    rw [social_loss, social_loss, NNReal.coe_lt_coe] at hs
    exact hs.not_ge (he _)
  · intro hn
    by_contra he
    obtain ⟨p, hp⟩ := (strict_trade_iff c o.liable).mpr he
    let d := trade o.liable p
    refine hn ⟨⟨d.liable, fun i => d.charge i + o.charge i⟩, ?_, ?_⟩
    · have h : d.revenue = 0 := trade_balanced _ _
      simp only [Outcome.revenue] at h ⊢
      linarith
    · intro i
      have h : d.expense i (c i) < (keep o.liable).expense i (c i) := hp i
      simp only [keep, Outcome.expense, add_zero] at h ⊢
      rw [← add_assoc]
      exact add_lt_add_left h _

/-- With privately borne transaction costs and unrestricted payments,
a strict gain for both exists exactly when the saving exceeds both fees combined. -/
theorem after_fees (c fee : Costs) (owner : Party) :
    (∃ p, ∀ i, (trade owner p).expense i (c i) + fee i < (keep owner).expense i (c i)) ↔
      (c owner.other : ℝ) + fee owner.other + fee owner < c owner := by
  simp_rw [Party.both owner]
  simp only [trade, keep, Outcome.expense, Party.ne_other, Party.other_ne,
    ite_true, ite_false, add_zero, zero_add]
  constructor
  · rintro ⟨p, h, k⟩
    linarith
  · intro h
    obtain ⟨p, a, b⟩ := exists_between (show (c owner.other : ℝ) + fee owner.other <
      (c owner : ℝ) - fee owner by linarith)
    exact ⟨p, by linarith, by linarith⟩

/-- Under full information the parties can split any strict saving equally. -/
def bargain (c : Costs) (owner : Party) : Outcome :=
  if c owner.other < c owner then trade owner (((c owner.other : ℝ) + c owner) / 2)
  else keep owner

/-- For either endowment with known costs and enforceable free transfers,
splitting any saving is balanced, voluntary and efficient, with both strictly
better off whenever the original assignment was inefficient. -/
theorem coase (c : Costs) (owner : Party) :
    let o := bargain c owner
    o.revenue = 0 ∧ Acceptable c (keep owner) o ∧ o.socialLoss c = (least c : ℝ) ∧
    (StrictGain c (keep owner) o ↔ ¬ Efficient c (keep owner)) := by
  dsimp only [bargain]
  rw [least_at c owner, social_loss, Efficient, Party.both owner]
  simp only [keep, le_refl, true_and, not_le]
  split
  next h =>
    have lt : (c owner.other : ℝ) < c owner := h
    have gain := (strict_range c owner (((c owner.other : ℝ) + c owner) / 2)).mpr
      ⟨by linarith, by linarith⟩
    exact ⟨trade_balanced _ _, fun i => (gain i).le, by rw [min_eq_right h.le]; rfl,
      iff_of_true gain h⟩
  next h =>
    exact ⟨by simp [Outcome.revenue], fun _ => le_rfl, by rw [min_eq_left (le_of_not_gt h)],
      iff_of_false (fun g => (lt_irrefl _ (g owner))) h⟩

/-- With a fixed liability owner and known recipient cost, raising an offer
can only expand acceptance, and the payer strictly prefers the lower accepted price. -/
theorem offer (c : Costs) (owner : Party) {p q : ℝ} (h : p < q) :
    ((trade owner p).expense owner.other (c owner.other) ≤
      (keep owner).expense owner.other (c owner.other) ↔ (c owner.other : ℝ) ≤ p) ∧
    ((c owner.other : ℝ) ≤ p → (trade owner q).expense owner.other (c owner.other) <
      (keep owner).expense owner.other (c owner.other)) ∧
    (trade owner p).expense owner (c owner) < (trade owner q).expense owner (c owner) := by
  simp [trade, keep, Outcome.expense, ← sub_eq_add_neg, h]
  exact fun hp => hp.trans_lt h

/-- If the owner accepts any asking price up to its own cost, the other
party can ask for more than its true cost when there is a strict saving. -/
def ask (c : Costs) (owner : Party) (p : ℝ) : Outcome :=
  if p ≤ c owner then trade owner p else keep owner

/-- Under this asking-price rule a cheaper recipient gains by overstating
its cost within the available saving and loses the trade by exceeding it. -/
theorem bluff (c : Costs) (owner : Party) (h : c owner.other < c owner) :
    (∃ p : ℝ, (c owner.other : ℝ) < p ∧ p < c owner ∧
      (ask c owner p).expense owner.other (c owner.other) <
      (ask c owner (c owner.other)).expense owner.other (c owner.other)) ∧
    ∀ q : ℝ, (c owner : ℝ) < q → ask c owner q = keep owner := by
  have lt : (c owner.other : ℝ) < c owner := h
  obtain ⟨p, hp, hq⟩ := exists_between lt
  refine ⟨⟨p, hp, hq, ?_⟩, fun q hq => ite_eq_right hq.not_ge⟩
  have hc : (c owner.other : ℝ) ≤ c owner := h.le
  rw [ask, ite_eq_left hq.le, ask, ite_eq_left hc]
  simp [trade, Outcome.expense, ← sub_eq_add_neg, hp]

end
end Vohra.Introduction
