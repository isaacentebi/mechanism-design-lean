module

public import Vohra.Introduction.Bargaining

@[expose] public section

/-! Pages 1–2. The benchmark is running the train without damage or
precautions. Shutdown forgoes its entire profit. The legally responsible
party bears any damage, so the farmer receives full compensation when
the railroad is liable. -/

namespace Vohra.Introduction.Locomotive
open Party
open scoped NNReal
noncomputable section

inductive Train | stop | run | shield
  deriving DecidableEq

inductive Crop | exposed | moved
  deriving DecidableEq

open Train Crop

def Available (tech : Bool) (a : Train) := a ≠ shield ∨ tech = true

def damage : Train → Crop → ℝ
  | run, exposed => 2000
  | _, _ => 0

def railCost : Train → ℝ
  | stop => 1000
  | run => 0
  | shield => 50

def farmCost : Crop → ℝ
  | moved => 100
  | exposed => 0

def bill (owner : Party) (a : Train) (b : Crop) (i : Party) : ℝ :=
  (if i = railroad then railCost a else farmCost b) +
  if i = owner then damage a b else 0

def Equilibrium (tech : Bool) (owner : Party) (a : Train) (b : Crop) : Prop :=
  Available tech a ∧
  (∀ a', Available tech a' → bill owner a b railroad ≤ bill owner a' b railroad) ∧
  (∀ b', bill owner a b farmer ≤ bill owner a b' farmer)

def actions (tech : Bool) : Party → Train × Crop
  | railroad => (if tech then shield else stop, exposed)
  | farmer => (run, moved)

def costs (tech : Bool) : Costs := pair (if tech then 50 else 1000) 100

private theorem trains (P : Train → Prop) :
    (∀ a, P a) ↔ P stop ∧ P run ∧ P shield :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨a, b, d⟩ i => by cases i <;> assumption⟩

private theorem crops (P : Crop → Prop) :
    (∀ b, P b) ↔ P exposed ∧ P moved :=
  ⟨fun h => ⟨h _, h _⟩, fun ⟨a, b⟩ i => by cases i <;> assumption⟩

/-- With full compensation and no bargaining the unique pure equilibrium
has the liable party prevent damage, using the shield if the railroad is
liable and can buy it, and stopping the train if it cannot. -/
theorem equilibrium_iff (tech : Bool) (owner : Party) (a : Train) (b : Crop) :
    Equilibrium tech owner a b ↔ (a, b) = actions tech owner := by
  cases tech <;> cases owner <;> cases a <;> cases b <;>
    norm_num [Equilibrium, trains, crops, Available, actions, bill, damage, railCost, farmCost]

/-- At the no-trade equilibrium under either ownership and either
technology, damage is zero and each party pays its own fallback expense. -/
theorem fallback (tech : Bool) (owner : Party) :
    let (a, b) := actions tech owner
    Equilibrium tech owner a b ∧ damage a b = 0 ∧
    ∀ i, bill owner a b i = (keep owner).expense i (costs tech i) := by
  dsimp only
  refine ⟨(equilibrium_iff ..).mpr rfl, ?_, ?_⟩
  · cases tech <;> cases owner <;> rfl
  · intro i
    cases tech <;> cases owner <;> cases i <;>
      norm_num [actions, costs, pair, bill, keep, Outcome.expense, damage, railCost, farmCost]

/-- At the printed prices the railroad earns minus 1,000 if it runs
unprotected and pays the damage, zero if it stops, and 950 with a shield. -/
theorem profit :
    1000 - bill railroad run exposed railroad = -1000 ∧
    1000 - bill railroad stop exposed railroad = 0 ∧
    1000 - bill railroad shield exposed railroad = 950 ∧
    bill farmer run moved farmer = 100 ∧ bill farmer run exposed farmer = 2000 := by
  norm_num [bill, damage, railCost, farmCost]

/-- Without a shield social losses are 1,000 under railroad liability
and 100 under farmer liability, and a 50 shield reverses the ranking. -/
theorem endowments :
    (keep railroad).socialLoss (costs false) = 1000 ∧
    (keep farmer).socialLoss (costs false) = 100 ∧
    (keep railroad).socialLoss (costs true) = 50 ∧
    (keep farmer).socialLoss (costs true) = 100 ∧
    (∀ e, Efficient (costs false) (keep e) ↔ e = farmer) ∧
    (∀ e, Efficient (costs true) (keep e) ↔ e = railroad) := by
  norm_num [social_loss, efficient_iff, keep, costs, least, pair, Party.both railroad, other,
    min_def]

/-- The cheaper prevention cost bounds total losses from below even
when unprotected operation or precautions by both parties are allowed. -/
theorem lower_bound (tech : Bool) (owner : Party) (a : Train) (b : Crop)
    (h : Available tech a) :
    (least (costs tech) : ℝ) ≤ bill owner a b railroad + bill owner a b farmer := by
  cases tech <;> cases owner <;> cases a <;> cases b <;>
    simp [Available] at h <;>
    norm_num [bill, damage, railCost, farmCost, least, costs, pair, min_def]

/-- For either initial owner with full information and costless bargaining,
the minimum social loss is 100 without the shield and 50 with it. -/
theorem minimum_loss (tech : Bool) (owner : Party) :
    (bargain (costs tech) owner).socialLoss (costs tech) = (if tech then 50 else 100) ∧
    ∀ a b, Available tech a →
      (bargain (costs tech) owner).socialLoss (costs tech) ≤
        bill owner a b railroad + bill owner a b farmer := by
  rw [(coase (costs tech) owner).2.2.1]
  exact ⟨by cases tech <;> norm_num [least, costs, pair, min_def], lower_bound tech owner⟩

/-- Without a shield, moving the crop for any transfer from the initially
liable railroad saves 900 in total and divides that gain according to price. -/
theorem saving (p : ℝ) :
    let gain := fun i =>
      (keep railroad).expense i (costs false i) - (trade railroad p).expense i (costs false i)
    gain railroad = 1000 - p ∧ gain farmer = p - 100 ∧ gain railroad + gain farmer = 900 := by
  norm_num [trade, keep, Outcome.expense, costs, pair, other]
  constructor <;> linarith

/-- For initial railroad liability without a shield the book's interval
100 to 1,000 gives both weak gains, with strict gains only in its interior. -/
theorem price_interval (p : ℝ) :
    (Acceptable (costs false) (keep railroad) (trade railroad p) ↔ 100 ≤ p ∧ p ≤ 1000) ∧
    (StrictGain (costs false) (keep railroad) (trade railroad p) ↔ 100 < p ∧ p < 1000) := by
  norm_num [weak_range, strict_range, costs, other, pair]

/-- In that same trade the farmer breaks even at 100 and the railroad
breaks even at 1,000, so neither endpoint gives two strict improvements. -/
theorem endpoints :
    (trade railroad 100).expense farmer (costs false farmer) =
      (keep railroad).expense farmer (costs false farmer) ∧
    (trade railroad 1000).expense railroad (costs false railroad) =
      (keep railroad).expense railroad (costs false railroad) ∧
    ¬ StrictGain (costs false) (keep railroad) (trade railroad 100) ∧
    ¬ StrictGain (costs false) (keep railroad) (trade railroad 1000) := by
  rw [(price_interval _).2, (price_interval _).2]
  norm_num [trade, keep, Outcome.expense, costs, pair, other]

end
end Vohra.Introduction.Locomotive
