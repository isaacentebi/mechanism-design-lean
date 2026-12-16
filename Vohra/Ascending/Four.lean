module

public import Vohra.Ascending.Incentives

@[expose] public section

/-! Counterexample to Theorems 5.4.5–6 with just condition (5.4).
Bidder 0 wants both objects, 1 and 2 want the second, 3 wants the first.
Every satisfied bidder values their package at one. -/

namespace Vohra.Ascending.Four
open Finset Efficiency.Packages
open Items (held)
noncomputable section

abbrev Buyer := Fin 4
abbrev Bundle := Finset Bool
abbrev Allocation := Items.Assignment Buyer Bool
abbrev Group := Finset Buyer

def wants (i : Buyer) (b : Bundle) : Prop :=
  if i = 0 then true ∈ b ∧ false ∈ b else if i = 3 then true ∈ b else false ∈ b

instance (i : Buyer) (b : Bundle) : Decidable (wants i b) := by
  unfold wants
  infer_instance

/-- S is the set of bidders offering one for their wanted packages. -/
def offers (S : Group) (i : Buyer) (b : Bundle) : ℝ :=
  if i ∈ S ∧ wants i b then 1 else 0

def score (S : Group) (a : Allocation) := (S.filter fun i => wants i (held a i)).card

def split : Allocation := fun g => if g then some 3 else some 1
def pairA : Group := {0,3}
def pairB : Group := {1,2}
def absent : Group := univ.erase 3

def truth := offers univ
def lie := offers absent

theorem market (S : Group) : Market held ∅ (offers S) := by
  refine ⟨⟨?_, ?_⟩, ?_, discard_goods⟩
  · intro i b
    unfold offers
    split <;> simp
  · intro i
    have no : ¬wants i ∅ := (by decide : ∀ j, ¬wants j ∅) i
    simp [offers, no]
  · intro i b
    unfold offers
    split
    · exact Whole.one
    · exact Whole.zero

theorem monotone (S : Group) (i : Buyer) : Monotone (offers S i) := by
  have mono : ∀ (j : Buyer) (b c : Bundle), b ⊆ c → wants j b → wants j c := by decide
  intro b c sub
  unfold offers
  split
  · rename_i h
    rw [ite_eq_left (And.intro h.1 (mono i _ _ sub h.2))]
  split <;> simp

@[simp] theorem zero_offers : offers ∅ = 0 := by
  funext i b
  simp [offers]

private theorem sales_eq (S : Group) (a : Allocation) : sales held (offers S) a = score S a := by
  have eq (i : Buyer) : offers S i (held a i) =
      if i ∈ S then if wants i (held a i) then (1:ℝ) else 0 else 0 := by
    unfold offers
    split_ifs <;> simp_all
  simp only [sales, eq]
  rw [← sum_filter, show univ.filter (fun i => i ∈ S) = S by ext; simp, sum_boole]
  rfl

private theorem supply (S : Group) (a : Allocation) :
    Supplies held (offers S) a ↔ ∀ t, score S t ≤ score S a := by
  rw [supplies_iff]
  simp [sales_eq]

private theorem net (V R : Group) (sub : R ⊆ V) (i : Buyer) (b : Bundle) :
    offers V i b - offers R i b = if i ∈ V \ R ∧ wants i b then (1:ℝ) else 0 := by
  by_cases hi : i ∈ R
  · simp [offers, hi, sub hi]
  · simp [offers, hi]

theorem best (V R : Group) (sub : R ⊆ V) (i : Buyer) :
    surplus (offers V) (offers R) i = if i ∈ V \ R then 1 else 0 := by
  obtain ⟨b, h⟩ := demand_exists (offers V) (offers R) i
  have hi := net_le (offers V) (offers R) i univ
  simp only [net V R sub, and_iff_left ((by decide : ∀ j, wants j univ) i)] at hi
  refine le_antisymm ?_ hi
  rw [← show offers V i b - offers R i b = _ from h, net V R sub]
  split_ifs <;> simp_all

private theorem active_eq (V R : Group) (sub : R ⊆ V) :
    active (offers V) (offers R) = V \ R := by
  ext i
  rw [mem_active, best V R sub]
  split <;> simp_all

theorem demands (V R : Group) (sub : R ⊆ V) (i : Buyer) (b : Bundle) :
    Demands (offers V) (offers R) i b ↔ (i ∈ V \ R → wants i b) := by
  rw [Demands, net V R sub, best V R sub]
  by_cases hi : i ∈ V \ R <;> by_cases hw : wants i b <;> simp [hi, hw]

private theorem change {V R K : Group} (sub : R ⊆ V) (ok : K ⊆ V \ R) :
    adjust (offers V) (offers R) K = offers (R ∪ K) := by
  funext i b
  rw [adjusted, increment]
  by_cases hi : i ∈ K
  · have act := ok hi
    have iff : b ∈ demand (offers V) (offers R) i ↔ wants i b :=
      mem_demand.trans ((demands V R sub i b).trans (imp_iff_right act))
    by_cases hw : wants i b
    · simp [offers, hi, (mem_sdiff.mp act).2, hw, iff.mpr hw]
    simp [offers, hi, hw, mt iff.mp hw]
  · simp [offers, hi]

/- These finite tests are equivalent to the real-price definitions.
All the concrete checks below are performed by the Lean kernel. -/
private abbrev accepts (V R : Group) (a : Allocation) (i : Buyer) :=
  i ∈ V \ R → wants i (held a i)

private abbrev serves (V R K : Group) :=
  ∃ a : Allocation, (∀ t, score R t ≤ score R a) ∧
    (∀ i, accepts V R a i ∨ held a i = ∅) ∧ ∀ i ∈ K, accepts V R a i

private abbrev minimal (V R K : Group) :=
  K ⊆ V \ R ∧ ¬serves V R K ∧ ∀ i ∈ K, serves V R (K.erase i)

private instance (V R K : Group) : Decidable (serves V R K) := by
  unfold serves accepts
  infer_instance

private instance (V R K : Group) : Decidable (minimal V R K) := by
  unfold minimal
  infer_instance

private theorem test_serve (V R : Group) (sub : R ⊆ V) (K : Group) :
    CanServe held ∅ (offers V) (offers R) K ↔ serves V R K := by
  simp only [CanServe, Compatible, supply, subset_iff, mem_served, demands V R sub,
    serves, accepts, and_assoc]

private theorem test (V R : Group) (sub : R ⊆ V) (K : Group) :
    MinimalShortage held ∅ (offers V) (offers R) K ↔ minimal V R K := by
  rw [show MinimalShortage held ∅ (offers V) (offers R) K ↔
      K ⊆ active (offers V) (offers R) ∧ ¬CanServe held ∅ (offers V) (offers R) K ∧
        ∀ i ∈ K, CanServe held ∅ (offers V) (offers R) (K.erase i) from
    ⟨fun h => ⟨h.active, h.short, h.erase⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩]
  simp only [active_eq V R sub, test_serve V R sub, minimal]

/-- A single priority order for both runs gives first choice to {0,3},
second to {1,2}, third to {0}, then allows the other groups. -/
def rank (K : Group) : ℕ :=
  if K = pairA then 0 else if K = pairB then 1 else if K = {0} then 2 else 3

def select (v : Buyer → Bundle → ℝ) : Policy Buyer Bundle :=
  fun p K => ∀ L, MinimalShortage held ∅ v p L → rank K ≤ rank L

private theorem step {V R K : Group} {n : ℕ} (prev : Path held ∅ (offers V) (select (offers V)) 0 n (offers R))
    (sub : R ⊆ V) (check : minimal V R K) (first : ∀ L : Group, L ⊆ V \ R → rank K ≤ rank L) :
    Path held ∅ (offers V) (select (offers V)) 0 (n+1) (offers (R ∪ K)) := by
  have h := (test V R sub K).mpr check
  rw [← change sub check.1]
  exact prev.step h (fun L hl => first L ((test V R sub L).mp hl).1)

private theorem start (V : Group) : Path held ∅ (offers V) (select (offers V)) 0 0 (offers ∅) := by
  rw [zero_offers]
  exact .refl

private theorem clears (V : Group) (best : ∀ a, score V a ≤ score V split) :
    Clears held (offers V) (offers V) split := by
  refine ⟨(supply _ _).mpr best, fun i => demands_iff.mpr fun b => ?_⟩
  simp

/-- When all four buyers bid sincerely, raising first for {0,3} and
then for {1,2} implements the split with price one for each good. -/
theorem honest : Finished held ∅ truth (select truth) truth split := by
  have one := step (K := pairA) (start univ) (by decide) (by decide) (by decide)
  have two := step (K := pairB) one (by decide) (by decide) (by decide)
  rw [show (∅ ∪ pairA) ∪ pairB = univ by decide] at two
  exact ⟨⟨2, two⟩, clears _ (by decide)⟩

/-- With the same priority order, a zero report by buyer 3 leads to
raises for {1,2} and {0}, and the same split with a free first good. -/
theorem dishonest : Finished held ∅ lie (select lie) lie split := by
  have one := step (K := pairB) (start absent) (by decide) (by decide) (by decide)
  have two := step (K := {0}) one (by decide) (by decide) (by decide)
  rw [show (∅ ∪ pairB) ∪ ({0} : Group) = absent by decide] at two
  exact ⟨⟨2, two⟩, clears _ (by decide)⟩

end
end Vohra.Ascending.Four
