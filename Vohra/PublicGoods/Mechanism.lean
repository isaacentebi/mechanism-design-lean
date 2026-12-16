module

public import Vohra.Roberts.Affine
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Page 59. Both agents consume the same subset of two public goods.
The set B allows all empty-set values on the book's domain (B = Set.univ)
or just zero under the usual normalization (B = {0}). -/

namespace Vohra.PublicGoods
open Finset Function IC
noncomputable section

abbrev Bundle := Finset Bool

def domain (B : Set ℝ) : Set (Bundle → ℝ) :=
  {u | (∀ S, 0 ≤ u S) ∧ Monotone u ∧ u ∅ ∈ B}

abbrev Report (B : Set ℝ) := ↥(domain B)
variable {B : Set ℝ}

def value (_ : Bool) (t : Report B) := t.val

def gain (t : Report B) := t.val univ - t.val ∅

/-- For any nonnegative bundle values weakly increasing with inclusion and any allowed
empty-bundle value, the gain from both public goods over the empty bundle is nonnegative. -/
theorem gain_nonneg (t : Report B) : 0 ≤ gain t :=
  sub_nonneg.mpr (t.property.2.1 (empty_subset _))

def succeeds (r : Bool → Report B) := 1 ≤ gain (r false) * gain (r true)

instance (r : Bool → Report B) : Decidable (succeeds r) := by
  unfold succeeds
  infer_instance

/-- On success pick the first singleton unanimously tied with both goods, if any. -/
def provide (r : Bool → Report B) : Bundle :=
  if ∀ i, (r i).val {false} = (r i).val univ then {false}
  else if ∀ i, (r i).val {true} = (r i).val univ then {true}
  else univ

def choose (r : Bool → Report B) : Bundle := if succeeds r then provide r else ∅

def charge (i : Bool) (r : Bool → Report B) : ℝ :=
  if succeeds r then 1 / gain (r (!i)) else 0

/-- For two agents with nonnegative bundle values weakly increasing with inclusion and any
allowed baselines, choosing the first single public good both agents value as much as the
pair, or the pair if none qualifies, gives each agent the value of the pair. -/
theorem provide_value (r : Bool → Report B) (i : Bool) :
    (r i).val (provide r) = (r i).val univ := by
  unfold provide
  split_ifs with a b
  · exact a i
  · exact b i
  · rfl

private theorem fixed_other (i : Bool) (r : Bool → Report B) (t : Report B) :
    succeeds (update r i t) ↔ 1 ≤ gain t * gain (r (!i)) := by
  cases i <;> simp [succeeds, mul_comm]

/-- With two agents reporting nonnegative weakly monotone values on all four
bundles, a zero gain for the other agent forces no provision and no charge
for every own report, whatever empty-set values are allowed. -/
theorem zero_other (i : Bool) (r : Bool → Report B) (t : Report B)
    (h : gain (r (!i)) = 0) :
    choose (update r i t) = ∅ ∧ charge i (update r i t) = 0 := by
  simp [choose, charge, fixed_other, h]

/-- For two quasilinear agents with nonnegative private values that never fall as either public good
is added, truth is weakly dominant if they receive no goods and pay nothing when their gains from
both goods over neither multiply to less than 1 and otherwise each pays the reciprocal of the
other’s gain for the first single good both rate as highly as the pair or else for both goods. -/
theorem truthful : DSIC (value (B := B)) choose charge := by
  intro i r t s
  simp only [slice, table, value]
  rcases (gain_nonneg (r (!i))).eq_or_lt with hz | pos
  · rw [(zero_other i r s hz.symm).1, (zero_other i r t hz.symm).1,
      (zero_other i r s hz.symm).2, (zero_other i r t hz.symm).2]
  have truth : t.val (provide (update r i t)) = t.val univ := by
    simpa using provide_value (update r i t) i
  have bound : t.val (provide (update r i s)) ≤ t.val univ :=
    t.property.2.1 (subset_univ _)
  have ne : (!i) ≠ i := by cases i <;> decide
  simp only [choose, charge, fixed_other, update_of_ne ne, ← div_le_iff₀ pos]
  split_ifs <;> unfold gain at * <;> linarith

end
end Vohra.PublicGoods
