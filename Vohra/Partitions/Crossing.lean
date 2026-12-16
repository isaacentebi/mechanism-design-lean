module

public import Vohra.Partitions.Triangle

@[expose] public section

/-! Page 85. Put four goods in a square. One buyer's favorite pairs
are the rows, the other's are the columns. Every row meets every column.
All pairs are worth three or four, each singleton is worth two, and
any three or more goods are worth four. -/

namespace Vohra.Partitions
open Finset Items Efficiency.Packages
noncomputable section

def Submodular {G : Type} [DecidableEq G] (v : Val G) :=
  ∀ s t, v (s ∩ t) + v (s ∪ t) ≤ v s + v t

/-- For a submodular real bundle value, adding a new good has weakly
smaller marginal value at a larger bundle. -/
theorem Submodular.diminishing {G : Type} [DecidableEq G] {v : Val G}
    (h : Submodular v) {s t : Finset G} (st : s ⊆ t) {x : G} (xt : x ∉ t) :
    v (insert x t) - v t ≤ v (insert x s) - v s := by
  have inter : insert x s ∩ t = s := by
    ext y
    by_cases eq : y = x
    · subst y
      simp [xt, show x ∉ s from fun h => xt (st h)]
    · simp [eq, and_iff_left_of_imp (fun h => st h)]
  have uni : insert x s ∪ t = insert x t := by rw [insert_union, union_eq_right.mpr st]
  have cmp := h (insert x s) t
  rw [inter, uni] at cmp
  linarith

namespace Crossing

abbrev Good := Bool × Bool

def pair (i j : Bool) : Finset Good :=
  if i then {(j,true), (j,false)} else {(true,j), (false,j)}

def split (i : Bool) : Partition Good :=
  ⟨{pair i true, pair i false}, by cases i <;> decide⟩

/-- In a square of four goods, the two rows are distinct pairs and so are the two columns. -/
theorem different (i : Bool) : pair i true ≠ pair i false := by cases i <;> decide

/-- In a square of four goods, every row shares a good with every column. -/
theorem meet : ∀ b ∈ (split true).val, ∀ c ∈ (split false).val, ¬Disjoint b c := by
  decide

def score (i : Bool) (s : Finset Good) : ℕ :=
  if s.card = 0 then 0 else if s.card = 1 then 2 else
  if 3 ≤ s.card ∨ s ∈ (split i).val then 4 else 3

def v (i : Bool) (s : Finset Good) : ℝ := score i s

private theorem bounds (i : Bool) (s : Finset Good) :
    score i s ≤ 4 ∧ (s.card = 0 → score i s = 0) ∧ (s.card = 1 → score i s = 2) ∧
    (1 ≤ s.card → 2 ≤ score i s) ∧ (2 ≤ s.card → 3 ≤ score i s) ∧
    (3 ≤ s.card → 4 ≤ score i s) := by
  unfold score
  split_ifs <;> omega

/-- When two buyers favor rows and columns respectively and value empty bundles at zero,
singletons at two, favorite pairs and larger bundles at four and other pairs at three, their
values are nonnegative integers and never decrease as goods are added. -/
theorem standard : Standard v := by
  refine ⟨by simp [v,score], ?_, fun _ _ => Nat.cast_nonneg _, fun _ _ => ⟨_,rfl⟩⟩
  intro i s t h
  by_cases eq : s = t
  · rw [eq]
  have lt := card_lt_card (show s ⊂ t from ⟨h,fun ts => eq (Subset.antisymm h ts)⟩)
  apply Nat.cast_le.mpr
  unfold score
  split_ifs <;> omega

private theorem submodular_score (i : Bool) (s t : Finset Good) :
    score i (s ∩ t) + score i (s ∪ t) ≤ score i s + score i t := by
  by_cases st : s ⊆ t
  · rw [inter_eq_left.mpr st, union_eq_right.mpr st]
  by_cases ts : t ⊆ s
  · rw [inter_eq_right.mpr ts, union_eq_left.mpr ts, add_comm]
  have ls : (s ∩ t).card < s.card :=
    card_lt_card ⟨inter_subset_left, fun h => st (h.trans inter_subset_right)⟩
  have lt : (s ∩ t).card < t.card :=
    card_lt_card ⟨inter_subset_right, fun h => ts (h.trans inter_subset_left)⟩
  obtain ⟨cap,zero,one,_⟩ := bounds i (s ∩ t)
  have unionCap := (bounds i (s ∪ t)).1
  obtain ⟨_,_,_,s₁,s₂,s₃⟩ := bounds i s
  obtain ⟨_,_,_,t₁,t₂,t₃⟩ := bounds i t
  omega

/-- If two buyers of four goods in a square favor rows and columns respectively and each values
the empty bundle at zero, one good at two, a favorite pair or any larger bundle at four and
other pairs at three, both buyers’ values are submodular on all bundles. -/
theorem submodular (i : Bool) : Submodular (v i) := by
  intro s t
  unfold v
  exact_mod_cast submodular_score i s t

/-- For either buyer in the four-good square with values zero for nothing, two for singles,
four for favorite pairs or larger bundles and three for other pairs, adding a good outside two
nested bundles increases value no more for the larger bundle than for the smaller. -/
theorem diminishing (i : Bool) {s t : Finset Good} (st : s ⊆ t) {x : Good} (xt : x ∉ t) :
    v i (insert x t) - v i t ≤ v i (insert x s) - v i s :=
  (submodular i).diminishing st xt

private theorem four {i : Bool} {b : Finset Good} (e : score i b = 4) :
    2 ≤ b.card ∧ (3 ≤ b.card ∨ b ∈ (split i).val) := by
  unfold score at e
  split_ifs at e <;> try contradiction
  exact ⟨by omega, by assumption⟩

private theorem separate {b c : Finset Good} (d : Disjoint b c) :
    score true b + score false c ≤ 7 := by
  have total := card_le_univ (b ∪ c)
  rw [card_union_of_disjoint d, show Fintype.card Good = 4 by decide] at total
  have l := (bounds true b).1
  have r := (bounds false c).1
  by_contra bad
  obtain ⟨lb,bb⟩ := four (i := true) (b := b) (by omega)
  obtain ⟨lc,cc⟩ := four (i := false) (b := c) (by omega)
  exact meet b (bb.resolve_left (by omega)) c (cc.resolve_left (by omega)) d

def sale : Assignment Bool Good := fun x => some x.1

/-- With four goods in a square, if one buyer favors rows and the other columns and each
values favorite pairs at four and other pairs at three, giving each buyer a different row
yields welfare seven. -/
theorem sale_welfare : (∑ i, v i (held sale i)) = 7 := by
  rw [Fintype.sum_bool]
  have score₁ : score true (held sale true) = 4 := by decide
  have score₂ : score false (held sale false) = 3 := by decide
  norm_num [v, score₁, score₂]

/-- With one buyer favoring rows and the other favoring columns,
whole-goods welfare is exactly seven since disjoint pairs cannot both
be favorites. -/
theorem whole : value held v univ = 7 := by
  refine le_antisymm ?_ (sale_welfare.symm.trans_le (assignment_le held v univ sale))
  obtain ⟨a,h⟩ := attains held v univ
  rw [h, Fintype.sum_bool]
  have d : Disjoint (held a true) (held a false) := by
    refine disjoint_left.mpr fun x ht hf => ?_
    have e := (mem_held.mp ht).symm.trans (mem_held.mp hf)
    cases e
  unfold v
  exact_mod_cast separate d

end Crossing
end
end Vohra.Partitions
