module

public import Vohra.Efficiency.TwoGoods

@[expose] public section

/-! A family of two profiles for Theorem 5.6.1. The first bidder has
a positive complementarity premium. Only the third bidder changes, by
adding the same amount to the value of each nonempty bundle. -/

namespace Vohra.Efficiency.TwoGoods
open Finset Packages
noncomputable section

abbrev Allocation (I : Type) := Option I × Option I
abbrev Profile (I : Type) := I → Bundle → ℝ

structure Trio (I : Type) where
  one : I
  two : I
  three : I
  ot : one ≠ two
  oh : one ≠ three
  th : two ≠ three

structure Premium where
  a : ℝ
  b : ℝ
  y : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hy : 0 < y

variable {I : Type} [DecidableEq I]

def bundle (r : Allocation I) (i : I) : Bundle :=
  (decide (r.1 = some i), decide (r.2 = some i))

def split (w : Trio I) : Allocation I := (some w.three, some w.two)
def together (w : Trio I) : Allocation I := (some w.one, some w.one)

def Premium.first (u : Premium) := menu u.a u.b (u.a + u.b + u.y)
def Premium.second (u : Premium) := menu 0 (u.b + u.y) (u.b + u.y)
def Premium.third (u : Premium) (d : ℝ) :=
  menu (u.a + u.y / 2 + d) d (u.a + u.y / 2 + d)

def profile (w : Trio I) (u : Premium) (d : ℝ) : Profile I :=
  fun i => if i = w.one then u.first else if i = w.two then u.second else
    if i = w.three then u.third d else fun _ => 0

variable (w : Trio I) (u : Premium) {d : ℝ}

@[simp] theorem profile_one (d : ℝ) : profile w u d w.one = u.first := by simp [profile]
@[simp] theorem profile_two (d : ℝ) : profile w u d w.two = u.second := by simp [profile, w.ot.symm]
@[simp] theorem profile_three (d : ℝ) : profile w u d w.three = u.third d := by
  simp [profile, w.oh.symm, w.th.symm]

/-- In the two-good profile with three distinct bidders, nonnegative base values a and b,
positive pair premium y and nonnegative shift d for bidder three, every bidder assigns the
empty bundle zero value and adding goods never lowers value. -/
theorem profile_valid (hd : 0 ≤ d) (i : I) : Valid (profile w u d i) := by
  have := u.ha
  have := u.hb
  have := u.hy
  unfold profile
  split_ifs <;> simp [Valid, Premium.first, Premium.second, Premium.third, menu] <;>
    (repeat' constructor) <;> linarith

/-- In the two-good profile with three distinct bidders, nonnegative base values a and b,
positive pair premium y and nonnegative shift d for bidder three, every bidder except possibly
the first satisfies gross substitutes. -/
theorem others_substitutes (hd : 0 ≤ d) (i : I) (h : i ≠ w.one) : Substitutes (profile w u d i) := by
  simp only [profile, ite_eq_right h]
  split_ifs
  · exact menu_substitutes (by simp)
  · exact menu_substitutes (by linarith)
  · exact (substitutes_iff rfl).mpr (by simp)

variable [Fintype I]

theorem three_terms (r : Allocation I) (d : ℝ) :
    ∑ i, profile w u d i (bundle r i) =
      u.first (bundle r w.one) + u.second (bundle r w.two) + u.third d (bundle r w.three) := by
  let s : Finset I := {w.one, w.two, w.three}
  have eq : ∑ i ∈ s, profile w u d i (bundle r i) = ∑ i, profile w u d i (bundle r i) := by
    refine sum_subset (subset_univ s) ?_
    intro i _ k
    simp [s] at k
    simp [profile, k.1, k.2.1, k.2.2]
  rw [← eq]
  simp [s, w.ot, w.oh, w.th, add_assoc]

private theorem menu_bits (a b c : ℝ) (i j : Bool) :
    menu a b c (i, j) = if i then (if j then c else a) else (if j then b else 0) := by
  cases i <;> cases j <;> rfl

omit [Fintype I] in
theorem without_three (r : Allocation I) :
    u.first (bundle r w.one) + u.second (bundle r w.two) ≤ u.a + u.b + u.y := by
  have := u.ha
  have := u.hb
  have := u.hy
  by_cases k : r.2 = some w.two
  · simp [Premium.first, Premium.second, bundle, k, w.ot.symm]
    simp [menu_bits]; split_ifs <;> linarith
  · simp [Premium.first, Premium.second, bundle, k]
    simp [menu_bits]; split_ifs <;> linarith

omit [Fintype I] in
theorem without_two (r : Allocation I) (hd : d ≤ u.y / 2) :
    u.first (bundle r w.one) + u.third d (bundle r w.three) ≤ u.a + u.b + u.y := by
  have := u.ha
  have := u.hb
  have := u.hy
  by_cases k : r.1 = some w.three
  · simp [Premium.first, Premium.third, bundle, k, w.oh.symm]
    simp [menu_bits]; split_ifs <;> linarith
  by_cases l : r.2 = some w.three
  · simp [Premium.first, Premium.third, bundle, k, l, w.oh.symm]
    simp [menu_bits]; split_ifs <;> linarith
  · simp [Premium.first, Premium.third, bundle, k, l]
    simp [menu_bits]; split_ifs <;> linarith

/-- In the finite two-good profile with three distinct bidders, nonnegative base values a and
b and positive pair premium y, if bidder three’s shift d is at most half the premium, removing
either bidder two or bidder three leaves maximum welfare a + b + y. -/
theorem value_without (hd : d ≤ u.y / 2) :
    value bundle (profile w u d) (univ.erase w.two) = u.a + u.b + u.y ∧
    value bundle (profile w u d) (univ.erase w.three) = u.a + u.b + u.y := by
  have remove (i : I) (r : Allocation I) :
      ∑ j ∈ univ.erase i, profile w u d j (bundle r j) =
        (∑ j, profile w u d j (bundle r j)) - profile w u d i (bundle r i) :=
    eq_sub_iff_add_eq.mpr (sum_erase_add _ _ (mem_univ i))
  have witness (i : I) (hi : w.one ≠ i) :
      u.a + u.b + u.y ≤ value bundle (profile w u d) (univ.erase i) := by
    have e := assignment_le bundle (profile w u d) (univ.erase i) (together w)
    rw [remove, three_terms] at e
    have zero : profile w u d i (bundle (together w) i) = 0 := by
      simp only [profile]
      split_ifs <;> simp [bundle, together, hi, Premium.first, Premium.second, Premium.third, menu]
    rw [zero] at e
    simpa [together, bundle, w.oh, w.ot, Premium.first, Premium.second,
      Premium.third, menu] using e
  constructor
  · refine le_antisymm ?_ (witness _ w.ot)
    obtain ⟨r, hr⟩ := attains bundle (profile w u d) (univ.erase w.two)
    rw [hr, remove, three_terms, profile_two]
    linarith [without_two w u r hd]
  · refine le_antisymm ?_ (witness _ w.oh)
    obtain ⟨r, hr⟩ := attains bundle (profile w u d) (univ.erase w.three)
    rw [hr, remove, three_terms, profile_three]
    linarith [without_three w u r]

def EfficientAt (v : Profile I) (r : Allocation I) :=
  ∀ s, ∑ i, v i (bundle s i) ≤ ∑ i, v i (bundle r i)

def charge (v : Profile I) (r : Allocation I) (i : I) :=
  value bundle v (univ.erase i) - ∑ j ∈ univ.erase i, v j (bundle r j)

theorem split_sum (d : ℝ) :
    ∑ i, profile w u d i (bundle (split w) i) = (u.b + u.y) + (u.a + u.y / 2 + d) := by
  rw [three_terms]
  simp [split, bundle, w.oh.symm, w.ot.symm, w.th, w.th.symm, Premium.first,
    Premium.second, Premium.third, menu]

/-- In the finite two-good profile with three distinct bidders, nonnegative base values a and
b, positive pair premium y and bidder three’s shift d between zero and half the premium
inclusive, every efficient allocation gives the first good to bidder three and the second to
bidder two. -/
theorem forced_split (lo : 0 ≤ d) (hi : d ≤ u.y / 2) {r : Allocation I}
    (h : EfficientAt (profile w u d) r) : r = split w := by
  have cmp := h (split w)
  rw [split_sum, three_terms] at cmp
  have := u.hy
  have := u.ha
  apply Prod.ext
  · change r.1 = some w.three
    by_contra e
    have small : u.third d (bundle r w.three) ≤ d := by
      simp [Premium.third, bundle, e, menu_bits]
      split <;> linarith
    linarith [without_three w u r]
  · change r.2 = some w.two
    by_contra e
    have small : u.second (bundle r w.two) = 0 := by
      simp [Premium.second, bundle, e, menu_bits]
    linarith [without_two w u r hi]

/-- With complementary first-bidder values, each profile has the same
unique efficient sale and same third-bidder charge, but bidder two's
pivot charge changes by exactly the shift in the third bidder's value. -/
theorem forced_prices (lo : 0 ≤ d) (hi : d ≤ u.y / 2) {r : Allocation I}
    (h : EfficientAt (profile w u d) r) :
    r = split w ∧ charge (profile w u d) r w.two = u.b + u.y / 2 - d ∧
      charge (profile w u d) r w.three = u.a := by
  have f := forced_split w u lo hi h
  subst r
  have e (i : I) :
      ∑ j ∈ univ.erase i, profile w u d j (bundle (split w) j) =
        (∑ j, profile w u d j (bundle (split w) j)) -
          profile w u d i (bundle (split w) i) :=
    eq_sub_iff_add_eq.mpr (sum_erase_add _ _ (mem_univ i))
  refine ⟨rfl, ?_, ?_⟩
  · rw [charge, (value_without w u hi).1, e, split_sum, profile_two]
    simp [split, Premium.second, menu, bundle, w.th.symm]
    ring
  · rw [charge, (value_without w u hi).2, e, split_sum, profile_three]
    simp [split, Premium.third, menu, bundle, w.th]

end
end Vohra.Efficiency.TwoGoods
