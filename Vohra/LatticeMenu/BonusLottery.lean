module

public import Vohra.LatticeMenu.Complements
public import Vohra.LatticeMenu.Lotteries

@[expose] public section

/-! The product bonus must be averaged over realizations before taking
expected utility. Its mean can depend on the correlation between the goods. -/

namespace Vohra.LatticeMenu.Complements
open IC Finset
noncomputable section
variable {S : Type} [Fintype S] (D : Law S)

def bonus (x : T → S → Bundle) (r : T) : ℝ :=
  ∑ s, D.weight r s * ((x r s).1.val * (x r s).2.val)

/-- For each report under any finite lottery over the two-good square, the expected product bonus is
bounded by the expected share of each good. -/
theorem bonus_le (x : T → S → Bundle) (r : T) :
    bonus D x r ≤ (D.mean x r).1.val ∧ bonus D x r ≤ (D.mean x r).2.val := by
  constructor
  · exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (x r s).1.property.1 (x r s).2.property.2) (D.nonneg r s)
  · exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (x r s).2.property.1 (x r s).1.property.2) (D.nonneg r s)

/-- For these complementary values under any finite lottery, expected utility equals the value of
the mean shares at the two unit values plus the expected product bonus less the expected charge. -/
theorem utility_formula (x : T → S → Bundle) (P : T → S → ℝ) (t r : T) :
    D.utility worth x P t r = first t * (D.mean x r).1.val + itemB t * (D.mean x r).2.val +
      bonus D x r - D.bill P r := by
  simp only [Law.utility, worth, bonus, Law.mean, Law.share, Law.bill, mul_sub, sum_sub_distrib,
    mul_add, sum_add_distrib, mul_sum]
  simp only [mul_left_comm]

/-- With the three equally likely complementary types, any truthful voluntary lottery over
fractional bundles earns at most 8, or 23/3 if its mean bundles are nondecreasing. -/
theorem lottery_bounds (x : T → S → Bundle) (P : T → S → ℝ)
    (ht : ∀ t r, D.utility worth x P t r ≤ D.utility worth x P t t)
    (hr : ∀ t, 0 ≤ D.utility worth x P t t) :
    revenue (D.bill P) ≤ 8 ∧ (Monotone (D.mean x) → revenue (D.bill P) ≤ 23/3) := by
  apply bonus_bounds (D.mean x)
  rw [objective_formula]
  have h₀ := hr 0
  have h₁ := ht 1 0
  have h₂ := ht 2 1
  norm_num [utility_formula, first, itemB] at h₀ h₁ h₂
  rw [revenue, Fin.sum_univ_three]
  unfold mass
  linarith [(bonus_le D x 0).2, (bonus_le D x 1).1, (bonus_le D x 2).1]

/-- With the complementary types drawn uniformly, arbitrary finite lotteries and contingent bills
attain maximum truthful voluntary revenue 8, or 23/3 with nondecreasing mean bundles, whenever both
displayed whole-good menus are allowed. -/
theorem lottery_loss {realized : Rule → Prop} (hc : realized crossing) (hn : realized nested) :
    IsGreatest (D.revenues worth (fun _ => True) realized) 8 ∧
    IsGreatest (D.revenues worth Monotone realized) (23/3) := by
  obtain ⟨_,hp,hr,he⟩ := crossing_menu
  obtain ⟨hp',hr',he',_⟩ := nested_menu
  constructor
  · refine ⟨he ▸ D.deterministic (allowed := fun _ => True) trivial hc hp hr,?_⟩
    rintro z ⟨x,P,_,_,ht,hi,rfl⟩
    exact (lottery_bounds D x P ht hi).1
  · refine ⟨he' ▸ D.deterministic LatticeMenu.nested_menu.2.1 hn hp' hr',?_⟩
    rintro z ⟨x,P,hm,_,ht,hi,rfl⟩
    exact (lottery_bounds D x P ht hi).2 hm

end
end Vohra.LatticeMenu.Complements
