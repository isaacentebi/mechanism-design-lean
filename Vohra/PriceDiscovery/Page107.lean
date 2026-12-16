module

public import Vohra.PriceDiscovery.Three

@[expose] public section

/-! Section 5.6 opens with a three-bidder example for which the
advertised allocation and VCG payments do hold over the whole interval. -/

namespace Vohra.PriceDiscovery.Page107
open Three Efficiency.TwoGoods Efficiency.Packages Finset
noncomputable section

def bids (ε : ℝ) : Profile Bidder :=
  ![menu 2 3 8, menu 1 5 6, menu (4 + ε) (1 + ε) (4 + ε)]

variable {ε : ℝ}

/-- Throughout the page 107 interval all menus are normalized, nonnegative and monotone. -/
theorem valid (h : ε ∈ Set.Icc (-(1 / 2)) (1 / 2)) (i : Bidder) : Valid (bids ε i) := by
  obtain ⟨hl,hu⟩ := h
  fin_cases i <;> norm_num [bids, Valid, menu]
  repeat' constructor <;> linarith

/-- Across the page 107 interval only the first bidder violates gross substitutes. -/
theorem substitutes (h : ε ∈ Set.Icc (-(1 / 2)) (1 / 2)) :
    ¬ Substitutes (bids ε 0) ∧ Substitutes (bids ε 1) ∧ Substitutes (bids ε 2) := by
  simp only [substitutes_iff (valid h _).1]
  obtain ⟨hl,hu⟩ := h
  norm_num [bids,menu]
  linarith

/-- If three buyers value the empty bundle at zero and (a, b, both) at (2, 3, 8), (1, 5, 6) and
(4+ε, 1+ε, 4+ε) respectively, with −1/2 ≤ ε ≤ 1/2, giving a to buyer 3 and b to buyer 2 uniquely
maximizes welfare even if goods may be left unsold. -/
theorem unique (h : ε ∈ Set.Icc (-(1 / 2)) (1 / 2)) :
    ∀ r, EfficientAt (bids ε) r ↔ r = sale := by
  apply unique_sale (valid h)
  · obtain ⟨hl,hu⟩ := h
    intro i
    fin_cases i <;> norm_num [bids,menu] <;> linarith
  · obtain ⟨hl,hu⟩ := h
    intro i j hij hpair
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num at hpair <;>
      norm_num [bids,menu] <;> linarith

/-- If three buyers value the empty bundle at zero and (a, b, both) at (2, 3, 8), (1, 5, 6) and
(4+ε, 1+ε, 4+ε) respectively, with −1/2 ≤ ε ≤ 1/2, maximum welfare with unsold goods allowed is
9+ε and falls to 8 if either buyer 2 or buyer 3 is removed. -/
theorem welfare (h : ε ∈ Set.Icc (-(1 / 2)) (1 / 2)) :
    value bundle (bids ε) univ = 9 + ε ∧
    value bundle (bids ε) (univ.erase 1) = 8 ∧
    value bundle (bids ε) (univ.erase 2) = 8 := by
  have he := (unique h sale).mpr rfl
  have hv := valid h
  obtain ⟨hl,hu⟩ := h
  refine ⟨(efficient_sum he).trans ((sale_total hv).trans ?_),?_,?_⟩
  · norm_num [bids,menu]
    ring
  · apply pair_value (i := 0) (j := 2) (by decide) (by decide) (hv 2)
    · rintro ⟨_|_,_|_⟩ <;> norm_num [bids,menu,other] <;> linarith
    · exact ⟨both,by norm_num [bids,menu,other]⟩
  · apply pair_value (i := 0) (j := 1) (by decide) (by decide) (hv 1)
    · rintro ⟨_|_,_|_⟩ <;> norm_num [bids,menu,other]
    · exact ⟨both,by norm_num [bids,menu,other]⟩

/-- If three buyers value the empty bundle at zero and (a, b, both) at (2, 3, 8), (1, 5, 6) and
(4+ε, 1+ε, 4+ε) respectively, with −1/2 ≤ ε ≤ 1/2, giving a to buyer 3 and b to buyer 2 yields
VCG charges of 0, 4−ε and 3 in buyer order when goods may be left unsold. -/
theorem payments (h : ε ∈ Set.Icc (-(1 / 2)) (1 / 2)) :
    charge (bids ε) sale 0 = 0 ∧ charge (bids ε) sale 1 = 4 - ε ∧ charge (bids ε) sale 2 = 3 := by
  obtain ⟨h0,h1,h2⟩ := charge_at_sale (valid h) ((unique h _).mpr rfl)
  rw [(welfare h).2.1] at h1
  rw [(welfare h).2.2] at h2
  refine ⟨h0,h1.trans ?_,h2.trans ?_⟩ <;> norm_num [bids,menu]
  ring

end
end Vohra.PriceDiscovery.Page107
