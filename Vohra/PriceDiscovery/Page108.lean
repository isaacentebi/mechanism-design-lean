module

public import Vohra.PriceDiscovery.Three
public import Vohra.PriceDiscovery.Ties

@[expose] public section

/-! The table on page 108, including both signs of the perturbation.
Without the second bidder, bidder three can still take the first good
while bidder one gets the second. This matters when ε is positive. -/

namespace Vohra.PriceDiscovery.Page108
open Three Efficiency.TwoGoods Efficiency.Packages Finset
noncomputable section

def bids (x y ε : ℝ) : Profile Bidder :=
  ![menu 1 x (1 + x + y), menu 1 (x + y) (x + y),
    menu (1 + y + ε) (1 + ε) (1 + y + ε)]

def Parameters (x y ε : ℝ) :=
  0 ≤ x ∧ 0 < y ∧ 1 ≤ x + y ∧ -(1 / 2) ≤ ε ∧ ε ≤ 1 / 2

variable {x y ε : ℝ}

/-- The second menu on page 108 satisfies free disposal exactly when x+y is at least one. -/
theorem valid_second_iff : Valid (bids x y ε 1) ↔ 1 ≤ x + y := by
  norm_num [bids, Valid, menu]
  intro h
  linarith

/-- The page 108 menus are normalized, nonnegative and monotone for x nonnegative, y positive,
x+y at least one and the printed perturbation range. -/
theorem valid (h : Parameters x y ε) (i : Bidder) : Valid (bids x y ε i) := by
  obtain ⟨hx,hy,hxy,he,_⟩ := h
  fin_cases i <;> norm_num [bids, Valid, menu] <;> (repeat' constructor) <;> linarith

/-- For these valid parameters the first bidder violates gross substitutes and the other two
satisfy it. -/
theorem substitutes (h : Parameters x y ε) :
    ¬ Substitutes (bids x y ε 0) ∧ Substitutes (bids x y ε 1) ∧ Substitutes (bids x y ε 2) := by
  simp only [substitutes_iff (valid h _).1]
  obtain ⟨_,hy,_,he,_⟩ := h
  norm_num [bids,menu]
  repeat' constructor <;> linarith

/-- If three buyers value the empty bundle at zero and (a, b, both) at (1, x, 1+x+y), (1, x+y,
x+y) and (1+y+ε, 1+ε, 1+y+ε) respectively, with x ≥ 0, y > 0, x+y ≥ 1 and −1/2 ≤ ε ≤ 1/2 and y+ε
> 0, giving a to buyer 3 and b to buyer 2 uniquely maximizes welfare even if goods may be left
unsold. -/
theorem unique (h : Parameters x y ε) (hgap : 0 < y + ε) :
    ∀ r, EfficientAt (bids x y ε) r ↔ r = sale := by
  apply unique_sale (valid h)
  · obtain ⟨hx,hy,hxy,he,_⟩ := h
    intro i
    fin_cases i <;> norm_num [bids,menu] <;> linarith
  · obtain ⟨hx,hy,hxy,he,_⟩ := h
    intro i j hij hpair
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num at hpair <;>
      norm_num [bids,menu] <;> linarith

/-- In the valid page 108 family the advertised split has value 1+x+2y+ε, irrespective of
optimality. -/
theorem split_total (h : Parameters x y ε) :
    total (bids x y ε) sale = 1 + x + 2 * y + ε := by
  rw [sale_total (valid h)]
  norm_num [bids,menu]
  ring

/-- If three buyers value the empty bundle at zero and (a, b, both) at (1, x, 1+x+y), (1, x+y,
x+y) and (1+y+ε, 1+ε, 1+y+ε) respectively, with x ≥ 0, y > 0, x+y ≥ 1 and −1/2 ≤ ε ≤ 1/2, giving
a to buyer 3 and b to buyer 2 maximizes welfare with unsold goods allowed exactly when y+ε ≥ 0
and ties giving both to buyer 1 exactly when y+ε = 0. -/
theorem split_iff (h : Parameters x y ε) :
    (EfficientAt (bids x y ε) sale ↔ 0 ≤ y + ε) ∧
    (total (bids x y ε) sale = total (bids x y ε) (together w) ↔ y + ε = 0) := by
  have hw : total (bids x y ε) (together w) = 1 + x + y := together_total (valid h)
  constructor
  · constructor
    · intro he
      have hh : total (bids x y ε) (together w) ≤ total (bids x y ε) sale := he (together w)
      linarith [split_total h]
    · intro hgap
      apply efficient_sale (valid h)
      · obtain ⟨hx,hy,hxy,he,_⟩ := h
        intro i
        fin_cases i <;> norm_num [bids,menu] <;> linarith
      · obtain ⟨hx,hy,hxy,he,_⟩ := h
        intro i j hij hpair
        fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num at hpair <;>
          norm_num [bids,menu] <;> linarith
  · rw [split_total h,hw]
    constructor <;> intro he <;> linarith

/-- In the valid page 108 family, removing bidder two gives welfare 1+x+y plus the positive
part of ε, while removing bidder three always gives 1+x+y. -/
theorem leave_one_out (h : Parameters x y ε) :
    value bundle (bids x y ε) (univ.erase 1) = 1 + x + y + max 0 ε ∧
    value bundle (bids x y ε) (univ.erase 2) = 1 + x + y := by
  have hv := valid h
  obtain ⟨hx,hy,hxy,he,_⟩ := h
  constructor
  · apply pair_value (i := 0) (j := 2) (by decide) (by decide) (hv 2)
    · rintro ⟨_|_,_|_⟩ <;> norm_num [bids,menu,other] <;>
        linarith [le_max_left 0 ε,le_max_right 0 ε]
    · rcases le_total ε 0 with hε | hε
      · exact ⟨both,by norm_num [bids,menu,other,max_eq_left hε]⟩
      · exact ⟨right,by norm_num [bids,menu,other,max_eq_right hε]; ring⟩
  · apply pair_value (i := 0) (j := 1) (by decide) (by decide) (hv 1)
    · rintro ⟨_|_,_|_⟩ <;> norm_num [bids,menu,other] <;> linarith
    · exact ⟨both,by norm_num [bids,menu,other]⟩

/-- If three buyers value the empty bundle at zero and (a, b, both) at (1, x, 1+x+y), (1, x+y,
x+y) and (1+y+ε, 1+ε, 1+y+ε) respectively, with x ≥ 0, y > 0, x+y ≥ 1 and −1/2 ≤ ε ≤ 1/2 and y+ε
≥ 0, giving a to buyer 3 and b to buyer 2 yields VCG charges of 0, x+max(0,−ε) and 1 in buyer
order with unsold goods allowed. -/
theorem payments (h : Parameters x y ε) (hgap : 0 ≤ y + ε) :
    charge (bids x y ε) sale 0 = 0 ∧
    charge (bids x y ε) sale 1 = x + max 0 (-ε) ∧
    charge (bids x y ε) sale 2 = 1 := by
  obtain ⟨h0,h1,h2⟩ := charge_at_sale (valid h) ((split_iff h).1.mpr hgap)
  rw [(leave_one_out h).1] at h1
  rw [(leave_one_out h).2] at h2
  refine ⟨h0,h1.trans ?_,h2.trans ?_⟩
  · rcases le_total ε 0 with he | he
    · rw [max_eq_left he,max_eq_right (neg_nonneg.mpr he)]
      norm_num [bids,menu]
      ring
    · rw [max_eq_right he,max_eq_left (neg_nonpos.mpr he)]
      norm_num [bids,menu]
  · norm_num [bids,menu]

abbrev exampleBids := bids 1 1 (1 / 2)

private theorem parameters : Parameters 1 1 (1 / 2) := by norm_num [Parameters]

/-- At x=y=1 and ε=1/2, when three buyers value nothing at zero and (a, b, both) at (1, 1, 3),
(1, 2, 2) and (5/2, 3/2, 5/2), the unique efficient split gives a to buyer 3 and b to buyer 2,
whose VCG charge is 1 instead of the printed 1/2 because welfare falls from 9/2 to 7/2 without
them. -/
theorem wrong_payment :
    (∀ i, Valid (exampleBids i)) ∧
    (¬ Substitutes (exampleBids 0) ∧ Substitutes (exampleBids 1) ∧ Substitutes (exampleBids 2)) ∧
    (∀ r, EfficientAt exampleBids r ↔ r = sale) ∧
    value bundle exampleBids univ = 9 / 2 ∧
    value bundle exampleBids (univ.erase 1) = 7 / 2 ∧
    charge exampleBids sale 1 = 1 ∧ charge exampleBids sale 1 ≠ 1 - 1 / 2 ∧
    charge exampleBids sale 2 = 1 := by
  have hu := unique parameters (by norm_num)
  have he := (efficient_sum ((hu sale).mpr rfl)).trans (split_total parameters)
  have hc := payments parameters (by norm_num)
  refine ⟨valid parameters,substitutes parameters,hu,?_,?_,?_,?_,hc.2.2⟩
  · exact he.trans (by norm_num)
  · exact (leave_one_out parameters).1.trans (by norm_num)
  · exact hc.2.1.trans (by norm_num)
  · rw [hc.2.1]
    norm_num

/-- At x=y=1 and ε=1/2, bidder three demands the empty bundle along the entire constant
VCG path despite the price of a staying at one, because the empty bundle costs −3/2. -/
theorem negative_quote :
    PostedVCG (ties (fun _ => 0)) exampleBids sale ∧
    ∀ t, ties (fun _ => 0) exampleBids t 1 right = 1 ∧
      ties (fun _ => 0) exampleBids t 1 noneB = -1 ∧
      ties (fun _ => 0) exampleBids t 2 left = 1 ∧
      ties (fun _ => 0) exampleBids t 2 noneB = -(3 / 2) ∧
      Demand (exampleBids 2) (ties (fun _ => 0) exampleBids t 2) noneB := by
  have h := ties_implement (c := fun _ => 0) rfl exampleBids
  have he := (wrong_payment.2.2.1 _).mp h.1
  rw [he] at h
  obtain ⟨_,_,_,hv,hv',_⟩ := wrong_payment
  have hv'' : value bundle exampleBids (univ.erase 2) = 3 :=
    (leave_one_out parameters).2.trans (by norm_num)
  refine ⟨h,fun t => ⟨?_,?_,?_,?_,all_demanded _ _ _ _ _⟩⟩ <;>
    simp only [ties,marginal,hv,hv',hv''] <;> norm_num [exampleBids,bids,menu]

/-- At x=1, y=1/10 and ε=−1/2, when three buyers value nothing at zero and (a, b, both) at (1,
1, 21/10), (1, 11/10, 11/10) and (3/5, 1/2, 3/5), giving a to buyer 3 and b to buyer 2 yields
total value 17/10, below the 21/10 from giving both to buyer 1. -/
theorem wrong_allocation :
    let v := bids 1 (1 / 10) (-1 / 2)
    (∀ i, Valid (v i)) ∧ total v sale = 17 / 10 ∧ total v (together w) = 21 / 10 ∧
      ¬ EfficientAt v sale := by
  have h : Parameters 1 (1/10) (-1/2) := by norm_num [Parameters]
  let v := bids 1 (1 / 10) (-1 / 2)
  have hs : total v sale = 17 / 10 := (split_total h).trans (by norm_num)
  have ht : total v (together w) = 21 / 10 := (together_total (valid h)).trans (by
    norm_num [bids,menu])
  refine ⟨valid h,hs,ht,fun he => ?_⟩
  have hh : total v (together w) ≤ total v sale := he (together w)
  linarith

end
end Vohra.PriceDiscovery.Page108
