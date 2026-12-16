module

public import Vohra.FiniteBargain.Posted
public import Vohra.FiniteBargain.Prices
public import Vohra.FiniteBargain.Ties

@[expose] public section

/-! On the common integer grid, ex-post participation and exact balance
can be kept throughout the comparison of Bayesian and dominant-strategy
truthfulness. -/

namespace Vohra.FiniteBargain.Grid
open Exchange Finset
noncomputable section

variable (m : ℕ) [NeZero m]

/-- With independent uniform costs and values from 1 through m, efficient Bayesian truthful, exactly balanced trade with ex-post participation and zero transfers without trade exists precisely when m is at most five. -/
theorem bayesian_ex_post_iff :
    (∃ x z, Efficient (cost m) (value m) x ∧
      Bayesian (uniform m) (uniform m) (cost m) (value m) x x (-z) z ∧
      Voluntary (cost m) (value m) x x (-z) z ∧ (∀ s b, x s b = 0 → z s b = 0)) ↔ m ≤ 5 := by
  constructor
  · rintro ⟨x,z,hx,ht,hi,_⟩
    exact (balance_iff m).mp ⟨x,hx,hx.feasible,z,ht,hi.participation _ _⟩
  intro h
  exact ⟨strict m,payment m,strict_efficient _ _,payment_bayesian m h,
    payment_voluntary m h,payment_no_sale m⟩

/-- On the common integer grid with at least four types, no single price covers both the gain from 1 to 2 and the gain from m−1 to m. -/
theorem no_price (h : 4 ≤ m) : ¬ ∃ z, Covers (cost m) (value m) z := by
  rintro ⟨z,hz⟩
  let i : Fin m := ⟨1,by omega⟩
  have large : (4 : ℝ) ≤ m := by exact_mod_cast h
  have c1 : cost m (0 : Fin m).rev = 1 := by rw [reverse_cost,Fin.rev_rev]; simp [value]
  have v2 : value m i = 2 := by norm_num [value,i]
  have ctop : cost m i = (m : ℝ) - 1 := by simp [cost,i]
  have top : value m (0 : Fin m).rev = m := by rw [← reverse_cost]; simp [cost]
  have low := (hz (0 : Fin m).rev i (by rw [c1,v2]; norm_num)).2
  have high := (hz i (0 : Fin m).rev (by rw [ctop,top]; linarith)).1
  linarith

/-- On the common grid from 1 through m, some efficient dominant-strategy truthful, ex-post voluntary rule without statewise subsidy exists exactly when m is at most three. -/
theorem dominant_iff :
    (∃ x, Efficient (cost m) (value m) x ∧ Statewise (cost m) (value m) x) ↔ m ≤ 3 := by
  constructor
  · intro h
    by_contra! hbig
    exact no_price m hbig (statewise_iff_posted.mp h)
  intro h
  exact statewise_iff_balanced.mpr ⟨strict m,payment m,strict_efficient _ _,
    payment_dominant m h,payment_voluntary m (by omega)⟩

/-- With independent uniform costs and values from 1 through 4 or 5, Bayesian truth permits efficient trade with ex-post participation and exact balance and dominant strategies preclude it. -/
theorem four_or_five (lo : 4 ≤ m) (hi : m ≤ 5) :
    (∃ x z, Efficient (cost m) (value m) x ∧
      Bayesian (uniform m) (uniform m) (cost m) (value m) x x (-z) z ∧
      Voluntary (cost m) (value m) x x (-z) z) ∧
    ¬ ∃ x, Efficient (cost m) (value m) x ∧ Statewise (cost m) (value m) x := by
  obtain ⟨x,z,hx,ht,hv,_⟩ := (bayesian_ex_post_iff m).mpr hi
  exact ⟨⟨x,z,hx,ht,hv⟩,fun h => by have := (dominant_iff m).mp h; omega⟩

/-- On the five-type independent uniform grid, an efficient Bayesian truthful interim-voluntary rule avoids expected subsidy exactly when it never trades on ties. -/
theorem five_no_ties {x : Sheet (Fin 5) (Fin 5)} (hx : Efficient (cost 5) (value 5) x) :
    Funded (uniform 5) (uniform 5) (cost 5) (value 5) x ↔ x = strict 5 := by
  constructor
  · intro h
    have le := (balance_ties_iff 5 (by decide) hx).mp ((funded_iff_balanced _ _).mp h)
    norm_num [tieRate] at le
    have zero : ∑ i, x i i.rev = 0 := le_antisymm (by linarith)
      (sum_nonneg fun i _ => (hx.feasible i _).1)
    funext s b
    rw [strict_eq]
    rcases lt_trichotomy s.rev b with hlt | eq | hgt
    · rw [ite_eq_left hlt]
      exact hx.sell s b (by rw [reverse_cost]; exact value_order 5 hlt)
    · subst b
      rw [ite_eq_right (lt_irrefl _)]
      exact (sum_eq_zero_iff_of_nonneg (fun i _ => (hx.feasible i i.rev).1)).mp zero _ (mem_univ _)
    rw [ite_eq_right hgt.not_gt]
    exact hx.keep s b (by rw [reverse_cost]; exact value_order 5 hgt)
  rintro rfl
  exact (funded_iff_balanced _ _).mpr ⟨hx.feasible,payment 5,payment_bayesian 5 (by decide),
    (payment_voluntary 5 (by decide)).participation _ _⟩

end
end Vohra.FiniteBargain.Grid
