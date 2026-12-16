module

public import Vohra.Items.Equilibrium

@[expose] public section

/-! Section 5.5. We prove the existence and order of least item prices,
and deduce the substitutes inequalities from welfare submodularity.
The payoffs and core are those of the bundle assignment program. -/

namespace Vohra.Items
open Finset Efficiency.Packages
noncomputable section

variable {I G : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {v : I → Val G} {s t : Finset I} {p q : Prices G}

def Clears (v : I → Val G) (s : Finset I) (p : Prices G) :=
  0 ≤ p ∧ bound v s p = value held v s

def Least (v : I → Val G) (s : Finset I) (p : Prices G) :=
  IsLeast {q | Clears v s q} p

/-- Under gross substitutes, if one buyer set contains another, taking
the lower of the two prices on each good clears the smaller market
and taking the higher clears the larger market. -/
theorem lattice (gs : ∀ i, Substitutes (v i)) (st : s ⊆ t)
    (a : Clears v s p) (b : Clears v t q) : Clears v s (p ⊓ q) ∧ Clears v t (p ⊔ q) := by
  have cmp := joint_submodular gs s t p q
  rw [inter_eq_left.mpr st, union_eq_right.mpr st, a.2, b.2] at cmp
  have small : 0 ≤ p ⊓ q := le_inf a.1 b.1
  have large : 0 ≤ p ⊔ q := a.1.trans le_sup_left
  have lo := weak_dual v s small
  have hi := weak_dual v t large
  exact ⟨⟨small, by linarith⟩, ⟨large, by linarith⟩⟩

/-- For finitely many buyers with real gross-substitutes values for all bundles of finitely many
goods, any group has one lowest nonnegative price list for all items at once among prices giving
everyone a best bundle by value minus cost and leaving unsold goods free. -/
theorem least_exists (gs : ∀ i, Substitutes (v i)) (s : Finset I) :
    ∃ p, Least v s p := by
  obtain ⟨b, hb, e⟩ := exact_prices (s := s) (fun i _ => gs i)
  let box := Set.Icc (0 : Prices G) b ∩ {q | bound v s q = value held v s}
  have compact : IsCompact box := isCompact_Icc.inter_right
    (isClosed_eq (bound_continuous v s) continuous_const)
  have ne : box.Nonempty := ⟨b, ⟨hb, le_rfl⟩, e⟩
  have cont : Continuous fun q : Prices G => ∑ x, q x :=
    continuous_finsetSum _ (fun x _ => continuous_apply x)
  obtain ⟨p, hp, best⟩ := compact.exists_isMinOn ne cont.continuousOn
  have a : Clears v s p := ⟨hp.1.1, hp.2⟩
  refine ⟨p, a, ?_⟩
  intro q hq
  have l := (lattice gs (Subset.refl s) a hq).1
  have k : p ⊓ q ∈ box := ⟨⟨l.1, inf_le_left.trans hp.1.2⟩, l.2⟩
  have cmp (i : G) (_ : i ∈ univ) : (p ⊓ q) i ≤ p i := inf_le_left (a := p) (b := q) i
  have eq := le_antisymm (sum_le_sum cmp) (best k)
  intro x
  exact (((sum_eq_sum_iff_of_le cmp).mp eq x (mem_univ x)).symm.trans_le
    (inf_le_right (a := p) (b := q) x))

/-- For finitely many buyers with real gross-substitutes values for all bundles of finitely many
goods, adding buyers while keeping existing values fixed cannot lower any item’s least
nonnegative clearing price when buyers maximize value minus cost and unsold goods are free. -/
theorem least_mono (gs : ∀ i, Substitutes (v i)) (st : s ⊆ t)
    (a : Least v s p) (b : Least v t q) : p ≤ q :=
  (a.2 (lattice gs st a.1 b.1).1).trans inf_le_right

/-- For finitely many buyers with real gross-substitutes values for all bundles of finitely many
goods assignable at most once each, the maximum total values for two buyer groups sum to at
least the sum of the maxima for their union and intersection. -/
theorem welfare_submodular (gs : ∀ i, Substitutes (v i)) (s t : Finset I) :
    value held v (s ∩ t) + value held v (s ∪ t) ≤ value held v s + value held v t := by
  obtain ⟨p, hp, ep⟩ := exact_prices (s := s) (fun i _ => gs i)
  obtain ⟨q, hq, eq⟩ := exact_prices (s := t) (fun i _ => gs i)
  rw [← ep, ← eq]
  exact (add_le_add (weak_dual v _ (le_inf hp hq))
    (weak_dual v _ (hp.trans le_sup_left))).trans (joint_submodular gs s t p q)

/-- (Theorem 5.5.1) For finitely many buyers with real values for all bundles of finitely many
goods, if demand by value minus cost satisfies gross substitutes and each good can be sold once
or left unsold, removing any group reduces maximum welfare by at least the sum of the losses
from removing each member alone. -/
theorem substitutes_asc (gs : ∀ i, Substitutes (v i)) : ASC held v := by
  have drop (r : Finset I) :
      ∑ i ∈ r, marginal held v i ≤ value held v univ - value held v (univ \ r) := by
    induction r using Finset.induction_on with
    | empty => simp
    | @insert i r hi ih =>
      have u : (univ \ r) ∪ univ.erase i = univ := by
        ext j
        by_cases k : j = i <;> simp [k, hi]
      have m : (univ \ r) ∩ univ.erase i = univ \ insert i r := by
        ext j
        simp [not_or, and_comm]
      have h := welfare_submodular gs (univ \ r) (univ.erase i)
      rw [u, m] at h
      rw [sum_insert hi, marginal]
      linarith
  intro s
  simpa using drop (univ \ s)

/-- For finitely many buyers with nonnegative gross-substitutes values for all bundles of
finitely many goods assignable at most once each, if groups can share their best total value
with the seller and earn zero alone, giving each buyer the welfare lost by removing them
uniquely minimizes the seller’s share in the core. -/
theorem substitutes_core (gs : ∀ i, Substitutes (v i)) (nn : ∀ i b, 0 ≤ v i b) :
    Core held v (marginal held v) (balance held v (marginal held v)) ∧
    ∀ u r, Core held v u r → balance held v (marginal held v) ≤ r ∧
      (balance held v (marginal held v) = r ↔ u = marginal held v) :=
  minimum_seller nn (substitutes_asc gs)

end
end Vohra.Items
