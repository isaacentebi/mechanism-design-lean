module

public import Vohra.Items.Bidding
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

/-! A self-contained proof that gross substitutes give supporting item
prices. Bidding uses positive increments. Compactness gives exact prices. -/

namespace Vohra.Items
open Finset Efficiency.Packages
noncomputable section

variable {I G : Type} [Fintype G] [DecidableEq G] [DecidableEq I]
  {v : I → Val G} {s : Finset I} {ε : ℝ} {r : Assignment I G} {p : Prices G}

omit [DecidableEq G] in
theorem quote_gap (pos : 0 ≤ ε) (i : I)
    (best : Demand (v i) (quote r p ε i) (held r i)) :
    indirect (v i) p ≤ net (v i) p (held r i) + (Fintype.card G : ℝ) * ε := by
  obtain ⟨d, hd⟩ := demand_exists (v i) p
  rw [← hd.eq]
  have sum : ∑ x ∈ d, quote r p ε i x ≤ (∑ x ∈ d, p x) + (Fintype.card G : ℝ) * ε := by
    calc
      _ ≤ ∑ x ∈ d, (p x + ε) := by
        apply sum_le_sum
        intro x _
        unfold quote
        split <;> simp [pos]
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ d) pos) _
  have actual : ∑ x ∈ held r i, quote r p ε i x = ∑ x ∈ held r i, p x :=
    sum_congr rfl fun x hx => ite_eq_left (mem_held.mp hx)
  have b := best d
  unfold net at b ⊢
  rw [actual] at b
  linarith

variable [Fintype I]

/-- In a finite market with nonnegative prices and increment, if participants hold all goods
with positive prices and each demands their holdings when other goods cost one increment more,
the item price bound is at most their maximum welfare plus one increment per participant per
good. -/
theorem approximation (z : Stage v s ε r p) (pos : 0 ≤ ε)
    (done : ∀ i ∈ s, Demand (v i) (quote r p ε i) (held r i)) :
    bound v s p ≤ value held v s + (s.card * (Fintype.card G : ℝ)) * ε := by
  have cmp := sum_le_sum (s := s) (fun i hi => quote_gap pos i (done i hi))
  simp only [net, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at cmp
  have e := z.clear.eq
  unfold bill at e
  unfold bound
  linarith [assignment_le held v s r]

omit [DecidableEq G] [Fintype I] [DecidableEq I] in
theorem bound_continuous (v : I → Val G) (s : Finset I) : Continuous (bound v s) := by
  have one (i : I) : Continuous (indirect (v i)) := by
    exact Continuous.finset_sup'_apply (f := fun t p => net (v i) p t) univ_nonempty
      (fun t _ => continuous_const.sub (continuous_finsetSum _ (fun x _ => continuous_apply x)))
  exact (continuous_finsetSum _ (fun x _ => continuous_apply x)).add
    (continuous_finsetSum _ (fun i _ => one i))

/-- For finitely many goods and buyers, if every participant has real gross-substitutes values
for all bundles, some nonnegative item prices plus the participants’ best payoffs from value
minus price sum to the maximum total value achievable with each item sold at most once. -/
theorem exact_prices (gs : ∀ i ∈ s, Substitutes (v i)) :
    ∃ p : Prices G, 0 ≤ p ∧ bound v s p = value held v s := by
  let ceiling : Prices G := fun _ => ∑ i ∈ s, (indirect (v i) 0 - v i ∅)
  have inside {p r ε} (z : Stage v s ε r p) (pos : 0 ≤ ε) : p ∈ Set.Icc 0 ceiling :=
    ⟨z.nonneg, fun x => (single_le_sum (s := univ) (f := p)
      (fun y _ => z.nonneg y) (mem_univ x)).trans (z.ceiling pos)⟩
  have ne : (Set.Icc (0 : Prices G) ceiling).Nonempty :=
    ⟨0, inside (start v s 0) le_rfl⟩
  obtain ⟨p, hp, best⟩ := isCompact_Icc.exists_isMinOn ne (bound_continuous v s).continuousOn
  refine ⟨p, hp.1, le_antisymm ?_ (weak_dual v s hp.1)⟩
  by_contra! h
  let c := s.card * (Fintype.card G : ℝ)
  let ε := (bound v s p - value held v s) / (c + 1)
  have pc : 0 < c + 1 := by unfold c; positivity
  have pos : 0 < ε := div_pos (sub_pos.mpr h) pc
  obtain ⟨r, q, z, done⟩ := terminal gs pos
  have e : ε * (c + 1) = bound v s p - value held v s := div_mul_cancel₀ _ pc.ne'
  have k : bound v s p ≤ value held v s + c * ε :=
    (best (inside z pos.le)).trans (approximation z pos.le done)
  linarith

/-- For finitely many buyers and goods with real bundle values, if nonnegative item prices plus
the participants’ best payoffs from value minus price sum to maximum welfare, every assignment
maximizing the participants’ total value with each item sold at most once gives them best
bundles and leaves only free goods outside the group. -/
theorem equilibrium (hp : 0 ≤ p) (tight : bound v s p = value held v s)
    (best : value held v s = ∑ i ∈ s, v i (held r i)) :
    bill r p s = ∑ x, p x ∧ ∀ i ∈ s, Demand (v i) p (held r i) := by
  have cmp (i : I) (_ : i ∈ s) := net_le (v i) p (held r i)
  have e : ∑ i ∈ s, net (v i) p (held r i) = ∑ i ∈ s, indirect (v i) p := by
    refine le_antisymm (sum_le_sum cmp) ?_
    have b := bill_le r hp s
    unfold bill at b
    unfold net
    rw [sum_sub_distrib]
    unfold bound at tight
    linarith
  constructor
  · unfold net at e
    rw [sum_sub_distrib] at e
    unfold bound at tight
    unfold bill
    linarith
  · intro i hi t
    exact (net_le _ _ _).trans_eq (((sum_eq_sum_iff_of_le cmp).mp e i hi).symm)

end
end Vohra.Items
