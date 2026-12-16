module

public import Vohra.Partitions.Values

@[expose] public section

/-! Section 5.2, p. 85. Support requires utility maximization for every
buyer and revenue maximization over all partitions for the seller. The
outside option is free. The dual leaves its price unconstrained above,
so we set it to zero before reading prices as an equilibrium. -/

namespace Vohra.Partitions
open Finset Items Efficiency.Packages
noncomputable section

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {v : I → Val G} {a : Assignment I G} {u : I → ℝ} {r : ℝ} {p : Val G}

structure Supports (v : I → Val G) (a : Assignment I G) (p : Val G) : Prop where
  prices : 0 ≤ p
  free : p ∅ = 0
  buyers : ∀ i b, v i b - p b ≤ v i (held a i) - p (held a i)
  seller : ∀ σ : Partition G, ∑ b ∈ σ.val, p b ≤ ∑ i, p (held a i)

omit [Fintype I] [DecidableEq I] [Fintype G] in
/-- If all buyers value the empty bundle at zero, reducing its price to zero preserves every
feasible CAP2 dual with all other entries unchanged. -/
theorem Dual.normalize (d : Dual v u r p) (empty : ∀ i, v i ∅ = 0) :
    Dual v u r (fun b => if b = ∅ then 0 else p b) := by
  refine ⟨d.buyers, d.seller, fun b => ?_, fun i b => ?_, fun σ => ?_⟩
  · change 0 ≤ if b = ∅ then 0 else p b
    split
    · exact le_rfl
    · exact d.prices _
  · by_cases e : b = ∅
    · simpa [e, empty] using (show 0 ≤ u i from d.buyers i)
    · simpa [e] using d.cover i b
  · refine (sum_congr rfl ?_).trans_le (d.revenue σ)
    intro b hb
    exact ite_eq_right (fun k : b = ∅ => σ.property.1 (k ▸ hb))

/-- For finite buyers and goods at nonnegative prices with a free outside option,
receipts are bounded by the price of the partition into owners' bundles
and the seller's unsold remainder. -/
theorem receipts_le (a : Assignment I G) (hp : 0 ≤ p) (free : p ∅ = 0) :
    ∑ i, p (held a i) ≤ ∑ b ∈ (blocks a).val, p b := by
  rw [← sold_value (v := fun _ => p) (fun _ => free), LP.dot, Fintype.sum_prod_type, sum_comm]
  calc
    _ ≤ ∑ b, if b ∈ (blocks a).val then p b else 0 := by
      apply sum_le_sum
      intro b _
      have h := (lift_assignment a).capacity b
      rw [point_supply] at h
      simpa only [worth, mul_sum, mul_ite, mul_one, mul_zero] using
        mul_le_mul_of_nonneg_left h (show 0 ≤ p b from hp b)
    _ = _ := by simp

/-- For finite buyers and goods a feasible anonymous dual with a free
outside option gives feasible personalized CAP3 prices and the same cost. -/
theorem Dual.personalized (d : Dual v u r p) (free : p ∅ = 0) :
    Efficiency.Packages.Dual held v u r (fun _ => p) := by
  refine ⟨fun i => d.buyers i, d.seller, fun _ b => d.prices b,
    fun i b => ?_, fun a => (receipts_le a d.prices free).trans (d.revenue _)⟩
  rw [add_comm]
  exact sub_le_iff_le_add.mp (d.cover i b)

/-- For finite buyers and goods with zero value for the empty bundle, common nonnegative
prices supporting an assignment with the empty bundle free give a feasible CAP2 dual using
actual buyer surpluses and total receipts. -/
theorem Supports.dual (s : Supports v a p) (empty : ∀ i, v i ∅ = 0) :
    Dual v (fun i => v i (held a i) - p (held a i)) (∑ i, p (held a i)) p := by
  refine ⟨fun i => ?_, sum_nonneg (fun i _ => s.prices _), s.prices, s.buyers, s.seller⟩
  simpa [empty, s.free] using s.buyers i ∅

/-- In a finite market, if common nonnegative bundle prices support an assignment with the
empty bundle free, buyer payments sum to the price of the partition by owner including any
unsold block. -/
theorem Supports.payment (s : Supports v a p) :
    ∑ i, p (held a i) = ∑ b ∈ (blocks a).val, p b :=
  le_antisymm (receipts_le a s.prices s.free) (s.seller _)

/-- For finite buyers and goods with zero value for nothing, every
assignment supported by anonymous prices attains both whole and relaxed
CAP2 welfare. -/
theorem Supports.efficient (s : Supports v a p) (empty : ∀ i, v i ∅ = 0) :
    value held v univ = ∑ i, v i (held a i) ∧ value held v univ = Z₂ v := by
  have bound := (s.dual empty).bound
  rw [sum_sub_distrib, sub_add_cancel] at bound
  have le := assignment_le held v univ a
  exact ⟨le_antisymm ((value_le empty).trans bound) le,
    le_antisymm (value_le empty) (bound.trans le)⟩

/-- For finite buyers and goods, a feasible dual with a free outside
option whose cost equals an assignment's welfare supports that assignment
and gives each agent their actual payoff. -/
theorem Dual.support (d : Dual v u r p) (free : p ∅ = 0)
    (tight : (∑ i, u i) + r = ∑ i, v i (held a i)) :
    Supports v a p ∧ (∀ i, v i (held a i) - p (held a i) = u i) ∧
      (∑ i, p (held a i)) = r := by
  have le (i : I) (_ : i ∈ univ) := d.cover i (held a i)
  have pay : (∑ i, p (held a i)) ≤ r := (d.personalized free).revenue a
  have eq : ∑ i, (v i (held a i) - p (held a i)) = ∑ i, u i := by
    refine le_antisymm (sum_le_sum le) ?_
    rw [sum_sub_distrib]
    linarith
  have profit (i : I) := (sum_eq_sum_iff_of_le le).mp eq i (mem_univ i)
  rw [sum_sub_distrib] at eq
  have full : (∑ i, p (held a i)) = r := by linarith
  exact ⟨⟨d.prices,free,fun i b => (d.cover i b).trans_eq (profit i).symm,
    fun σ => (d.revenue σ).trans_eq full.symm⟩, profit, full⟩

/-- For finitely many buyers and goods with real bundle values and zero value for nothing, one
common nonnegative bundle price list with the empty bundle free gives every buyer a best bundle
by value minus price and the seller maximum partition receipts in every efficient assignment
exactly when fractional CAP2 cannot beat whole assignments. -/
theorem cap2_iff (empty : ∀ i, v i ∅ = 0) :
    (∃ p, ∀ a : Assignment I G, value held v univ = ∑ i, v i (held a i) → Supports v a p) ↔
      value held v univ = Z₂ v := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨a,e⟩ := attains held v univ
    exact ((h a e).efficient empty).2
  · intro eq
    obtain ⟨u,r,p,d,e⟩ := (cap2_max_min v).2.1
    refine ⟨fun b => if b = ∅ then 0 else p b, fun a best => ?_⟩
    exact ((d.normalize empty).support (by simp) (e.trans (eq.symm.trans best))).1

/-- For finitely many buyers and goods with real bundle values and zero value for nothing, a
whole assignment allowing unsold goods admits common nonnegative bundle prices with the empty
bundle free that maximize each buyer’s value minus price and match the seller’s best partition
receipts exactly when the assignment attains the fractional CAP2 maximum. -/
theorem supports_iff (empty : ∀ i, v i ∅ = 0) (a : Assignment I G) :
    (∃ p, Supports v a p) ↔ (∑ i, v i (held a i)) = Z₂ v := by
  constructor
  · rintro ⟨p,s⟩
    obtain ⟨best,e⟩ := s.efficient empty
    exact best.symm.trans e
  · intro eq
    have e := le_antisymm (value_le empty) (eq.symm.trans_le (assignment_le held v univ a))
    obtain ⟨p,s⟩ := (cap2_iff empty).mpr e
    exact ⟨p,s a (e.trans eq.symm)⟩

/-- For finitely many buyers and goods with real bundle values and zero value for nothing, some
assignment at common nonnegative bundle prices with the empty bundle free gives buyers their
best values minus prices and the seller maximum partition receipts exactly when fractional CAP2
has an optimum with all quantities and partition weights zero or one. -/
theorem anonymous_iff (empty : ∀ i, v i ∅ = 0) :
    (∃ a p, Supports v a p) ↔ IntegerOptimum v := by
  rw [integer_iff empty]
  constructor
  · rintro ⟨a,p,s⟩
    exact (s.efficient empty).2
  · intro e
    obtain ⟨a,h⟩ := attains held v univ
    exact ⟨a,(supports_iff empty a).mpr (h.symm.trans e)⟩

end
end Vohra.Partitions
