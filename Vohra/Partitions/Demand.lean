module

public import Vohra.Partitions.Prices

@[expose] public section

/-! Section 5.2, pp. 83–85. Eliminating the surplus and revenue
variables leaves a minimization over prices alone. This formula applies
even if no whole allocation reaches the dual bound. -/

namespace Vohra.Partitions
open Finset Items Efficiency.Packages
noncomputable section

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {v : I → Val G} {u : I → ℝ} {r : ℝ} {p : Val G}

/-- Every finite set of goods, including the empty set, admits a partition into nonempty
blocks. -/
theorem partitions_nonempty : (univ : Finset (Partition G)).Nonempty :=
  ⟨blocks (fun _ => (none : Option Unit)), mem_univ _⟩

def surplus (w p : Val G) := univ.sup' univ_nonempty fun b => w b - p b

def proceeds (p : Val G) :=
  univ.sup' partitions_nonempty fun σ : Partition G => ∑ b ∈ σ.val, p b

def priceTotal (v : I → Val G) (p : Val G) :=
  (∑ i, surplus (v i) p) + proceeds p

omit [DecidableEq I] [Fintype I] in
/-- For finitely many goods at common nonnegative bundle prices, if the empty bundle is free
and worth zero to every buyer, the buyers’ best net values and the seller’s highest partition
receipts give a feasible CAP2 dual. -/
theorem at_prices (empty : ∀ i, v i ∅ = 0) (hp : 0 ≤ p) (free : p ∅ = 0) :
    Dual v (fun i => surplus (v i) p) (proceeds p) p := by
  have buyer (i : I) (b : Finset G) : v i b - p b ≤ surplus (v i) p :=
    le_sup' (fun c => v i c - p c) (mem_univ b)
  have seller (σ : Partition G) : ∑ b ∈ σ.val, p b ≤ proceeds p :=
    le_sup' (fun τ : Partition G => ∑ b ∈ τ.val, p b) (mem_univ σ)
  obtain ⟨σ,_⟩ := partitions_nonempty (G := G)
  refine ⟨fun i => ?_, (sum_nonneg (fun b _ => hp b)).trans (seller σ), hp, buyer, seller⟩
  simpa [empty,free] using buyer i ∅

omit [DecidableEq I] [Fintype I] in
/-- For finitely many goods, any feasible CAP2 dual bounds each buyer’s best net value and the
seller’s highest partition receipts from above at its stated prices. -/
theorem Dual.payoff_le (d : Dual v u r p) :
    (∀ i, surplus (v i) p ≤ u i) ∧ proceeds p ≤ r :=
  ⟨fun i => sup'_le _ _ (fun b _ => d.cover i b), sup'_le _ _ (fun σ _ => d.revenue σ)⟩

/-- For finitely many buyers and goods with real bundle values and the empty bundle free and
worth zero, if common nonnegative bundle prices and nonnegative bounds on buyers’ net values and
the seller’s partition receipts minimize the sum of those bounds, each buyer’s bound equals
their best value minus price and the seller’s equals the highest partition receipts. -/
theorem Dual.payoffs (d : Dual v u r p) (empty : ∀ i, v i ∅ = 0) (free : p ∅ = 0)
    (best : (∑ i, u i) + r = Z₂ v) :
    (∀ i, u i = surplus (v i) p) ∧ r = proceeds p := by
  have lo := (at_prices empty d.prices free).bound
  have le (i : I) (_ : i ∈ univ) := d.payoff_le.1 i
  have seller := d.payoff_le.2
  have eq : ∑ i, surplus (v i) p = ∑ i, u i := by
    refine le_antisymm (sum_le_sum le) ?_
    linarith
  exact ⟨fun i => ((sum_eq_sum_iff_of_le le).mp eq i (mem_univ i)).symm, by linarith⟩

/-- For finitely many buyers and goods with real bundle values and zero value for nothing,
maximum fractional CAP2 welfare equals the least sum of buyers’ best values minus prices and the
highest total price over all partitions at common nonnegative bundle prices with the empty
bundle free. -/
theorem price_minimum (empty : ∀ i, v i ∅ = 0) :
    IsLeast {w | ∃ p, 0 ≤ p ∧ p ∅ = 0 ∧ priceTotal v p = w} (Z₂ v) := by
  constructor
  · obtain ⟨u,r,p,d,e⟩ := (cap2_max_min v).2.1
    have d' := d.normalize empty
    obtain ⟨buyers,seller⟩ := d'.payoffs empty (by simp) e
    exact ⟨_,d'.prices,by simp,by simpa only [priceTotal, buyers,seller] using e⟩
  · rintro _ ⟨p,hp,free,rfl⟩
    exact (at_prices empty hp free).bound

/-- For finite buyers and goods and a free, zero-valued outside option,
nonnegative anonymous prices support an assignment exactly when its
welfare equals the sum of all agents' best payoffs at those prices. -/
theorem price_support_iff (empty : ∀ i, v i ∅ = 0) (hp : 0 ≤ p) (free : p ∅ = 0)
    (a : Assignment I G) :
    Supports v a p ↔ priceTotal v p = ∑ i, v i (held a i) := by
  constructor
  · intro s
    obtain ⟨best,e⟩ := s.efficient empty
    have tight : (∑ i, (v i (held a i) - p (held a i))) + ∑ i, p (held a i) = Z₂ v := by
      rw [sum_sub_distrib, sub_add_cancel, ← best, e]
    obtain ⟨buyer,seller⟩ := (s.dual empty).payoffs empty free tight
    unfold priceTotal
    rw [← seller, ← sum_congr rfl (fun i (_ : i ∈ univ) => buyer i), sum_sub_distrib,
      sub_add_cancel]
  · intro e
    exact ((at_prices empty hp free).support free e).1

def additive (q : Prices G) (b : Finset G) := ∑ x ∈ b, q x

/-- For finite goods every partition has the same total at additive
bundle prices, even when individual item prices can be negative. -/
theorem partition_sum (q : Prices G) (σ : Partition G) :
    ∑ b ∈ σ.val, additive q b = ∑ x, q x := by
  have e (b : Finset G) : additive q b = ∑ x, if x ∈ b then q x else 0 := by
    simp [additive]
  simp only [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  obtain ⟨b,hb,xb,only⟩ := σ.property.2 x
  rw [sum_eq_single_of_mem b hb]
  · exact ite_eq_left xb
  · exact fun c hc ne => ite_eq_right (fun xc => ne (only c hc xc))

omit [DecidableEq I] in
/-- For finite buyers and goods at any real item prices, pricing bundles by addition makes the
sum of buyers’ best net values and the highest partition receipts equal to the item price
objective. -/
theorem additive_total (v : I → Val G) (q : Prices G) :
    priceTotal v (additive q) = Items.bound v univ q := by
  have e : proceeds (additive q) = ∑ x, q x := by
    obtain ⟨σ,_,eq⟩ := exists_mem_eq_sup' (partitions_nonempty (G := G))
      (fun τ => ∑ b ∈ τ.val, additive q b)
    exact eq.trans (partition_sum q σ)
  rw [priceTotal,e,add_comm]
  rfl

/-- With finite buyers and goods, zero value for nothing and nonnegative
item prices, additive bundle prices support a given assignment exactly
when the item prices clear and the assignment is efficient. -/
theorem additive_iff (empty : ∀ i, v i ∅ = 0) {q : Prices G} (hq : 0 ≤ q)
    (a : Assignment I G) :
    Supports v a (additive q) ↔ Clears v univ q ∧ value held v univ = ∑ i, v i (held a i) := by
  have nn : 0 ≤ additive q := fun b => sum_nonneg fun x _ => hq x
  rw [price_support_iff empty nn (by simp [additive]), additive_total]
  constructor
  · intro e
    have eq := le_antisymm (weak_dual v univ hq) (e.trans_le (assignment_le held v univ a))
    exact ⟨⟨hq,eq.symm⟩,eq.trans e⟩
  · exact fun h => h.1.2.trans h.2

/-- For finitely many buyers and goods with real bundle values and zero value for nothing, if
nonnegative item prices and nonnegative bounds on buyers’ net values minimize their combined
total, each buyer’s bound equals their best value less the sum of item prices even if fractional
sales beat whole assignments. -/
theorem item_surplus (empty : ∀ i, v i ∅ = 0) {a : I ⊕ G → ℝ}
    (d : LP.Dual useRow (worth v) a) (best : LP.dot (fun _ => 1) a = Z₁ v) :
    ∀ i, a (.inl i) = indirect (v i) (fun x => a (.inr x)) := by
  obtain ⟨nn,le⟩ := Items.dual_iff.mp d
  let q : Prices G := fun x => a (.inr x)
  obtain ⟨y,h,e⟩ := (cap1_max v).1
  have cmp := LP.weak (fractional_iff.mpr h) (prices_dual empty (p := q) (fun _ => nn _))
  rw [e, ← best, prices_cost] at cmp
  simp only [LP.dot, one_mul, Fintype.sum_sum_type, Items.bound, q] at cmp
  have each (i : I) (_ : i ∈ univ) := le i
  have eq : (∑ i, indirect (v i) (fun x => a (.inr x))) = ∑ i, a (.inl i) :=
    le_antisymm (sum_le_sum each) (by linarith)
  exact fun i => ((sum_eq_sum_iff_of_le each).mp eq i (mem_univ i)).symm

/-- For finitely many buyers and goods with real bundle values and zero value for nothing, the
best welfare from nonnegative bundle fractions totaling at most one per buyer and per good
equals the least sum of all nonnegative item prices and buyers’ best values less cost. -/
theorem item_minimum (empty : ∀ i, v i ∅ = 0) :
    IsLeast {w | ∃ q, 0 ≤ q ∧ Items.bound v univ q = w} (Z₁ v) := by
  constructor
  · obtain ⟨a,d,e⟩ := (cap1_max_min v).2.1
    let q : Prices G := fun x => a (.inr x)
    have eq : prices v q = a := by
      funext t
      rcases t with i|x
      · exact (item_surplus empty d e i).symm
      · rfl
    exact ⟨q,fun x => d.1 _,by rw [← prices_cost,eq,e]⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact (cap1_max_min v).2.2 ⟨_,prices_dual empty hq,prices_cost _ _⟩

end
end Vohra.Partitions
