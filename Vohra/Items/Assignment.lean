module

public import Vohra.Items.Substitutes
public import Vohra.LP.Duality

@[expose] public section

/-! Section 5.2, CAP1. The columns are buyer-bundle pairs. A column
uses the buyer's one bundle slot and one unit of each object in the bundle. -/

namespace Vohra.Items
open Finset Efficiency.Packages
noncomputable section

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

def useRow : (I ⊕ G) → (I × Finset G) → ℝ
  | .inl i, (j, _) => if i = j then 1 else 0
  | .inr x, (_, b) => if x ∈ b then 1 else 0

def worth (v : I → Val G) (z : I × Finset G) := v z.1 z.2

structure Fractional (y : I × Finset G → ℝ) : Prop where
  nonneg : 0 ≤ y
  buyers : ∀ i, ∑ b, y (i, b) ≤ 1
  goods : ∀ x, ∑ i, ∑ b : Finset G, (if x ∈ b then y (i, b) else 0) ≤ 1

variable {v : I → Val G} {y : I × Finset G → ℝ} {a : I ⊕ G → ℝ}

/-- For finite buyers and goods, the CAP1 matrix constraints hold exactly when bundle
quantities are nonnegative and total at most one per buyer and per good. -/
theorem fractional_iff :
    LP.Primal useRow (fun _ => 1) y ↔ Fractional y := by
  have buyer (i : I) : ∑ z, useRow (.inl i) z * y z = ∑ b, y (i, b) := by
    rw [Fintype.sum_prod_type]
    simp [useRow, ite_mul]
  have good (x : G) : ∑ z, useRow (.inr x) z * y z =
      ∑ i, ∑ b : Finset G, (if x ∈ b then y (i, b) else 0) := by
    rw [Fintype.sum_prod_type]
    simp [useRow, ite_mul]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨hy, fun i => (buyer i).symm.trans_le (h _), fun x => (good x).symm.trans_le (h _)⟩
  · intro h
    refine ⟨h.nonneg, ?_⟩
    rintro (i|x)
    · rw [buyer]
      exact h.buyers i
    · rw [good]
      exact h.goods x

/-- For finite buyers and goods with real bundle values, the CAP1 dual is feasible exactly
when all entries are nonnegative and each buyer’s entry covers the maximum over bundles of
value minus the sum of item prices. -/
theorem dual_iff :
    LP.Dual useRow (worth v) a ↔ 0 ≤ a ∧
      ∀ i, indirect (v i) (fun x => a (.inr x)) ≤ a (.inl i) := by
  have col (i : I) (b : Finset G) : ∑ t, a t * useRow t (i, b) =
      a (.inl i) + ∑ x ∈ b, a (.inr x) := by
    rw [Fintype.sum_sum_type]
    simp [useRow, mul_ite]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun i => ?_⟩
    obtain ⟨b, hb⟩ := demand_exists (v i) (fun x => a (.inr x))
    rw [← hb.eq, net, sub_le_iff_le_add, ← col]
    exact h (i,b)
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    rintro ⟨i, b⟩
    rw [col]
    exact sub_le_iff_le_add.mp ((net_le _ _ b).trans (h i))

def prices (v : I → Val G) (p : Prices G) : I ⊕ G → ℝ :=
  Sum.elim (fun i => indirect (v i) p) p

omit [DecidableEq I] [DecidableEq G] in
theorem prices_cost (v : I → Val G) (p : Prices G) :
    LP.dot (fun _ => 1) (prices v p) = bound v univ p := by
  simp [LP.dot, prices, Fintype.sum_sum_type, bound, add_comm]

theorem prices_dual (empty : ∀ i, v i ∅ = 0) {p : Prices G} (hp : 0 ≤ p) :
    LP.Dual useRow (worth v) (prices v p) := by
  rw [dual_iff]
  refine ⟨?_, fun _ => le_rfl⟩
  rintro (i|x)
  · change 0 ≤ indirect (v i) p
    simpa [net, empty] using net_le (v i) p ∅
  · exact hp x

def certain (r : Assignment I G) (z : I × Finset G) : ℝ := if held r z.1 = z.2 then 1 else 0

/-- For finite buyers and goods, assigning each good to one buyer or leaving it unsold gives a
feasible fractional CAP1 allocation by placing unit weight on each buyer’s actual bundle. -/
theorem certain_feasible (r : Assignment I G) : Fractional (certain r) := by
  constructor
  · intro z
    change 0 ≤ if held r z.1 = z.2 then (1 : ℝ) else 0
    split <;> simp
  · intro i
    simp [certain]
  · intro x
    have e (i : I) : ∑ b : Finset G, (if x ∈ b then certain r (i, b) else 0) =
        if r x = some i then 1 else 0 := by
      simp only [certain]
      rw [sum_eq_single (held r i)]
      · simp
      · intro t _ ht
        simp [Ne.symm ht]
      · simp
    simp only [e]
    cases r x <;> simp

theorem certain_value (v : I → Val G) (r : Assignment I G) :
    LP.dot (worth v) (certain r) = ∑ i, v i (held r i) := by
  simp [LP.dot, Fintype.sum_prod_type, certain, worth, mul_ite]

/-- For finitely many buyers and goods with real private bundle values, zero value for nothing
and payoff equal to value minus price, nonnegative item prices can clear the market with unsold
goods free exactly when no nonnegative bundle fractions totaling at most one per buyer and per
good beat the best whole assignment. -/
theorem cap1_iff (empty : ∀ i, v i ∅ = 0) :
    (∃ p, Clears v univ p) ↔
    ∀ y, Fractional y → LP.dot (worth v) y ≤ value held v univ := by
  constructor
  · rintro ⟨p, hp, e⟩ y hy
    rw [← e, ← prices_cost]
    exact LP.weak (fractional_iff.mpr hy) (prices_dual empty hp)
  · intro h
    have ok : ∃ y : I × Finset G → ℝ, LP.Primal useRow (fun _ => 1) y :=
      ⟨0, le_rfl, fun _ => by simp⟩
    obtain ⟨y, a, hy, ha, e⟩ := LP.strong ok ⟨_, prices_dual empty (p := 0) le_rfl⟩
    obtain ⟨nn, k⟩ := dual_iff.mp ha
    let p : Prices G := fun x => a (.inr x)
    have pos : 0 ≤ p := fun x => nn _
    refine ⟨p, pos, le_antisymm ?_ (weak_dual v univ pos)⟩
    have cmp : bound v univ p ≤ LP.dot (fun _ => 1) a := by
      simp only [LP.dot, one_mul, Fintype.sum_sum_type, bound]
      rw [add_comm]
      exact add_le_add_left (sum_le_sum (fun i _ => k i)) _
    exact cmp.trans (e.symm.trans_le (h y (fractional_iff.mp hy)))

/-- If finitely many buyers have real values for all bundles of finitely many goods, value the
empty bundle at zero and satisfy gross substitutes when maximizing value minus price, an
assignment allowing unsold goods matches the best welfare from nonnegative bundle fractions
totaling at most one per buyer and per good. -/
theorem cap1 (empty : ∀ i, v i ∅ = 0) (gs : ∀ i, Substitutes (v i)) :
    ∃ r : Assignment I G, Fractional (certain r) ∧
      (∀ z, certain r z = 0 ∨ certain r z = 1) ∧
      ∀ y, Fractional y → LP.dot (worth v) y ≤ LP.dot (worth v) (certain r) := by
  obtain ⟨r, hr⟩ := attains held v univ
  obtain ⟨p, hp, eq⟩ := exact_prices (s := univ) (fun i _ => gs i)
  refine ⟨r, certain_feasible r, fun z => ?_, fun y hy => ?_⟩
  · unfold certain
    split <;> simp
  · rw [certain_value, ← hr]
    exact (cap1_iff empty).mp ⟨p, hp, eq⟩ y hy

end
end Vohra.Items
