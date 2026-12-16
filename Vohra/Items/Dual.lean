module

public import Vohra.Items.Demand

@[expose] public section

/-! The item-price objective and its relation to feasible assignments.
Each good can go to one buyer or remain with the seller. -/

namespace Vohra.Items
open Finset Efficiency.Packages
noncomputable section

abbrev Assignment (I G : Type) := G → Option I

variable {I G : Type} [Fintype G] [DecidableEq I]

def held (r : Assignment I G) (i : I) := univ.filter (fun x => r x = some i)

@[simp] theorem mem_held {r : Assignment I G} {i : I} {x : G} :
    x ∈ held r i ↔ r x = some i := by simp [held]

def Settled (r : Assignment I G) (p : Prices G) (s : Finset I) :=
  ∀ x, p x ≠ 0 → ∃ i ∈ s, r x = some i

def bill (r : Assignment I G) (p : Prices G) (s : Finset I) :=
  ∑ i ∈ s, ∑ x ∈ held r i, p x

theorem bill_eq (r : Assignment I G) (p : Prices G) (s : Finset I) :
    bill r p s = ∑ x, if ∃ i ∈ s, r x = some i then p x else 0 := by
  simp only [bill, held, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  cases r x with
  | none => simp
  | some i => simp

theorem bill_le (r : Assignment I G) {p : Prices G} (hp : 0 ≤ p) (s : Finset I) :
    bill r p s ≤ ∑ x, p x := by
  rw [bill_eq]
  apply sum_le_sum
  intro x _
  split
  · exact le_rfl
  · exact hp x

theorem Settled.eq {r : Assignment I G} {p : Prices G} {s : Finset I} (h : Settled r p s) :
    bill r p s = ∑ x, p x := by
  rw [bill_eq]
  apply sum_congr rfl
  intro x _
  by_cases k : p x = 0
  · simp [k]
  · exact ite_eq_left (h x k)

def bound (v : I → Val G) (s : Finset I) (p : Prices G) :=
  (∑ x, p x) + ∑ i ∈ s, indirect (v i) p

variable [DecidableEq G] [Fintype I]

/-- At any nonnegative item prices, the sum of all item prices and
buyers' best net payoffs bounds total attainable value from above. -/
theorem weak_dual (v : I → Val G) (s : Finset I) {p : Prices G} (hp : 0 ≤ p) :
    value held v s ≤ bound v s p := by
  obtain ⟨r, hr⟩ := attains held v s
  rw [hr]
  have h := sum_le_sum (s := s) (fun i _ => net_le (v i) p (held r i))
  simp only [net, sum_sub_distrib] at h
  have b := bill_le r hp s
  unfold bill at b
  unfold bound
  linarith

omit [Fintype I] in
/-- For finitely many goods, if every buyer has gross substitutes demand, the sum of item
prices and buyers’ best net values is jointly submodular in the finite buyer group and real
item prices, pairing intersection with coordinatewise minima and union with coordinatewise
maxima. -/
theorem joint_submodular {v : I → Val G} (h : ∀ i, Substitutes (v i))
    (s t : Finset I) (p q : Prices G) :
    bound v (s ∩ t) (p ⊓ q) + bound v (s ∪ t) (p ⊔ q) ≤ bound v s p + bound v t q := by
  have cost : (∑ x, (p ⊓ q) x) + ∑ x, (p ⊔ q) x = (∑ x, p x) + ∑ x, q x := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    exact min_add_max _ _
  let pay (a : Finset I) (r : Prices G) (i : I) := if i ∈ a then indirect (v i) r else 0
  have cmp (i : I) : pay (s ∩ t) (p ⊓ q) i + pay (s ∪ t) (p ⊔ q) i ≤
      pay s p i + pay t q i := by
    by_cases a : i ∈ s <;> by_cases b : i ∈ t
    · simpa only [pay, mem_inter, mem_union, a, b, and_self, or_self, ite_true]
        using submodular (h i) p q
    · simpa [pay, a, b] using indirect_anti (v i) (le_sup_left (a := p) (b := q))
    · simpa [pay, a, b] using indirect_anti (v i) (le_sup_right (a := p) (b := q))
    · simp [pay, a, b]
  have total := sum_le_sum (s := s ∪ t) (fun i _ => cmp i)
  have cut (a : Finset I) (r : Prices G) (sub : a ⊆ s ∪ t) :
      ∑ i ∈ s ∪ t, pay a r i = ∑ i ∈ a, indirect (v i) r := by
    unfold pay
    rw [← sum_filter]
    congr 1
    ext i
    exact (mem_filter.trans (and_iff_right_of_imp fun k => sub k))
  rw [sum_add_distrib, sum_add_distrib, cut _ _ (inter_subset_left.trans subset_union_left),
    cut _ _ (Subset.refl _), cut _ _ subset_union_left, cut _ _ subset_union_right] at total
  unfold bound
  linarith

end
end Vohra.Items
