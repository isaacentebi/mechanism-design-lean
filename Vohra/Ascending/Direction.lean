module

public import Vohra.Ascending.Restricted

@[expose] public section

/-! Theorem 5.4.1. The certificate is explicit and optimal in the OD
dual. The seller's constraint is imposed for every compatible assignment. -/

namespace Vohra.Ascending
open Finset
noncomputable section

variable {I A B : Type} [DecidableEq I] [DecidableEq B]

def buyerChange (K : Finset I) (i : I) : ℝ := if i ∈ K then -1 else 0
def sellerChange (K : Finset I) : ℝ := K.card - 1

section
variable [Fintype B] [Nonempty B]

def increment (v p : I → B → ℝ) (K : Finset I) (i : I) (b : B) : ℝ :=
  if i ∈ K then if b ∈ demand v p i then 1 else 0 else 0

def adjust (v p : I → B → ℝ) (K : Finset I) := p + increment v p K

theorem increment_nonneg (v p : I → B → ℝ) (K : Finset I) : 0 ≤ increment v p K := by
  intro i b
  change 0 ≤ increment v p K i b
  unfold increment
  split_ifs <;> simp

theorem ascending (v p : I → B → ℝ) (K : Finset I) : p ≤ adjust v p K :=
  fun i b => le_add_of_nonneg_right (increment_nonneg _ _ _ i b)

end

variable [Fintype I]

theorem buyer_total (K : Finset I) : ∑ i, buyerChange K i = -(K.card : ℝ) := by
  simp [buyerChange]

variable [Fintype B] [Nonempty B]

theorem increment_sum (m : A → I → B) (v p : I → B → ℝ) (K : Finset I) (a : A) :
    ∑ i, increment v p K i (m a i) = (count m v p K a : ℝ) := by
  rw [count_sum]
  unfold increment
  rw [← sum_filter]
  rw [show univ.filter (fun i => i ∈ K) = K by ext; simp]
  apply sum_congr rfl
  intro i _
  by_cases d : Demands v p i (m a i)
  · rw [ite_eq_left (mem_demand.mpr d), ite_eq_left (mem_served.mpr d)]
  · rw [ite_eq_right (mt mem_demand.mp d), ite_eq_right (mt mem_served.mp d)]

variable [Fintype A] [Nonempty A] {m : A → I → B} {e : B} {v p : I → B → ℝ}
  {K : Finset I} {w : I → ℝ} {r : ℝ} {ρ : I → B → ℝ}

/-- The alternative system on page 92, with unrestricted changes to the
seller's and active bidders' surpluses. -/
structure DRP (m : A → I → B) (e : B) (v p : I → B → ℝ)
    (w : I → ℝ) (r : ℝ) (ρ : I → B → ℝ) : Prop where
  decrease : r + ∑ i, w i < 0
  buyers : ∀ i b, Demands v p i b → 0 ≤ w i + ρ i b
  empty : ∀ i ∈ active v p, 0 ≤ ρ i e
  seller : ∀ a, Compatible m e v p a → ∑ i, ρ i (m a i) ≤ r
  inactive : ∀ i ∉ active v p, 0 ≤ w i

/-- (Theorem 5.4.1) For finitely many buyers and bundles, a finite nonempty set of assignments
and real personalized prices, if a group of buyers with positive surplus cannot all receive best
bundles by value minus price from a revenue maximizer assigning best bundles or nothing but each
proper subgroup can, unit increases only on all their best bundles satisfy every constraint of
the alternative system with score minus one. -/
theorem direction (h : MinimalShortage m e v p K) :
    DRP m e v p (buyerChange K) (sellerChange K) (increment v p K) ∧
    sellerChange K + ∑ i, buyerChange K i = -1 ∧ 0 ≤ increment v p K := by
  have eq : sellerChange K + ∑ i, buyerChange K i = -1 := by
    rw [buyer_total, sellerChange]
    ring
  refine ⟨⟨by linarith, ?_, fun i _ => increment_nonneg _ _ _ i e, ?_, ?_⟩,
    eq, increment_nonneg _ _ _⟩
  · intro i b d
    unfold buyerChange increment
    rw [ite_eq_left (mem_demand.mpr d)]
    split <;> simp
  · intro a ha
    rw [increment_sum, sellerChange, le_sub_iff_add_le]
    exact_mod_cast Nat.succ_le_of_lt (count_lt h.short ha)
  · intro i hi
    simp [buyerChange, show i ∉ K from fun k => hi (h.active k)]

omit [DecidableEq I] [DecidableEq B] in
theorem DRP.no_clearing (h : DRP m e v p w r ρ) : ¬∃ a, Clears m v p a := by
  rintro ⟨a, ha⟩
  have compat : Compatible m e v p a :=
    ⟨ha.1, fun i => .inl (mem_served.mpr (ha.2 i))⟩
  have pos := sum_nonneg (s := univ) (fun i _ => h.buyers i _ (ha.2 i))
  rw [sum_add_distrib] at pos
  linarith [h.seller _ compat, h.decrease]

/-- At normalized nonnegative prices the restricted primal is infeasible
exactly when DRP has a solution, also when the compatible set is empty. -/
theorem alternative (hv : Normal e v) (hp : Normal e p) :
    (¬∃ y δ, RP m e v p y δ) ↔ ∃ w r ρ, DRP m e v p w r ρ := by
  rw [rp_iff hv hp]
  constructor
  · intro no
    by_cases ok : CanServe m e v p ∅
    · obtain ⟨K, h⟩ := Overdemand.minimal (m := m) (e := e) (v := v) (p := p)
        ⟨ok, mt (canServe_active hv hp).mp no⟩
      exact ⟨_, _, _, (direction h).1⟩
    · exact ⟨0, -1, 0, by
        refine ⟨by simp, by simp, by simp, fun a ha => ?_, by simp⟩
        exact (ok ⟨a, ha, empty_subset _⟩).elim⟩
  · rintro ⟨w, r, ρ, h⟩
    exact h.no_clearing

end
end Vohra.Ascending
