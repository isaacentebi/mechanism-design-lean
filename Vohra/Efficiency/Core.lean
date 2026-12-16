module

public import Vohra.Efficiency.Packages

@[expose] public section

/-! Section 5.3. Coalitions without the seller generate zero. Singletons
therefore require nonnegative buyer payoffs. The other inequalities include
a coalition of just the seller. -/

namespace Vohra.Efficiency.Packages
open Finset
noncomputable section

variable {I A B : Type} [Fintype A] [Nonempty A] [Fintype I]

structure Core (m : A → I → B) (v : I → B → ℝ) (u : I → ℝ) (r : ℝ) : Prop where
  buyers : ∀ i, 0 ≤ u i
  total : r + ∑ i, u i = value m v univ
  coalition : ∀ s, value m v s ≤ r + ∑ i ∈ s, u i

def price (v : I → B → ℝ) (u : I → ℝ) (i : I) (b : B) :=
  max (v i b - u i) 0

variable {m : A → I → B} {v : I → B → ℝ} {u : I → ℝ} {r : ℝ} {p : I → B → ℝ}

theorem Core.seller (h : Core m v u r) : 0 ≤ r := by simpa using h.coalition ∅

/-- For finitely many buyers with real bundle values and a finite nonempty set of assignments,
if buyers earn nonnegative shares of maximum welfare and no group with the seller could earn
more on its own, pricing each bundle at the greater of zero and its value minus that buyer’s
share satisfies every buyer and seller bound. -/
theorem Core.dual (h : Core m v u r) : Dual m v u r (price v u) := by
  refine ⟨h.buyers, h.seller, fun _ _ => le_max_right _ _,
    fun _ _ => sub_le_iff_le_add.mp (le_max_left _ _), ?_⟩
  intro a
  let s := univ.filter fun i => u i < v i (m a i)
  have e : ∑ i, price v u i (m a i) = ∑ i ∈ s, (v i (m a i) - u i) := by
    unfold s
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    unfold price
    split
    · exact max_eq_left (sub_nonneg.mpr (le_of_lt (by assumption)))
    · exact max_eq_right (sub_nonpos.mpr (le_of_not_gt (by assumption)))
  rw [e, sum_sub_distrib]
  exact sub_le_iff_le_add.mpr ((assignment_le m v s a).trans (h.coalition s))

/-- (Theorem 5.3.1) For finitely many buyers with nonnegative real bundle values and a finite
nonempty set of assignments, a division of maximum welfare is supported by optimal nonnegative
personalized prices exactly when no coalition can earn more by sharing its best total value with
the seller or zero without the seller. -/
theorem core_iff (hv : ∀ i b, 0 ≤ v i b) :
    Core m v u r ↔ ∃ p, Optimal m v u r p := by
  constructor
  · intro h
    exact ⟨_, (optimal_iff hv).mpr ⟨h.dual, h.total⟩⟩
  · rintro ⟨p, op⟩
    obtain ⟨d, e⟩ := (optimal_iff hv).mp op
    exact ⟨d.buyers, e, d.coalition⟩

/-- For finitely many buyers with nonnegative bundle values and a finite nonempty assignment
set, the core includes the division giving maximum welfare entirely to the seller and zero to
each buyer. -/
theorem seller_all (m : A → I → B) (hv : ∀ i b, 0 ≤ v i b) :
    Core m v (fun _ => 0) (value m v univ) :=
  (core_iff hv).mpr ⟨_, (optimal_iff hv).mpr ⟨full_prices m hv, by simp⟩⟩

variable [DecidableEq I]

def marginal (m : A → I → B) (v : I → B → ℝ) (i : I) :=
  value m v univ - value m v (univ.erase i)

def balance (m : A → I → B) (v : I → B → ℝ) (u : I → ℝ) :=
  value m v univ - ∑ i, u i

/-- Agents are substitutes at the full set, in the sense of (5.4). -/
def ASC (m : A → I → B) (v : I → B → ℝ) :=
  ∀ s : Finset I, ∑ i ∈ univ \ s, marginal m v i ≤ value m v univ - value m v s

theorem Core.upper (h : Core m v u r) (i : I) : u i ≤ marginal m v i := by
  have b := h.coalition (univ.erase i)
  have t := h.total
  rw [← add_sum_erase univ u (mem_univ i)] at t
  unfold marginal
  linarith

/-- (Lemma 5.2.2) For finitely many buyers with nonnegative real bundle values and a finite
nonempty set of assignments, if nonnegative personalized prices and bounds minimize the sum of
bounds on each buyer’s value minus price and the seller’s receipts, no buyer’s bound exceeds the
fall in maximum total value when that buyer is removed. -/
theorem optimal_upper (hv : ∀ i b, 0 ≤ v i b) (op : Optimal m v u r p) (i : I) :
    u i ≤ marginal m v i :=
  ((core_iff hv).mpr ⟨_, op⟩).upper i

theorem marginal_nonneg (m : A → I → B) (hv : ∀ i b, 0 ≤ v i b) (i : I) :
    0 ≤ marginal m v i :=
  sub_nonneg.mpr (value_mono m v hv (erase_subset i _))

/-- For finitely many buyers with nonnegative real bundle values and a finite nonempty set of
assignments, any one buyer can receive the welfare lost by removing them, with the others
receiving zero and the seller keeping the rest, without any coalition improving by sharing its
best total value with the seller or zero without the seller. -/
theorem individual_attainment (m : A → I → B) (hv : ∀ i b, 0 ≤ v i b) (i : I) :
    ∃ u r, Core m v u r ∧ u i = marginal m v i := by
  let u := fun j => if i = j then marginal m v i else 0
  refine ⟨u, value m v (univ.erase i), ⟨?_, ?_, ?_⟩, by simp [u]⟩
  · intro j
    unfold u
    split
    · exact marginal_nonneg m hv i
    · exact le_rfl
  · simp [u, marginal]
  · intro s
    by_cases b : i ∈ s
    · simpa [u, b, marginal] using value_mono m v hv (subset_univ s)
    · have e : s ⊆ univ.erase i :=
        fun j hj => mem_erase.mpr ⟨fun h => b (h ▸ hj), mem_univ j⟩
      simpa [u, b] using value_mono m v hv e

/-- (Theorem 5.3.2 and converse) For finitely many buyers with nonnegative real bundle values
and a finite nonempty set of assignments, if groups can share their best total value with the
seller and earn zero alone, giving each buyer the welfare lost by removing them and the seller
the rest is in the core exactly when removing any group costs at least the sum of its members’
separate losses. -/
theorem marginal_core_iff (hv : ∀ i b, 0 ≤ v i b) :
    Core m v (marginal m v) (balance m v (marginal m v)) ↔ ASC m v := by
  constructor
  · intro h s
    have e := h.coalition s
    unfold balance at e
    rw [sum_sdiff_eq_sub (subset_univ s)]
    linarith
  · intro h
    refine ⟨marginal_nonneg m hv, by simp [balance], ?_⟩
    intro s
    have c := h s
    rw [sum_sdiff_eq_sub (subset_univ s)] at c
    unfold balance
    linarith

/-- For finitely many buyers with nonnegative real bundle values and a finite nonempty
assignment set, if groups share their best total value with the seller and earn zero alone, and
each group’s removal costs at least its members’ separate welfare losses combined, giving each
buyer the welfare lost by removing them uniquely minimizes the seller’s share in the core. -/
theorem minimum_seller (hv : ∀ i b, 0 ≤ v i b) (asc : ASC m v) :
    Core m v (marginal m v) (balance m v (marginal m v)) ∧
    ∀ u r, Core m v u r → balance m v (marginal m v) ≤ r ∧
      (balance m v (marginal m v) = r ↔ u = marginal m v) := by
  refine ⟨(marginal_core_iff hv).mpr asc, ?_⟩
  intro u r h
  have eq := h.total
  have cmp (i : I) (_ : i ∈ univ) := h.upper i
  unfold balance
  refine ⟨by linarith [sum_le_sum cmp], ?_⟩
  constructor
  · intro t
    have e : ∑ i, u i = ∑ i, marginal m v i := by linarith
    exact funext fun i => (sum_eq_sum_iff_of_le cmp).mp e i (mem_univ i)
  · rintro rfl
    linarith

end
end Vohra.Efficiency.Packages
