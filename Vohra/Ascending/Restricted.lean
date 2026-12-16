module

public import Vohra.Ascending.Coalitions

@[expose] public section

/-! Pages 91–94. Keep the zero variables in OD to exhibit explicitly
why only demand-compatible assignments can receive positive weight.
RP is obtained by setting all artificial variables to zero. -/

namespace Vohra.Ascending
open Finset Efficiency.Packages
noncomputable section

variable {I A B : Type} [Fintype I] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
  [DecidableEq B] {m : A → I → B} {e : B} {v p y : I → B → ℝ} {δ : A → ℝ}
  {z : I → ℝ} {K : Finset I} {a : A}

structure OD (m : A → I → B) (e : B) (v p y : I → B → ℝ) (δ : A → ℝ) (z : I → ℝ) : Prop where
  link : ∀ i b, y i b = ∑ a, if m a i = b then δ a else 0
  active : ∀ i ∈ Ascending.active v p, (∑ b ∈ demand v p i, y i b) + z i = 1
  inactive : ∀ i ∉ Ascending.active v p, ∑ b ∈ univ.erase e, y i b ≤ 1
  total : ∑ a, δ a = 1
  qty : ∀ i b, 0 ≤ y i b
  wanted : ∀ i b, ¬Demands v p i b → b ≠ e → y i b = 0
  mass : ∀ a, 0 ≤ δ a
  unit : ∀ a, δ a ≤ 1
  seller : ∀ a, ¬Supplies m p a → δ a = 0
  unmet : ∀ i ∈ Ascending.active v p, 0 ≤ z i

def RP (m : A → I → B) (e : B) (v p y : I → B → ℝ) (δ : A → ℝ) := OD m e v p y δ 0

def outcomes (m : A → I → B) (e : B) (v p : I → B → ℝ) (K : Finset I) : Set ℝ :=
  {r | ∃ y δ z, OD m e v p y δ z ∧ r = -(∑ i ∈ K, z i)}

/-- In OD a positive mixture weight forces every nonempty bundle in
that assignment to be demanded, and the seller to maximize revenue. -/
theorem OD.support (h : OD m e v p y δ z) (pos : 0 < δ a) : Compatible m e v p a := by
  refine ⟨by_contra fun no => pos.ne' (h.seller _ no), fun i => ?_⟩
  rw [mem_served]
  by_contra! bad
  have zero := h.wanted i (m a i) bad.1 bad.2
  have le : δ a ≤ y i (m a i) := by
    rw [h.link]
    refine le_trans ?_ (single_le_sum (f := fun t => if m t i = m a i then δ t else 0)
      (fun t _ => by split; exact h.mass t; exact le_rfl) (mem_univ a))
    simp
  exact pos.not_ge (le.trans_eq zero)

omit [DecidableEq B] [Fintype A] [Nonempty A] in
theorem count_sum [DecidableEq I] (m : A → I → B) (v p : I → B → ℝ) (K : Finset I) (a : A) :
    (count m v p K a : ℝ) = ∑ i ∈ K, if i ∈ served m v p a then (1 : ℝ) else 0 := by
  rw [sum_boole, count]
  congr 2

/-- Each OD score for active bidders is the weighted average of the
numbers served minus the coalition size, including at fractional points. -/
theorem OD.score [DecidableEq I] (h : OD m e v p y δ z) (sub : K ⊆ Ascending.active v p) :
    -(∑ i ∈ K, z i) = ∑ a, ((count m v p K a : ℝ) - K.card) * δ a := by
  have one (i : I) (hi : i ∈ K) :
      -z i = (∑ a, (if i ∈ served m v p a then (1 : ℝ) else 0) * δ a) - 1 := by
    have eq : ∑ b ∈ demand v p i, y i b =
        ∑ a, (if i ∈ served m v p a then (1 : ℝ) else 0) * δ a := by
      simp only [h.link]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      have iff : m a i ∈ demand v p i ↔ i ∈ served m v p a :=
        mem_demand.trans mem_served.symm
      rw [sum_ite_eq]
      by_cases good : i ∈ served m v p a <;> simp [iff, good]
    rw [← eq]
    linarith [h.active i (sub hi)]
  have sum := sum_congr (s₁ := K) rfl one
  rw [sum_neg_distrib, sum_sub_distrib, sum_comm] at sum
  simp only [count_sum, sub_mul, sum_mul, sum_sub_distrib]
  rw [← mul_sum, h.total]
  simpa using sum

private theorem point [DecidableEq A] (ha : Compatible m e v p a) :
    OD m e v p (fun i b => if m a i = b then 1 else 0)
      (fun t => if t = a then 1 else 0)
      (fun i => if m a i ∈ demand v p i then 0 else 1) := by
  refine ⟨?_, ?_, ?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i b
    rw [sum_eq_single a]
    · simp
    · intro t _ h
      simp [h]
    · simp
  · intro i _
    rw [sum_ite_eq]
    split <;> simp
  · intro i _
    rw [sum_ite_eq]
    split <;> simp
  · intro i b
    split <;> simp
  · rintro i b bad ne
    split
    · rename_i eq
      rcases ha.2 i with d | emp
      · exact (bad (eq ▸ mem_served.mp d)).elim
      · exact (ne (eq.symm.trans emp)).elim
    · rfl
  · intro t
    split <;> simp
  · intro t
    split <;> simp
  · intro t miss
    split
    · rename_i eq
      exact (miss (eq.symm ▸ ha.1)).elim
    · rfl
  · intro i _
    split <;> simp

/-- OD is feasible exactly when there is a compatible revenue-maximizing
assignment, independently of the coalition in the objective. -/
theorem od_iff : (∃ y δ z, OD m e v p y δ z) ↔ CanServe m e v p ∅ := by
  classical
  constructor
  · rintro ⟨y, δ, z, h⟩
    have pos : ∃ a, 0 < δ a := by
      by_contra! h'
      have zero := sum_eq_zero (s := univ) (f := δ) (fun a _ => le_antisymm (h' a) (h.mass a))
      exact zero_ne_one (zero.symm.trans h.total)
    obtain ⟨a, pos⟩ := pos
    exact ⟨a, h.support pos, empty_subset _⟩
  · rintro ⟨a, ha, _⟩
    exact ⟨_, _, _, point ha⟩

variable [DecidableEq I]

theorem assignment_score (ha : Compatible m e v p a) (sub : K ⊆ Ascending.active v p) :
    (count m v p K a : ℝ) - K.card ∈ outcomes m e v p K := by
  classical
  refine ⟨_, _, _, point ha, ?_⟩
  simpa [mul_ite] using ((point ha).score sub).symm

theorem OD.upper (h : OD m e v p y δ z) (sub : K ⊆ Ascending.active v p) {r : ℝ}
    (upper : ∀ a, Compatible m e v p a → (count m v p K a : ℝ) - K.card ≤ r) :
    -(∑ i ∈ K, z i) ≤ r := by
  rw [h.score sub]
  calc
    _ ≤ ∑ a, r * δ a := by
      apply sum_le_sum
      intro a _
      rcases (h.mass a).eq_or_lt with he | pos
      · rw [← he, mul_zero, mul_zero]
      exact mul_le_mul_of_nonneg_right (upper a (h.support pos)) pos.le
    _ = _ := by rw [← mul_sum, h.total, mul_one]

/-- For finitely many buyers, bundles and assignments with real values and personalized prices,
if some revenue maximizer gives everyone a best bundle by value minus price or nothing, the best
score over mixtures for any group with positive individual surpluses is minus the fewest members
left unserved by one such assignment. -/
theorem od_max (ok : CanServe m e v p ∅) (sub : K ⊆ Ascending.active v p) :
    ∃ a, Compatible m e v p a ∧
      (∀ t, Compatible m e v p t → count m v p K t ≤ count m v p K a) ∧
      IsGreatest (outcomes m e v p K) ((count m v p K a : ℝ) - K.card) := by
  classical
  obtain ⟨z, hz, _⟩ := ok
  let L := univ.filter (Compatible m e v p)
  obtain ⟨a, ha, best⟩ := exists_max_image L (count m v p K)
    ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
  have good := (mem_filter.mp ha).2
  have le (t : A) (ht : Compatible m e v p t) := best t (mem_filter.mpr ⟨mem_univ _, ht⟩)
  refine ⟨a, good, le, assignment_score good sub, ?_⟩
  rintro _ ⟨y, δ, w, h, rfl⟩
  apply h.upper sub
  intro t ht
  have cmp : (count m v p K t : ℝ) ≤ count m v p K a := by exact_mod_cast le t ht
  linarith

/-- With feasible OD, Z(K) is strictly negative precisely when no compatible
seller optimum supplies every member of the active coalition K. -/
theorem od_negative (ok : CanServe m e v p ∅) (sub : K ⊆ Ascending.active v p) :
    (∃ r, IsGreatest (outcomes m e v p K) r ∧ r < 0) ↔ ¬CanServe m e v p K := by
  constructor
  · rintro ⟨r, hr, neg⟩ ⟨a, ha, h⟩
    have le := hr.2 (assignment_score ha sub)
    rw [count, inter_eq_left.mpr h, sub_self] at le
    exact neg.not_ge le
  · intro bad
    obtain ⟨a, ha, _, best⟩ := od_max ok sub
    exact ⟨_, best, sub_neg.mpr (by exact_mod_cast count_lt bad ha)⟩

/-- With finitely many buyers, bundles and assignments and real personalized prices, if some
revenue maximizer gives everyone a best bundle by value minus price or nothing, any group of
buyers with positive surplus that no such assignment serves together but whose proper subgroups
can all be served has best overdemand score minus one. -/
theorem MinimalShortage.score (h : MinimalShortage m e v p K) (ok : CanServe m e v p ∅) :
    IsGreatest (outcomes m e v p K) (-1) := by
  obtain ⟨i, hi⟩ := h.nonempty ok
  obtain ⟨a, ha, eq⟩ := h.exact hi
  constructor
  · have eq' : (count m v p K a : ℝ) + 1 = K.card := by exact_mod_cast eq
    rw [show (-1 : ℝ) = (count m v p K a : ℝ) - K.card by linarith]
    exact assignment_score ha h.active
  · rintro _ ⟨y, δ, z, od, rfl⟩
    apply od.upper h.active
    intro t ht
    have le : (count m v p K t : ℝ) + 1 ≤ K.card := by exact_mod_cast Nat.succ_le_of_lt (count_lt h.short ht)
    linarith

/-- For finitely many buyers and bundles, a finite nonempty set of assignments and nonnegative
real values and personalized prices with the empty bundle free and worth zero, a mixture of
revenue maximizers giving only best bundles or nothing can fully serve all buyers with positive
surplus exactly when a single revenue maximizer gives everyone a best bundle by value minus
price. -/
theorem rp_iff (hv : Normal e v) (hp : Normal e p) :
    (∃ y δ, RP m e v p y δ) ↔ ∃ a, Clears m v p a := by
  classical
  constructor
  · rintro ⟨y, δ, h⟩
    rw [← canServe_active hv hp]
    by_contra bad
    have ok : CanServe m e v p ∅ := od_iff.mp ⟨_, _, _, h⟩
    obtain ⟨r, hr, neg⟩ := (od_negative ok (Subset.refl _)).mpr bad
    exact neg.not_ge (hr.2 ⟨y, δ, 0, h, by simp⟩)
  · rintro ⟨a, ha⟩
    have good : Compatible m e v p a := ⟨ha.1, fun i => .inl (mem_served.mpr (ha.2 i))⟩
    have eq : (fun i => if m a i ∈ demand v p i then (0 : ℝ) else 1) = 0 := by
      funext i
      exact ite_eq_left (mem_demand.mpr (ha.2 i))
    have h := point good
    rw [eq] at h
    exact ⟨_, _, h⟩

end
end Vohra.Ascending
