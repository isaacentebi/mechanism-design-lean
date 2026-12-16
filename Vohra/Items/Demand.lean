module

public import Vohra.Efficiency.Pivot

@[expose] public section

/-! Section 5.5. We prove the price comparison directly from gross
substitutes, without assuming uniqueness of a demanded bundle. -/

namespace Vohra.Items

open Finset
noncomputable section

abbrev Val (G : Type) := Finset G → ℝ
abbrev Prices (G : Type) := G → ℝ

variable {G : Type}

def net (v : Val G) (p : Prices G) (s : Finset G) := v s - ∑ x ∈ s, p x

def Demand (v : Val G) (p : Prices G) (s : Finset G) := ∀ t, net v p t ≤ net v p s

def Substitutes (v : Val G) :=
  ∀ ⦃p q : Prices G⦄, p ≤ q → ∀ ⦃s⦄, Demand v p s →
    ∃ t, Demand v q t ∧ ∀ x ∈ s, p x = q x → x ∈ t

variable [Fintype G]

def indirect (v : Val G) (p : Prices G) :=
  univ.sup' univ_nonempty (net v p)

theorem net_le (v : Val G) (p : Prices G) (s : Finset G) :
    net v p s ≤ indirect v p :=
  le_sup' (net v p) (mem_univ s)

theorem demand_exists (v : Val G) (p : Prices G) : ∃ s, Demand v p s := by
  obtain ⟨s, _, h⟩ := exists_max_image univ (net v p) univ_nonempty
  exact ⟨s, fun t => h t (mem_univ t)⟩

theorem Demand.eq {v : Val G} {p : Prices G} {s : Finset G} (h : Demand v p s) :
    net v p s = indirect v p :=
  le_antisymm (net_le _ _ _) (sup'_le _ _ (fun t _ => h t))

theorem indirect_anti (v : Val G) : Antitone (indirect v) := by
  intro p q le
  obtain ⟨s, hs⟩ := demand_exists v q
  rw [← hs.eq]
  exact (sub_le_sub_left (sum_le_sum (s := s) (fun x _ => le x)) (v s)).trans (net_le _ _ _)

variable [DecidableEq G] {v : Val G} {p q : Prices G} {a : G} {d : ℝ}

def bump (p : Prices G) (a : G) (d : ℝ) : Prices G :=
  fun x => p x + if a = x then d else 0

omit [Fintype G] in
theorem net_bump (p : Prices G) (a : G) (d : ℝ) (s : Finset G) :
    net v (bump p a d) s = net v p s - (if a ∈ s then d else 0) := by
  simp [net, bump, sum_add_distrib, ← sub_sub]

omit [Fintype G] in
theorem le_bump (p : Prices G) (a : G) (h : 0 ≤ d) : p ≤ bump p a d := by
  intro x
  simp only [bump, le_add_iff_nonneg_right]
  split <;> first | exact h | exact le_rfl

omit [Fintype G] in
theorem bump_mono (a : G) (p : Prices G) : Monotone (bump p a) := by
  intro d e h x
  unfold bump
  split <;> simp [h]

/-- For finitely many goods, if a bundle maximizes value minus price and contains an item
whose price changes by any real amount, the old best payoff minus the new best payoff is at
most that change and using this difference as the price change keeps the bundle optimal. -/
theorem switching {s : Finset G} (hs : Demand v p s) (ha : a ∈ s) (d : ℝ) :
    let l := indirect v p - indirect v (bump p a d)
    l ≤ d ∧ Demand v (bump p a l) s := by
  intro l
  have cmp := net_le v (bump p a d) s
  rw [net_bump, ite_eq_left ha, hs.eq] at cmp
  have bound : l ≤ d := by unfold l; linarith
  refine ⟨bound, ?_⟩
  intro t
  rw [net_bump, net_bump, ite_eq_left ha]
  by_cases k : a ∈ t
  · rw [ite_eq_left k]
    exact sub_le_sub_right (hs t) _
  · rw [ite_eq_right k, sub_zero, hs.eq]
    have e := net_le v (bump p a d) t
    rw [net_bump, ite_eq_right k, sub_zero] at e
    unfold l
    linarith

/-- For a buyer with real values for all bundles of finitely many goods satisfying gross
substitutes at arbitrary real item prices with all ties included, the same nonnegative increase
from the same price on one good causes at least as great a loss in best value minus cost when
all other prices start weakly higher. -/
theorem loss_mono (h : Substitutes v) (le : p ≤ q) (e : p a = q a) (hd : 0 ≤ d) :
    indirect v p - indirect v (bump p a d) ≤
      indirect v q - indirect v (bump q a d) := by
  obtain ⟨s, hs⟩ := demand_exists v p
  by_cases k : a ∈ s
  · let l := indirect v p - indirect v (bump p a d)
    obtain ⟨bound, opt⟩ := switching hs k d
    have le' : bump p a l ≤ bump q a l :=
      fun x => add_le_add_left (le x) _
    obtain ⟨t, ht, keep⟩ := h le' opt
    have at' := keep a k (by simp [bump, e])
    have eu := ht.eq
    rw [net_bump, ite_eq_left at'] at eu
    have cmp := indirect_anti v (bump_mono a q bound)
    have val := net_le v q t
    change l ≤ _
    change indirect v (bump q a d) ≤ indirect v (bump q a l) at cmp
    linarith
  · have cmp := net_le v (bump p a d) s
    rw [net_bump, ite_eq_right k, sub_zero, hs.eq] at cmp
    exact (sub_nonpos.mpr cmp).trans (sub_nonneg.mpr (indirect_anti v (le_bump q a hd)))

private def change (p d : Prices G) (s : Finset G) : Prices G :=
  fun x => p x + if x ∈ s then d x else 0

omit [Fintype G] in
private theorem change_insert (p d : Prices G) {s : Finset G} (a : G) (k : a ∉ s) :
    change p d (insert a s) = bump (change p d s) a (d a) := by
  funext x
  by_cases e : x = a
  · subst x
    simp [change, bump, k]
  · simp [change, bump, e, Ne.symm e]

private theorem many (h : Substitutes v) (le : p ≤ q) (f : Prices G) (nn : ∀ i, 0 ≤ f i)
    (same : ∀ i, p i ≠ q i → f i = 0) (s : Finset G) :
    indirect v p - indirect v (change p f s) ≤ indirect v q - indirect v (change q f s) := by
  induction s using Finset.induction_on with
  | empty =>
    have base (r : Prices G) : change r f ∅ = r := by funext i; simp [change]
    rw [base, base, sub_self, sub_self]
  | @insert a s k ih =>
    rw [change_insert _ _ a k, change_insert _ _ a k]
    by_cases e : p a = q a
    · have h' : change p f s ≤ change q f s := fun x => add_le_add_left (le x) _
      have e' : change p f s a = change q f s a := by simp [change, e]
      linarith [loss_mono h h' e' (nn a)]
    · have zero (r : Prices G) : bump r a 0 = r := by funext i; simp [bump]
      rwa [same a e, zero, zero]

/-- For any finite goods and gross-substitutes valuation, the sum of
best net payoffs at two price vectors is at least the sum at their
coordinatewise minimum and maximum. -/
theorem submodular (h : Substitutes v) (p q : Prices G) :
    indirect v (p ⊓ q) + indirect v (p ⊔ q) ≤ indirect v p + indirect v q := by
  let f : Prices G := fun i => p i - min (p i) (q i)
  have nn (i : G) : 0 ≤ f i := sub_nonneg.mpr (min_le_left _ _)
  have same (i : G) (k : (p ⊓ q) i ≠ q i) : f i = 0 := by
    have lt : p i < q i := lt_of_not_ge (fun e => k (min_eq_right e))
    simp [f, min_eq_left lt.le]
  have low : change (p ⊓ q) f univ = p := by
    funext x
    simp [change, f]
  have high : change q f univ = p ⊔ q := by
    funext x
    simp only [change, f, mem_univ, ite_true]
    change q x + (p x - min (p x) (q x)) = max (p x) (q x)
    rcases le_total (p x) (q x) with a | a
    · simp [min_eq_left a, max_eq_right a]
    · simp [min_eq_right a, max_eq_left a]
  have e := many h (inf_le_right (a := p) (b := q)) f nn same univ
  rw [low, high] at e
  linarith

end
end Vohra.Items
