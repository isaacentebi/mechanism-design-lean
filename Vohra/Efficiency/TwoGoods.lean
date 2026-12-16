module

public import Vohra.Efficiency.Pivot
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option

@[expose] public section

/-! Section 5.6. A bundle records membership of each of the two objects.
Demand includes every tie. Gross substitutes uses anonymous item prices,
while the ascending auction can use personalized nonlinear prices. -/

namespace Vohra.Efficiency.TwoGoods
open Finset
noncomputable section

abbrev Bundle := Bool × Bool
abbrev noneB : Bundle := (false, false)
abbrev left : Bundle := (true, false)
abbrev right : Bundle := (false, true)
abbrev both : Bundle := (true, true)

def menu (a b c : ℝ) : Bundle → ℝ
  | (false, false) => 0
  | (true, false) => a
  | (false, true) => b
  | (true, true) => c

def Valid (v : Bundle → ℝ) := v noneB = 0 ∧ 0 ≤ v left ∧ 0 ≤ v right ∧
  v left ≤ v both ∧ v right ≤ v both

def Demand (v p : Bundle → ℝ) (x : Bundle) :=
  ∀ y, v y - p y ≤ v x - p x

def item (p q : ℝ) := menu p q (p + q)

def Substitutes (v : Bundle → ℝ) :=
  ∀ p q p' q' x, p ≤ p' → q ≤ q' → Demand v (item p q) x →
    ∃ z, Demand v (item p' q') z ∧
      (p = p' → x.1 = true → z.1 = true) ∧ (q = q' → x.2 = true → z.2 = true)

theorem choices (v p : Bundle → ℝ) : ∃ z, Demand v p z := by
  obtain ⟨z, _, h⟩ := exists_max_image univ (fun z => v z - p z) univ_nonempty
  exact ⟨z, fun y => h y (mem_univ _)⟩

private theorem keep_left {a b c p q q' : ℝ} (h : c ≤ a + b) (le : q ≤ q')
    {x : Bundle} (k : x.1 = true) (d : Demand (menu a b c) (item p q) x) :
    ∃ z, Demand (menu a b c) (item p q') z ∧ z.1 = true := by
  have n := d noneB
  have r := d right
  have l := d left
  have t := d both
  rcases x with ⟨u, w⟩
  change u = true at k
  subst u
  cases w
  · refine ⟨left, ?_, rfl⟩
    rintro ⟨_|_, _|_⟩ <;> simp [item, menu] at n r l t ⊢ <;> linarith
  · by_cases f : a - p ≤ c - (p + q')
    · refine ⟨both, ?_, rfl⟩
      rintro ⟨_|_, _|_⟩ <;> simp [item, menu] at n r l t ⊢ <;> linarith
    · refine ⟨left, ?_, rfl⟩
      rintro ⟨_|_, _|_⟩ <;> simp [item, menu] at n r l t ⊢ <;> linarith

theorem swap_demand {a b c p q : ℝ} {x : Bundle} (d : Demand (menu a b c) (item p q) x) :
    Demand (menu b a c) (item q p) x.swap := by
  have e (a b c : ℝ) (y : Bundle) : menu b a c y = menu a b c y.swap := by
    rcases y with ⟨_|_, _|_⟩ <;> rfl
  intro y
  unfold item
  rw [add_comm q p, e a b, e a b, e p q, e p q, Prod.swap_swap]
  exact d _

theorem menu_substitutes {a b c : ℝ} (h : c ≤ a + b) : Substitutes (menu a b c) := by
  intro p q p' q' x hp hq d
  by_cases lp : p = p' ∧ x.1 = true
  · obtain ⟨rfl, k⟩ := lp
    by_cases e : q = q'
    · subst q'
      exact ⟨x, d, fun _ t => t, fun _ t => t⟩
    obtain ⟨z, dz, lz⟩ := keep_left h hq k d
    exact ⟨z, dz, fun _ _ => lz, fun eq => (e eq).elim⟩
  by_cases rp : q = q' ∧ x.2 = true
  · obtain ⟨rfl, k⟩ := rp
    obtain ⟨z, dz, lz⟩ := keep_left (by rw [add_comm]; exact h) hp k (swap_demand d)
    exact ⟨z.swap, swap_demand dz, fun e k => (lp ⟨e, k⟩).elim, fun _ _ => lz⟩
  obtain ⟨z, dz⟩ := choices (menu a b c) (item p' q')
  exact ⟨z, dz, fun e k => (lp ⟨e, k⟩).elim, fun e k => (rp ⟨e, k⟩).elim⟩

theorem menu_eq {v : Bundle → ℝ} (h : v noneB = 0) : v = menu (v left) (v right) (v both) := by
  funext x
  rcases x with ⟨_|_, _|_⟩
  · exact h
  all_goals rfl

/-- For one buyer with real values for two goods and zero for nothing, counting all bundles tied
for best value less the sum of arbitrary real item prices, gross substitutes holds exactly when
the pair is worth at most the sum of the two single goods. -/
theorem substitutes_iff {v : Bundle → ℝ} (h : v noneB = 0) :
    Substitutes v ↔ v both ≤ v left + v right := by
  constructor
  · intro hs
    by_contra! e
    let a := v left
    let b := v right
    let c := v both
    let p := (a + c - b) / 2
    have big : a + b < c := e
    rw [menu_eq h] at hs
    have d : Demand (menu a b c) (item p b) both := by
      rintro ⟨_|_, _|_⟩ <;> simp [item, menu, p] <;> linarith
    obtain ⟨⟨u, w⟩, k, l, _⟩ := hs p b p (c - a) both le_rfl (by linarith) d
    have f : u = true := l rfl rfl
    subst u
    have z : menu a b c noneB - item p (c - a) noneB ≤
        menu a b c (true, w) - item p (c - a) (true, w) := k noneB
    cases w <;> simp [item, menu, p] at z <;> linarith
  · intro small
    rw [menu_eq h]
    exact menu_substitutes small

end
end Vohra.Efficiency.TwoGoods
