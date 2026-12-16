module

public import Vohra.Efficiency.Complement

@[expose] public section

/-! Section 5.6. A demand-only price path cannot implement the required
payments on two observationally indistinguishable profiles. We allow
discontinuities, nonlinear bundle charges and different prices for each buyer. -/

namespace Vohra.Efficiency.TwoGoods
noncomputable section

abbrev Time := Set.Icc (0 : ℝ) 1
def finish : Time := ⟨1, le_rfl.trans zero_le_one, le_rfl⟩
abbrev Auction (I : Type) := Profile I → Time → Profile I

structure Ascending {I : Type} (P : Auction I) : Prop where
  increases : ∀ v i x, Monotone fun t => P v t i x
  noGift : ∀ v t i, 0 ≤ P v t i noneB
  observed : ∀ v v', (∀ t i x, Demand (v i) (P v t i) x ↔ Demand (v' i) (P v t i) x) →
    P v' = P v

variable {I : Type}

def Reproduces [DecidableEq I] [Fintype I] (P : Auction I) (v : Profile I) :=
  ∃ r, EfficientAt v r ∧ ∀ i, P v finish i (bundle r i) = charge v r i

private theorem demand_shift {p v v' : Bundle → ℝ} {d : ℝ}
    (a : v noneB - p noneB < v left - p left)
    (b : v' noneB - p noneB < v' left - p left)
    (shift : ∀ x, x ≠ noneB → v' x = v x + d) {x : Bundle} (h : Demand v p x) :
    Demand v' p x := by
  have k : x ≠ noneB := by
    rintro rfl
    exact a.not_ge (h left)
  have nonempty (y : Bundle) (e : y ≠ noneB) : v' y - p y ≤ v' x - p x := by
    rw [shift y e, shift x k]
    linarith [h y]
  intro y
  by_cases e : y = noneB
  · subst y
    exact b.le.trans (nonempty _ (by decide))
  exact nonempty _ e

/-- If a buyer values the first good and the pair equally above a nonnegative amount a and
values the second good and nothing at zero, then at a first-good price at most a and a
nonnegative price for nothing, adding the same nonnegative amount to all nonempty bundle values
preserves every best choice by value minus price. -/
theorem same_demand (u : Premium) {d : ℝ} (hd : 0 ≤ d) {p : Bundle → ℝ}
    (empty : 0 ≤ p noneB) (cheap : p left ≤ u.a) (x : Bundle) :
    Demand (u.third 0) p x ↔ Demand (u.third d) p x := by
  have wins (z : ℝ) (hz : 0 ≤ z) :
      u.third z noneB - p noneB < u.third z left - p left := by
    change 0 - p noneB < u.a + u.y / 2 + z - p left
    linarith [u.hy]
  have add (x : Bundle) (e : x ≠ noneB) : u.third d x = u.third 0 x + d := by
    rcases x with ⟨_|_, _|_⟩ <;> simp [Premium.third, menu] at e ⊢
  exact ⟨demand_shift (wins 0 le_rfl) (wins d hd) add,
    demand_shift (d := -d) (wins d hd) (wins 0 le_rfl)
      (fun z k => by rw [add z k]; ring)⟩

variable [DecidableEq I] [Fintype I]

/-- In the finite two-good example with three distinct bidders, nonnegative base values and a
positive pair premium, nondecreasing prices with no subsidy for nothing and identical paths
for matching demands along one path cannot deliver efficient VCG sales for both shifts of
bidder three, zero and a quarter of the premium. -/
theorem incompatible (w : Trio I) (u : Premium) {P : Auction I} (h : Ascending P)
    (one : Reproduces P (profile w u 0)) (two : Reproduces P (profile w u (u.y / 4))) :
    False := by
  obtain ⟨r, hr, pr⟩ := one
  obtain ⟨s, hs, ps⟩ := two
  have pos := u.hy
  obtain ⟨rfl, a, b⟩ := forced_prices w u le_rfl (by linarith) hr
  obtain ⟨rfl, c, _⟩ := forced_prices w u (by linarith) (by linarith) hs
  have final : P (profile w u 0) finish w.three left = u.a := by
    have e := (pr w.three).trans b
    simpa [split, bundle, w.th, left] using e
  have eq : P (profile w u (u.y / 4)) = P (profile w u 0) := by
    apply h.observed
    intro t i x
    by_cases e : i = w.three
    · subst i
      rw [profile_three, profile_three]
      exact same_demand u (by linarith) (h.noGift _ _ _)
        ((h.increases _ _ _ (show t ≤ finish from t.2.2)).trans_eq final) _
    · have stay : profile w u 0 i = profile w u (u.y / 4) i := by simp [profile, e]
      rw [stay]
  have m := (pr w.two).trans a
  have n := (ps w.two).trans c
  rw [eq, m] at n
  linarith

/-- (Theorem 5.6.1) With two goods and a finite group of at least three buyers maximizing value
minus price, nonnegative monotone private values and zero value for nothing, one fixed buyer who
values the pair above the sum of its parts admits two profiles of gross-substitutes opponents
that rule out efficient sales at final VCG quotes whenever personalized prices never fall,
receiving nothing is never subsidized and matching full demands along one path force identical
paths. -/
theorem ascending_impossible (w : Trio I) {v : Bundle → ℝ} (hv : Valid v)
    (fail : ¬Substitutes v) :
    ∃ f g : Profile I, f w.one = v ∧ g w.one = v ∧
      (∀ i, Valid (f i) ∧ Valid (g i)) ∧
      (∀ i, i ≠ w.one → Substitutes (f i) ∧ Substitutes (g i)) ∧
      ∀ P : Auction I, Ascending P → ¬(Reproduces P f ∧ Reproduces P g) := by
  have gap := lt_of_not_ge (mt (substitutes_iff hv.1).mpr fail)
  let u : Premium := ⟨v left, v right, v both - (v left + v right),
    hv.2.1, hv.2.2.1, sub_pos.mpr gap⟩
  have eq : u.first = v := by
    have sum : u.a + u.b + u.y = v both := by unfold u; simp
    rw [Premium.first, sum]
    exact (menu_eq hv.1).symm
  have k : 0 ≤ u.y / 4 := by linarith [u.hy]
  refine ⟨profile w u 0, profile w u (u.y / 4), (profile_one w u _).trans eq,
    (profile_one w u _).trans eq, ?_, ?_, ?_⟩
  · exact fun i => ⟨profile_valid w u le_rfl i, profile_valid w u k i⟩
  · exact fun i hi => ⟨others_substitutes w u le_rfl i hi, others_substitutes w u k i hi⟩
  · exact fun _ h h' => incompatible w u h h'.1 h'.2

end
end Vohra.Efficiency.TwoGoods
