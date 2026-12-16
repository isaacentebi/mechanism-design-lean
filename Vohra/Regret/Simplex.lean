module

public import Vohra.Simplex

@[expose] public section

/-! Page 71, Example 11. The three vertex reports force a gain of at least
one even when prices depend arbitrarily on the entire lottery. Bounding
the gain for mixed types and reports shows that this lower bound is sharp. -/

namespace Vohra.Examples.Simplex
open IC IC.Geometry
noncomputable section

abbrev simplexTable : Table domain ℝ := restricted domain v id

def corner (i : Fin 3) : domain := ⟨vertex i, mem i⟩

def RegretBound (e : ℝ) (p : domain → ℝ) :=
  ∀ t r, gain simplexTable p t r ≤ e

/-- On Example 11’s full probability simplex with each report used as its lottery,
affine private values (2,3,0), (0,2,3) and (3,0,2) at the vertices and any real
charges, the three cyclic changes of vertex reports raise expected value minus
charge by three in total. -/
theorem vertex_gains (p : domain → ℝ) :
    gain simplexTable p (corner 0) (corner 1) +
    gain simplexTable p (corner 1) (corner 2) +
    gain simplexTable p (corner 2) (corner 0) = 3 := by
  norm_num [gain, simplexTable, restricted, corner, v, vertex]
  ring

/-- On Example 11’s full simplex with each report used as its lottery and affine
vertex values (2,3,0), (0,2,3) and (3,0,2), any real charges limiting gains in
expected value minus charge to one must price all three vertices equally and let
each of the three cyclic changes of vertex reports gain exactly one. -/
theorem vertex_ties {p : domain → ℝ} (h : RegretBound 1 p) :
    p (corner 0) = p (corner 1) ∧ p (corner 1) = p (corner 2) ∧
    gain simplexTable p (corner 0) (corner 1) = 1 ∧
    gain simplexTable p (corner 1) (corner 2) = 1 ∧
    gain simplexTable p (corner 2) (corner 0) = 1 := by
  have a := h (corner 0) (corner 1)
  have b := h (corner 1) (corner 2)
  have c := h (corner 2) (corner 0)
  norm_num [gain, simplexTable, restricted, corner, v, vertex] at a b c ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

-- The truthful expected value is (3 + the squared length of t) / 2.
private theorem diagonal (t : domain) :
    simplexTable t t = (3 + t.val 0 ^ 2 + t.val 1 ^ 2 + t.val 2 ^ 2) / 2 := by
  have h : (t.val 0 + t.val 1 + t.val 2) ^ 2 = 1 := by rw [t.property.2, one_pow]
  change v t t = _
  unfold v
  linarith only [h]

-- Subtracting one plus coordinate i leaves half the squared distance to vertex i.
private theorem coordinate (t : domain) (i : Fin 3) :
    1 + t.val i ≤ simplexTable t t := by
  rw [diagonal]
  fin_cases i <;> norm_num <;>
    linarith only [sq_nonneg (1 - t.val 0), sq_nonneg (1 - t.val 1), sq_nonneg (1 - t.val 2),
      sq_nonneg (t.val 0), sq_nonneg (t.val 1), sq_nonneg (t.val 2)]

private theorem average (t : domain) {a b c d : ℝ} (ha : a ≤ d) (hb : b ≤ d) (hc : c ≤ d) :
    a * t.val 0 + b * t.val 1 + c * t.val 2 ≤ d := by
  calc
    _ ≤ d * t.val 0 + d * t.val 1 + d * t.val 2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha (t.property.1 0))
        (mul_le_mul_of_nonneg_right hb (t.property.1 1)))
        (mul_le_mul_of_nonneg_right hc (t.property.1 2))
    _ = d := by rw [← mul_add, ← mul_add, t.property.2, mul_one]

/-- On the full three-outcome simplex with reports used as lotteries and values
interpolated linearly from (2,3,0), (0,2,3) and (3,0,2), the expected value of any
report for any true type exceeds neither type’s own truthful value by more than one. -/
theorem value_bounds (t r : domain) :
    simplexTable t r ≤ simplexTable t t + 1 ∧ simplexTable t r ≤ simplexTable r r + 1 := by
  constructor
  · change v t r ≤ _
    unfold v
    apply average r
    · linarith only [coordinate t 2, t.property.2, t.property.1 1]
    · linarith only [coordinate t 0, t.property.2, t.property.1 2]
    · linarith only [coordinate t 1, t.property.2, t.property.1 0]
  have h : simplexTable t r = (2 * r.val 0 + 3 * r.val 1) * t.val 0 +
      (2 * r.val 1 + 3 * r.val 2) * t.val 1 + (2 * r.val 2 + 3 * r.val 0) * t.val 2 := by
    change v t r = _
    unfold v
    ring
  rw [h]
  apply average t
  · linarith only [coordinate r 1, r.property.2, r.property.1 2]
  · linarith only [coordinate r 2, r.property.2, r.property.1 0]
  · linarith only [coordinate r 0, r.property.2, r.property.1 1]

/-- For Example 11’s full simplex with each report used as its lottery, affine
vertex values (2,3,0), (0,2,3) and (3,0,2) and payoff equal to expected value
minus charge, any constant real charge gives maximum reporting gain one and
makes every honest payoff nonnegative exactly when it is at most 5/3. -/
theorem constant_regret (c : ℝ) :
    IsGreatest {z : ℝ | ∃ t r, gain simplexTable (fun _ => c) t r = z} 1 ∧
    (IR simplexTable (fun _ => c) ↔ c ≤ 5 / 3) := by
  constructor
  · refine ⟨⟨corner 0, corner 1, ?_⟩, ?_⟩
    · norm_num [gain, simplexTable, restricted, corner, v, vertex]
    rintro z ⟨t,r,rfl⟩
    unfold gain
    linarith only [(value_bounds t r).1]
  constructor
  · intro h
    let center : domain := ⟨fun _ => 1/3, by constructor <;> norm_num⟩
    have hc := h center
    rw [diagonal] at hc
    norm_num [center] at hc
    linarith
  intro h t
  rw [diagonal]
  linarith only [h, t.property.2, sq_nonneg (t.val 0 - 1/3), sq_nonneg (t.val 1 - 1/3),
    sq_nonneg (t.val 2 - 1/3)]

/-- On the full simplex with reports used as lotteries, affine vertex values
(2,3,0), (0,2,3) and (3,0,2) and payoff equal to expected value minus charge,
charging each report its own truthful value gives the greatest real prices with
nonnegative truthful payoffs and all reporting gains bounded by one. -/
theorem greatest_prices :
    IsGreatest {p | RegretBound 1 p ∧ IR simplexTable p} (fun t => simplexTable t t) := by
  refine ⟨⟨?_, fun t => by simp⟩, ?_⟩
  · intro t r
    unfold gain
    linarith only [(value_bounds t r).2]
  exact fun _ hp t => sub_nonneg.mp (hp.2 t)

/-- On Example 11’s full simplex with each report used as its lottery, affine
vertex values (2,3,0), (0,2,3) and (3,0,2) and payoff equal to expected value
minus charge, the smallest possible upper bound on gains from changing reports
under arbitrary real charges is one, with or without a zero outside option. -/
theorem least_regret :
    IsLeast {e | ∃ p, RegretBound e p} 1 ∧
    IsLeast {e | ∃ p, RegretBound e p ∧ IR simplexTable p} 1 := by
  have lower {e : ℝ} {p : domain → ℝ} (h : RegretBound e p) : 1 ≤ e := by
    linarith only [vertex_gains p, h (corner 0) (corner 1),
      h (corner 1) (corner 2), h (corner 2) (corner 0)]
  exact ⟨⟨⟨_,greatest_prices.1.1⟩, fun _ ⟨_,h⟩ => lower h⟩,
    ⟨⟨_,greatest_prices.1⟩, fun _ ⟨_,h,_⟩ => lower h⟩⟩

end
end Vohra.Examples.Simplex
