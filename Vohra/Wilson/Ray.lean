module

public import Vohra.Wilson.Geometry
public import Vohra.Optimal.Ironing

@[expose] public section

/-! Section 6.5.1. First optimize against all truthful comparisons on just
one ray. The relaxed optimum will also respect every omitted comparison. -/

namespace Vohra.Wilson
open Finset IC Optimal
noncomputable section

variable {T : Type} [LinearOrder T] [Fintype T]

def positivePart (x : T → ℝ) (i : T) := max 0 (x i)

def rayProfit (f : T → ℝ) (q : T → ℝ × ℝ) (p : T → ℝ) : ℝ :=
  ∑ i, f i * (p i - expense (q i))

def rayBound (f w : T → ℝ) : ℝ := ∑ i, f i * score (w i) (positivePart w i)

variable {r x p f w : T → ℝ}

theorem previous {i j : T} (h : j < i) : ∃ k, j ≤ k ∧ k < i ∧ nextType k = i := by
  let S := univ.filter (fun t => t < i)
  have hj : j ∈ S := mem_filter.mpr ⟨mem_univ _, h⟩
  let k := S.max' ⟨j,hj⟩
  have hk : k < i := (mem_filter.mp (S.max'_mem ⟨j,hj⟩)).2
  refine ⟨k, S.le_max' j hj, hk, (next_le hk).eq_or_lt.resolve_right ?_⟩
  intro hn
  have : nextType k ≤ k := S.le_max' _ (mem_filter.mpr ⟨mem_univ _, hn⟩)
  exact (not_lt.mpr this) (lt_next hk)

/-- On a finite ray with strictly increasing nonnegative radii, truth and voluntary participation bound charges by the discrete envelope of the positive projections, even for signed bundles. -/
theorem signed_price_bound (hr : StrictMono r) (hr0 : ∀ i, 0 ≤ r i)
    (hp : Honest (table (linear r) x) p) (hu : IR (table (linear r) x) p) (i : T) :
    p i ≤ price r (positivePart x) i := by
  have hm := hp.monotone (linear_dd hr)
  have bound : rent (linear r) (positivePart x) i ≤ r i * x i - p i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hz : ∀ j, j < i → x j ≤ 0
      · have he : rent (linear r) (positivePart x) i = 0 := by
          apply sum_eq_zero
          intro j hj
          simp [increment, linear, positivePart, max_eq_left (hz j (mem_filter.mp hj).2)]
        rw [he]
        exact hu i
      push Not at hz
      obtain ⟨j,hji,hj⟩ := hz
      obtain ⟨k,hjk,hk,hnext⟩ := previous hji
      have step := rent_next (linear r) (positivePart x) k
      simp only [increment, linear, hnext, positivePart, max_eq_right (hj.le.trans (hm hjk))] at step
      have hh := hp i k
      unfold table linear at hh
      linarith [ih k hk]
  change p i ≤ r i * max 0 (x i) - rent (linear r) (positivePart x) i
  linarith [mul_le_mul_of_nonneg_left (le_max_right 0 (x i)) (hr0 i)]

omit [LinearOrder T] in
theorem weighted_eq {u v : T → ℝ} (hf : ∀ i, 0 < f i) (h : ∀ i, u i ≤ v i)
    (he : ∑ i, f i * u i = ∑ i, f i * v i) (i : T) : u i = v i := by
  have hle : ∀ i ∈ (univ : Finset T), f i * u i ≤ f i * v i :=
    fun i _ => mul_le_mul_of_nonneg_left (h i) (hf i).le
  exact mul_left_cancel₀ (hf i).ne' ((sum_eq_sum_iff_of_le hle).mp he i (mem_univ i))

private theorem scalar_score (hf : ∀ i, 0 < f i)
    (hw : Ironed f (virtual f r) w) (hm : Monotone x) :
    ∑ i, f i * (price r x i - x i ^ 2 / 2) ≤ ∑ i, f i * score (w i) (x i) := by
  simp only [score, mul_sub, sum_sub_distrib, virtual_identity hf, ← mul_assoc]
  exact sub_le_sub (hw.bound x hm) le_rfl

/-- For any positive finite weights and ironed virtual values, a radial bundle of length the positive ironed score and its discrete envelope price attain the ray's virtual-profit bound. -/
theorem ray_attains (hf : ∀ i, 0 < f i) (hw : Ironed f (virtual f r) w) (a : ℝ) :
    rayProfit f (fun i => ray a (positivePart w i)) (price r (positivePart w)) =
      rayBound f w := by
  have he := hw.exact_on_pools (positivePart w) (by
    intro i j hij
    simp [positivePart, hij])
  simp only [rayProfit, rayBound, expense_ray, score, mul_sub, sum_sub_distrib,
    virtual_identity hf, ← mul_assoc, he]

/-- For one buyer whose private two-good values lie at finitely many strictly increasing
nonnegative radii on one ray with positive weights, payoff equal to the dot product of type and
bundle minus price and cost equal to half the squared bundle length, the unique profit maximum
over signed bundles with honesty along the ray and participation at zero aligns each bundle with
that ray, sets its length to the ironed virtual value floored at zero and charges the discrete
envelope price (6.5.1). -/
theorem ray_optimum (hr : StrictMono r) (hr0 : ∀ i, 0 ≤ r i) (hf : ∀ i, 0 < f i)
    (hw : Ironed f (virtual f r) w) (a : ℝ) (q : T → ℝ × ℝ)
    (hp : Honest (table (linear r) (project a ∘ q)) p)
    (hu : IR (table (linear r) (project a ∘ q)) p) :
    rayProfit f q p ≤ rayBound f w ∧
    (rayProfit f q p = rayBound f w →
      q = (fun i => ray a (positivePart w i)) ∧ p = price r (positivePart w)) := by
  let y := positivePart (project a ∘ q)
  have hm : Monotone y := monotone_const.max (hp.monotone (linear_dd hr))
  have pbound (i : T) : p i ≤ price r y i := signed_price_bound hr hr0 hp hu i
  have cbound (i : T) : y i ^ 2 / 2 ≤ expense (q i) := (projection_cost a (q i)).1
  have hb (i : T) : p i - expense (q i) ≤ price r y i - y i ^ 2 / 2 :=
    sub_le_sub (pbound i) (cbound i)
  have h1 : rayProfit f q p ≤ ∑ i, f i * (price r y i - y i ^ 2 / 2) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hf i).le
  have h2 := scalar_score hf hw hm
  have hs (i : T) : score (w i) (y i) ≤ score (w i) (positivePart w i) :=
    (score_max _ (le_max_left _ _)).1
  have h3 : ∑ i, f i * score (w i) (y i) ≤ rayBound f w :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (hf i).le
  refine ⟨h1.trans (h2.trans h3), fun he => ?_⟩
  have e1 := weighted_eq hf hb (h1.antisymm ((h2.trans h3).trans he.ge))
  have e3 := weighted_eq hf hs (h3.antisymm (he.ge.trans (h1.trans h2)))
  have hy : y = positivePart w := funext fun i =>
    (score_max (w i) (show 0 ≤ y i from le_max_left _ _)).2 (e3 i)
  rw [← hy]
  constructor
  · funext i
    apply (projection_cost a (q i)).2
    change y i ^ 2 / 2 = expense (q i)
    linarith [pbound i, cbound i, e1 i]
  · funext i
    linarith [pbound i, cbound i, e1 i]

end
end Vohra.Wilson
