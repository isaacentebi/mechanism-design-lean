module

public import Vohra.DomainChecks.Simplex

@[expose] public section

/-! Theorem 4.2.13. A common quadratic term leaves the incentive
comparisons unchanged. A second quadratic term, weighted by the
probability of outcome zero, makes even a value difference nonlinear. -/

namespace Vohra.DomainChecks.Simplex
open IC IC.Geometry Set Module Vohra.Examples.Simplex
noncomputable section

def w (k : ℝ) (t p : Vec) : ℝ := v t p + (1 + k * p 0) * (t 0)^2

/-- At every lottery the perturbed valuation is the expectation of the three
pure-outcome values, for any real coefficient k. -/
theorem expected_sum (k : ℝ) (t p : Vec) (hp : p ∈ domain) :
    w k t p = ∑ i, p i * w k t (vertex i) := by
  norm_num [Fin.sum_univ_succ,w,v,vertex]
  linarith only [congrArg (fun c => c * (t 0)^2) hp.2]

/-- At k=0 the added term depends only on type and leaves every truthful
price schedule on every subset unchanged. -/
theorem same_prices (D : Set Vec) (p : D → ℝ) :
    Honest (restricted D (w 0) id) p ↔ Honest (restricted D v id) p := by
  constructor
  all_goals
    intro hp t r
    have e := hp t r
    simp only [restricted,w,zero_mul,add_zero] at e ⊢
    linarith

variable {k : ℝ}

/-- For nonnegative k the perturbed value of each lottery is continuous and
convex in the three-coordinate type on the entire simplex. -/
theorem regular (hk : 0 ≤ k) (p : Vec) (hp : p ∈ domain) :
    Continuous (fun t => w k t p) ∧ ConvexOn ℝ domain (fun t => w k t p) := by
  refine ⟨by unfold w v; fun_prop,Examples.Simplex.convex,?_⟩
  intro s hs t ht a b ha hb e
  have eq := affine s hs t ht a b ha hb e p
  have gap : (a * s 0 + b * t 0)^2 ≤ a * (s 0)^2 + b * (t 0)^2 := by
    linarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (s 0 - t 0)),
      congrArg (fun z => z * (a * s 0 ^ 2 + b * t 0 ^ 2)) e]
  have pos : 0 ≤ 1 + k * p 0 := add_nonneg zero_le_one (mul_nonneg hk (hp.1 _))
  simp only [w,eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left gap pos]

/-- Even at k=0 the pure-outcome values fail the affine midpoint identity. -/
theorem not_affine (k : ℝ) : ¬ AffineValues domain (w k) := by
  intro h
  have e := h _ (mem 0) _ (mem 1) (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
    (vertex 1)
  norm_num [w,v,vertex,Pi.add_apply,Pi.smul_apply] at e

/-- For positive k no type-dependent common adjustment can make all three
pure-outcome values affine, because one relative value violates the midpoint identity. -/
theorem nonlinear_gap (hk : 0 < k) :
    ¬ ∃ (u : Vec → ℝ) (f : Vec → Fin 3 → ℝ),
      AffineValues domain f ∧ ∀ t ∈ domain, ∀ i, w k t (vertex i) = f t i + u t := by
  rintro ⟨u,f,hf,he⟩
  let m := (1/2 : ℝ) • vertex 0 + (1/2 : ℝ) • vertex 1
  have hm : m ∈ domain :=
    Examples.Simplex.convex (mem 0) (mem 1) (by norm_num) (by norm_num) (by norm_num)
  have mid (i) : f m i = (1/2) * f (vertex 0) i + (1/2) * f (vertex 1) i :=
    hf _ (mem 0) _ (mem 1) _ _ (by norm_num) (by norm_num) (by norm_num) i
  have gap (i) : w k m (vertex i) - (w k (vertex 0) (vertex i) + w k (vertex 1) (vertex i))/2 =
      u m - (u (vertex 0) + u (vertex 1))/2 := by
    rw [he _ hm,he _ (mem 0),he _ (mem 1),mid]
    ring
  have h := (gap 0).trans (gap 1).symm
  norm_num [m,w,v,vertex,Pi.add_apply,Pi.smul_apply] at h
  linarith

/-- The extra contribution to the two-cycle slack is a nonnegative multiple
of the squared change in the first probability when k is nonnegative. -/
theorem two_cycle (hk : 0 ≤ k) : Geometry.Pairwise domain (w k) id := by
  intro s hs t ht
  have h := pairs s hs t ht
  simp only [w,id_eq] at h ⊢
  linarith only [h,mul_nonneg (mul_nonneg hk (add_nonneg (hs.1 0) (ht.1 0)))
    (sq_nonneg (s 0 - t 0))]

/-- With k nonnegative, splitting an arc anywhere between its reports still
weakly decreases its length for the identity lottery allocation. -/
theorem splits (hk : 0 ≤ k) : Decomposes domain (w k) id := by
  intro s hs t ht m hm
  have h := line_counterexample.1 s hs t ht m hm
  have hm' := Examples.Simplex.convex.segment_subset hs ht hm
  have nonneg := add_nonneg (ht.1 0) (hm'.1 0)
  rw [segment_eq_image] at hm
  obtain ⟨a,ha,rfl⟩ := hm
  simp only [arc,table,w,id_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h nonneg ⊢
  linarith only [h,mul_nonneg (mul_nonneg (mul_nonneg hk nonneg)
    (mul_nonneg ha.1 (sub_nonneg.mpr ha.2))) (sq_nonneg (s 0 - t 0))]

/-- If k is less than three, the incentive constraints at the three pure
vertices alone contradict the existence of a single schedule of charges. -/
theorem no_prices (hk : k < 3) : ¬ Implementable (restricted domain (w k) id) := by
  intro h
  obtain ⟨p,hp⟩ := implements_iff.mp h
  have a := hp _ (mem 0) _ (mem 1)
  have b := hp _ (mem 1) _ (mem 2)
  have c := hp _ (mem 2) _ (mem 0)
  norm_num [w,v,vertex] at a b c
  linarith

/-- For one risk-neutral quasilinear buyer with private type (x,y,z) on the full probability simplex
and continuous convex values 2x + 3z + (1 + k)x², 3x + 2y + x² and 3y + 2z + x² for 0 ≤ k < 3, using
each report as a three-outcome lottery allows truthful prices on every collinear subset and never
raises arc cost on subdivision, yet no real prices work globally (Theorem 4.2.13). -/
theorem nonlinear_counterexample (hk : 0 ≤ k) (hu : k < 3) :
    Convex ℝ domain ∧ finrank ℝ (vectorSpan ℝ domain) = 2 ∧
    (∀ p, p ∈ domain ↔ IsLottery p) ∧
    (∀ p ∈ domain, Continuous (fun t => w k t p) ∧ ConvexOn ℝ domain (fun t => w k t p)) ∧
    (∀ t p, p ∈ domain → w k t p = ∑ i, p i * w k t (vertex i)) ∧
    ¬ AffineValues domain (w k) ∧ Decomposes domain (w k) id ∧
    (∀ D ⊆ domain, finrank ℝ (vectorSpan ℝ D) ≤ 1 → Implementable (restricted D (w k) id)) ∧
    ¬ Implementable (restricted domain (w k) id) := by
  refine ⟨Examples.Simplex.convex,dimension,lottery_iff,regular hk,expected_sum k,
    not_affine k,splits hk,?_,no_prices hu⟩
  intro D hD hd
  exact ((splits hk).segment_prices Examples.Simplex.convex (two_cycle hk)).lines
    hD (line_types D hd)

end
end Vohra.DomainChecks.Simplex
