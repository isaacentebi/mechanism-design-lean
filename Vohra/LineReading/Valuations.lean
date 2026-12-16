module

public import Vohra.LineReading.Simplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Page 53 requires convex values.  We check both the simple matrix and
an example in which even differences between outcome values are nonlinear.
The latter also gives all types the same ranking of consumption levels. -/

namespace Vohra.LineReading
open IC IC.Geometry Set Examples.Simplex DomainChecks
noncomputable section

def matrix (t p : Vec) : ℝ :=
  p 0 * (t 0 + 2 * t 2) + p 1 * (2 * t 0 + t 1) + p 2 * (2 * t 1 + t 2)

/-- On the full three-outcome simplex with report used as lottery and risk-neutral
quasilinear values interpolating (1,2,0), (0,1,2) and (2,0,1), values are continuous
and convex, each line admits truthful prices and equal costs for every walk, yet
the triangle x to z to y to x costs −3 and rules out any global charges. -/
theorem matrix_counterexample :
    Tested matrix id ∧ AffineValues domain matrix ∧
    (∀ t ∈ domain, Monotone (matrix t)) ∧
    (∀ p, Continuous (fun t => matrix t p) ∧ ConvexOn ℝ domain (fun t => matrix t p)) := by
  have zero : lottery 0 = id := by
    funext t i
    simp [lottery,scale,mass]
  have same : value 0 0 0 = matrix := by
    funext t p
    norm_num [value,zero,row,matrix,Fin.sum_univ_succ]
    ring
  have test := reweighted 0 0 (le_refl (0 : ℝ))
  rw [same,zero] at test
  have affine : AffineValues domain matrix := by
    intro s _ t _ a b _ _ _ p
    simp only [matrix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨test,affine,?_,?_⟩
  · intro t ht p q hp
    have h₀ := ht.1 0
    have h₁ := ht.1 1
    have h₂ := ht.1 2
    unfold matrix
    gcongr <;> exact hp _
  · intro p
    refine ⟨by unfold matrix; fun_prop,Examples.Simplex.convex,?_⟩
    intro s hs t ht a b ha hb e
    exact (affine s hs t ht a b ha hb e p).le

def numerator (t : Vec) := row (scale 1 t)

def common (t : Vec) := (1 + ∑ j, (numerator t j)^2) / (2 * (1+t 0))

def levels : Vec := ![0,3,6]

def nonlinear := value 1 common levels

private theorem pure (t : Vec) (i : Fin 3) :
    nonlinear t (vertex i) = row (lottery 1 t) i + common t + levels i := by
  fin_cases i <;> norm_num [nonlinear,value,vertex,Fin.sum_univ_succ]

private theorem squares (t : Vec) (i : Fin 3) :
    row (lottery 1 t) i + common t + levels i =
      (∑ j, (numerator t j + vertex i j)^2 / (2 * (1+t 0))) + levels i := by
  have e : row (lottery 1 t) i = numerator t i / (1+t 0) := by
    fin_cases i <;> norm_num [lottery,mass,numerator,row] <;> ring
  rw [e]
  fin_cases i <;> norm_num [common,vertex,Fin.sum_univ_succ,div_eq_mul_inv,mul_inv_rev] <;> ring

private theorem square_bound {a b x y : ℝ} (u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ab : a+b = 1) (hx : 0 < x) (hy : 0 < y) :
    (a*u + b*v)^2 / (a*x + b*y) ≤ a * (u^2 / x) + b * (v^2 / y) := by
  have h : 0 < a*x + b*y := by
    rcases ha.eq_or_lt with e | e
    · rw [← e,zero_add] at ab
      rw [← e,ab,zero_mul,zero_add,one_mul]
      exact hy
    exact add_pos_of_pos_of_nonneg (mul_pos e hx) (mul_nonneg hb hy.le)
  field_simp
  linarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x*v-y*u))]

private theorem convex_pure (i : Fin 3) :
    ConvexOn ℝ domain (fun t => row (lottery 1 t) i + common t + levels i) := by
  refine ⟨Examples.Simplex.convex,?_⟩
  intro s hs t ht a b ha hb ab
  let r := a • s + b • t
  let term (x : Vec) (j : Fin 3) := (numerator x j + vertex i j)^2 / (2 * (1+x 0))
  have bound (j : Fin 3) : term r j ≤ a * term s j + b * term t j := by
    have x : 0 < 2 * (1 + s 0) := by linarith [hs.1 0]
    have y : 0 < 2 * (1 + t 0) := by linarith [ht.1 0]
    have n : numerator r j = a * numerator s j + b * numerator t j := by
      fin_cases j <;> norm_num [numerator,row,scale,r] <;> ring
    have h : numerator r j + vertex i j =
        a * (numerator s j + vertex i j) + b * (numerator t j + vertex i j) := by
      rw [n]
      linear_combination -(vertex i j) * ab
    have d : 2 * (1 + r 0) = a * (2 * (1 + s 0)) + b * (2 * (1 + t 0)) := by
      simp only [r,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linarith
    unfold term
    rw [h,d]
    exact square_bound _ _ ha hb ab x y
  have total := Finset.sum_le_sum (s := Finset.univ) (fun j _ => bound j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at total
  simp only [smul_eq_mul,squares]
  unfold term r at total
  linarith only [total,congrArg (fun c => c * levels i) ab]

private theorem regular (p : Vec) (hp : p ∈ domain) :
    ContinuousOn (fun t => nonlinear t p) domain ∧ ConvexOn ℝ domain (fun t => nonlinear t p) := by
  refine ⟨?_,expected_convex Examples.Simplex.convex convex_pure
    ((DomainChecks.Simplex.lottery_iff p).mp hp)⟩
  simp only [nonlinear,value,squares]
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_const.mul
  refine ContinuousOn.add ?_ continuousOn_const
  apply continuousOn_finsetSum
  intro j _
  have h : Continuous (fun t => numerator t j) := by
    fin_cases j <;> norm_num [numerator,row,scale] <;> fun_prop
  refine ((h.continuousOn.add continuousOn_const).pow 2).div (by fun_prop) ?_
  intro t ht
  have e := ht.1 0
  positivity

private theorem relative :
    ¬ ∃ (u : Vec → ℝ) (f : Vec → Fin 3 → ℝ),
      AffineValues domain f ∧ ∀ t ∈ domain, ∀ i, nonlinear t (vertex i) = f t i + u t := by
  rintro ⟨u,f,hf,e⟩
  let x := vertex 0
  let y := vertex 1
  let m := (1/2 : ℝ) • x + (1/2 : ℝ) • y
  have hm : m ∈ domain :=
    Examples.Simplex.convex (mem 0) (mem 1) (by norm_num) (by norm_num) (by norm_num)
  have mid (i) : f m i = (1/2) * f x i + (1/2) * f y i :=
    hf _ (mem 0) _ (mem 1) _ _ (by norm_num) (by norm_num) (by norm_num) i
  have gap (i) : nonlinear m (vertex i) - (nonlinear x (vertex i) + nonlinear y (vertex i))/2 =
      u m - (u x + u y)/2 := by
    rw [e _ hm,e _ (mem 0),e _ (mem 1),mid]
    ring
  have bad := (gap 0).trans (gap 2).symm
  simp only [pure] at bad
  norm_num [m,x,y,vertex,row,lottery,scale,mass,levels] at bad
  linarith

private theorem increasing (test : Tested nonlinear (lottery 1)) (t : Vec) (ht : t ∈ domain) :
    Monotone (nonlinear t) ∧ StrictMono (fun i => nonlinear t (vertex i)) := by
  have q : lottery 1 t ∈ domain := by
    rw [← test.attained]
    exact ⟨t,ht,rfl⟩
  have bounds (i : Fin 3) : 0 ≤ row (lottery 1 t) i ∧ row (lottery 1 t) i ≤ 2 := by
    fin_cases i <;> norm_num [row] <;> constructor <;>
      linarith only [q.1 0,q.1 1,q.1 2,q.2]
  constructor
  · intro p r h
    unfold nonlinear value
    apply Finset.sum_le_sum
    intro i _
    have c : 0 ≤ common t := by
      have h₀ := ht.1 0
      unfold common
      positivity
    have l : 0 ≤ levels i := by fin_cases i <;> norm_num [levels]
    exact mul_le_mul_of_nonneg_right (h i) (add_nonneg (add_nonneg (bounds i).1 c) l)
  · intro i j hij
    simp only [pure]
    have gap : levels i + 3 ≤ levels j := by
      fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [levels]
    linarith only [(bounds i).2,(bounds j).1,gap]

/-- With three ordered outcomes, private types on the full simplex, risk-neutral quasilinear
payoffs and the lottery obtained by doubling the first report weight and renormalizing,
even continuous convex values with nonlinear differences and a common strict ranking can
give every line truthful prices and equal costs for all walks while ruling out global prices. -/
theorem nonlinear_counterexample :
    Tested nonlinear (lottery 1) ∧
    (∀ p ∈ domain, ContinuousOn (fun t => nonlinear t p) domain ∧
      ConvexOn ℝ domain (fun t => nonlinear t p)) ∧
    (∀ t ∈ domain, Monotone (nonlinear t) ∧ StrictMono (fun i => nonlinear t (vertex i))) ∧
    ¬ ∃ (u : Vec → ℝ) (f : Vec → Fin 3 → ℝ),
      AffineValues domain f ∧ ∀ t ∈ domain, ∀ i, nonlinear t (vertex i) = f t i + u t := by
  have test := reweighted common levels zero_le_one
  exact ⟨test,regular,increasing test,relative⟩

end
end Vohra.LineReading
