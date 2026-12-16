module

public import Vohra.LineReading.Walks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! As on page 71, the reports are three probabilities.  The rows of our
variant are (1,0,2), (2,1,0), (0,2,1).  Removing the all-ones matrix leaves
a skew-symmetric matrix.  The optional reweighting below maps lines to
lines and will let us test genuinely nonlinear value differences as well. -/

namespace Vohra.LineReading
open IC IC.Geometry Network Set Module Examples.Simplex DomainChecks
attribute [local instance] Network.complete
noncomputable section

/-- In the page 41 graph the negative triangle goes from report to truth. -/
structure Tested (w : Vec → Vec → ℝ) (g : Vec → Vec) : Prop where
  convex_types : Convex ℝ domain
  dimension : finrank ℝ (vectorSpan ℝ domain) = 2
  simplex : ∀ p, p ∈ domain ↔ IsLottery p
  attained : g '' domain = domain
  distinct : ∀ p ∈ domain, ∀ q ∈ domain, p ≠ q → ∃ t ∈ domain, w t p ≠ w t q
  expectation : ∀ t p, w t p = ∑ i, p i * w t (vertex i)
  splits : Decomposes domain w g ∧ AnyOrder domain w g
  lines : ∀ D ⊆ domain, finrank ℝ (vectorSpan ℝ D) ≤ 1 →
    Exact (restricted D w g) ∧ Implementable (restricted D w g)
  triangle : let a := arc (table w g)
    a (vertex 0) (vertex 2) + a (vertex 2) (vertex 1) + a (vertex 1) (vertex 0) = -3
  impossible : ¬ Implementable (restricted domain w g)

def scale (k : ℝ) (t : Vec) : Vec := fun i => if i = 0 then (1+k) * t i else t i

def mass (k : ℝ) (t : Vec) := 1 + k * t 0

def lottery (k : ℝ) (t : Vec) : Vec := fun i => scale k t i / mass k t

def row (q : Vec) : Vec := ![q 0 + 2 * q 2, 2 * q 0 + q 1, 2 * q 1 + q 2]

/-- A type bonus and a fixed bonus for each outcome leave all cycle sums unchanged. -/
def value (k : ℝ) (f : Vec → ℝ) (b : Vec) (t p : Vec) : ℝ :=
  ∑ i, p i * (row (lottery k t) i + f t + b i)

def skew (s t : Vec) :=
  s 0 * (t 2 - t 1) + s 1 * (t 0 - t 2) + s 2 * (t 1 - t 0)

variable {k : ℝ} {s m t : Vec}

private theorem mass_pos (hk : 0 ≤ k) (ht : t ∈ domain) : 0 < mass k t :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk (ht.1 0))

private theorem feasible (hk : 0 ≤ k) (ht : t ∈ domain) : lottery k t ∈ domain := by
  have h := mass_pos hk ht
  constructor
  · intro i
    apply div_nonneg _ h.le
    unfold scale
    split
    · exact mul_nonneg (add_nonneg zero_le_one hk) (ht.1 i)
    · exact ht.1 i
  · simp only [lottery,← add_div]
    rw [div_eq_iff h.ne']
    norm_num [scale,mass]
    linarith [ht.2]

private theorem image (hk : 0 ≤ k) : lottery k '' domain = domain := by
  apply Subset.antisymm (image_subset_iff.mpr (fun _ => feasible hk))
  intro p hp
  let d := 1 + k * (p 1 + p 2)
  have hd : 0 < d := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hk (add_nonneg (hp.1 1) (hp.1 2)))
  have hk' : 0 < 1 + k := by linarith
  let t : Vec := ![p 0 / d, (1+k)*p 1 / d, (1+k)*p 2 / d]
  have ht : t ∈ domain := by
    constructor
    · intro i
      fin_cases i
      · exact div_nonneg (hp.1 0) hd.le
      · exact div_nonneg (mul_nonneg hk'.le (hp.1 1)) hd.le
      · exact div_nonneg (mul_nonneg hk'.le (hp.1 2)) hd.le
    · change p 0 / d + (1+k)*p 1 / d + (1+k)*p 2 / d = 1
      rw [← add_div,← add_div,div_eq_iff hd.ne']
      unfold d
      linarith [hp.2]
  have hm : mass k t = (1+k) / d := by
    change 1 + k * (p 0 / d) = (1+k) / d
    field_simp
    unfold d
    linear_combination k * hp.2
  refine ⟨t,ht,?_⟩
  funext i
  rw [lottery,hm]
  fin_cases i <;> norm_num [scale,t] <;> field_simp

private theorem fixed (hk : 0 ≤ k) (i : Fin 3) : lottery k (vertex i) = vertex i := by
  have h : 0 < 1 + k := by linarith
  funext j
  fin_cases i <;> fin_cases j <;> norm_num [lottery,scale,mass,vertex,h.ne']

variable (f : Vec → ℝ) (b : Vec)

private theorem expansion (hk : 0 ≤ k) (ht : t ∈ domain) {p : Vec} (hp : p ∈ domain) :
    value k f b t p = 1 + skew p (lottery k t) + f t + ∑ i, p i * b i := by
  have h := (feasible hk ht).2
  norm_num [value,Fin.sum_univ_succ,row,skew]
  linear_combination (p 0 + p 1 + p 2) * h + (1 + f t) * hp.2

private theorem separates (hk : 0 ≤ k) :
    ∀ p ∈ domain, ∀ q ∈ domain, p ≠ q → ∃ t ∈ domain, value k f b t p ≠ value k f b t q := by
  intro p hp q hq hne
  by_contra! h
  have gap (i : Fin 3) := h _ (mem i)
  have a := gap 0
  have c := gap 1
  have e := gap 2
  rw [expansion f b hk (mem _) hp,expansion f b hk (mem _) hq,fixed hk] at a c e
  norm_num [skew,vertex] at a c e
  apply hne
  funext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one,Fin.reduceFinMk] <;>
    linarith only [a,c,e,hp.2,hq.2]

private theorem arc_eq (hk : 0 ≤ k) (hs : s ∈ domain) (ht : t ∈ domain) :
    arc (table (value k f b) (lottery k)) s t =
      (∑ i, lottery k t i * b i) - (∑ i, lottery k s i * b i) -
        skew (lottery k s) (lottery k t) := by
  unfold arc table
  rw [expansion f b hk ht (feasible hk ht),expansion f b hk ht (feasible hk hs)]
  unfold skew
  ring

private theorem along (k : ℝ) (o d : Vec) (u v : ℝ) :
    skew (lottery k (o + u • d)) (lottery k (o + v • d)) =
    (v-u) * skew (scale k o) (scale k d) /
      (mass k (o + u • d) * mass k (o + v • d)) := by
  have factor : ∀ a b, skew (lottery k a) (lottery k b) =
      skew (scale k a) (scale k b) / (mass k a * mass k b) := by
    intro a b
    simp only [skew,lottery,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [factor]
  congr 1
  norm_num [skew,scale]
  ring

private theorem adds (hk : 0 ≤ k) (hs : s ∈ domain) (hm : m ∈ domain) (ht : t ∈ domain)
    (o d : Vec) (u v w : ℝ) (es : s = o + u • d) (em : m = o + v • d) (et : t = o + w • d) :
    let a := arc (table (value k f b) (lottery k))
    a s m + a m t = a s t := by
  dsimp only
  rw [arc_eq f b hk hs hm,arc_eq f b hk hm ht,arc_eq f b hk hs ht]
  suffices skew (lottery k s) (lottery k m) + skew (lottery k m) (lottery k t) =
      skew (lottery k s) (lottery k t) by linarith
  subst s m t
  have h₁ := mass_pos hk hs
  have h₂ := mass_pos hk hm
  have h₃ := mass_pos hk ht
  rw [along,along,along]
  field_simp
  simp only [mass,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem on_lines (hk : 0 ≤ k) (D : Set Vec) (sub : D ⊆ domain)
    (hd : finrank ℝ (vectorSpan ℝ D) ≤ 1) :
    let U := restricted D (value k f b) (lottery k)
    Exact U ∧ Implementable U := by
  obtain ⟨o,d,r,hr⟩ := DomainChecks.Simplex.line_types D hd
  let U := restricted D (value k f b) (lottery k)
  have add (a c e : D) : arc U a c + arc U c e = arc U a e :=
    adds f b hk (sub a.property) (sub c.property) (sub e.property)
      o d (r a) (r c) (r e) (hr a) (hr c) (hr e)
  have ties (a c : D) : arc U a c + arc U c a = 0 := by
    rw [add]
    simp [arc]
  exact ⟨(triangle_test ties).2.mp add,(triangle_test ties).1.mpr add⟩

/-- For a risk-neutral quasilinear agent on the simplex, the modified matrix still gives
each line truthful prices and equal walk costs but a triangle costing −3 when types and
reports both multiply their first weight by 1+k for nonnegative k and renormalize, with
arbitrary bonuses depending separately on type and outcome. -/
theorem reweighted (hk : 0 ≤ k) : Tested (value k f b) (lottery k) := by
  let a := arc (table (value k f b) (lottery k))
  have cycle : a (vertex 0) (vertex 2) + a (vertex 2) (vertex 1) + a (vertex 1) (vertex 0) = -3 := by
    unfold a
    rw [arc_eq f b hk (mem _) (mem _),arc_eq f b hk (mem _) (mem _),arc_eq f b hk (mem _) (mem _)]
    simp only [fixed hk]
    norm_num [skew,vertex,Fin.sum_univ_succ]
    ring
  refine ⟨Examples.Simplex.convex,DomainChecks.Simplex.dimension,DomainChecks.Simplex.lottery_iff,
    image hk,separates f b hk,?_,both_readings (fun D sub hd => (on_lines f b hk D sub hd).1),
    on_lines f b hk,cycle,?_⟩
  · intro t p
    norm_num [value,Fin.sum_univ_succ,vertex]
  · intro h
    obtain ⟨p,hp⟩ := implements_iff.mp h
    have x := hp _ (mem 0) _ (mem 1)
    have y := hp _ (mem 1) _ (mem 2)
    have z := hp _ (mem 2) _ (mem 0)
    unfold a arc table at cycle
    linarith

end
end Vohra.LineReading
