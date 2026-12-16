module

public import Vohra.Contour.Formula

@[expose] public section

namespace Vohra.Contour
open IC IC.Geometry Set MeasureTheory
open scoped NNReal
noncomputable section

section Pieces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ → E} {a b c : ℝ}

/-- A finite subdivision into closed C¹ pieces of the same path.
Adjacent pieces include their common endpoint, so they cannot jump there. -/
inductive PiecewiseC1 (x : ℝ → E) : ℝ → ℝ → Prop where
  | smooth {a b : ℝ} (hab : a ≤ b) (h : ContDiffOn ℝ 1 x (Icc a b)) : PiecewiseC1 x a b
  | join {a b c : ℝ} (left : PiecewiseC1 x a b) (right : PiecewiseC1 x b c) : PiecewiseC1 x a c

/-- If a path in a real normed space is formed by joining finitely many continuously
differentiable pieces on successive closed intervals, the starting time is at most the ending
time. -/
theorem PiecewiseC1.le (h : PiecewiseC1 x a b) : a ≤ b := by
  induction h with
  | smooth hab _ => exact hab
  | join _ _ l r => exact l.trans r

omit [NormedSpace ℝ E] in
private theorem join_lipschitz {L R : ℝ≥0}
    (l : LipschitzOnWith L x (Icc a b)) (r : LipschitzOnWith R x (Icc b c)) :
    LipschitzOnWith (max L R) x (Icc a c) := by
  have hl := l.weaken (le_max_left L R)
  have hr := r.weaken (le_max_right L R)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]
    exact this t ht s hs (le_of_not_ge hst)
  rcases le_total b s with hbs | hsb
  · exact hr.dist_le_mul s ⟨hbs, hs.2⟩ t ⟨hbs.trans hst, ht.2⟩
  rcases le_total t b with htb | hbt
  · exact hl.dist_le_mul s ⟨hs.1, hst.trans htb⟩ t ⟨ht.1, htb⟩
  have d : dist s b + dist b t = dist s t := by
    rw [dist_comm s b, dist_comm b t, dist_comm s t, Real.dist_eq, Real.dist_eq,
      Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsb), abs_of_nonneg (sub_nonneg.mpr hbt),
      abs_of_nonneg (sub_nonneg.mpr hst)]
    ring
  refine (dist_triangle _ (x b) _).trans ?_
  rw [← d, mul_add]
  exact add_le_add (hl.dist_le_mul s ⟨hs.1, hsb⟩ b ⟨hs.1.trans hsb, le_rfl⟩)
    (hr.dist_le_mul b ⟨le_rfl, hbt.trans ht.2⟩ t ⟨hbt, ht.2⟩)

/-- A path in a real normed space that is continuously differentiable on each of finitely
many adjoining closed intervals has a single Lipschitz bound on their union. -/
theorem PiecewiseC1.lipschitz (h : PiecewiseC1 x a b) :
    ∃ L, LipschitzOnWith L x (Icc a b) := by
  induction h with
  | smooth _ hc => exact hc.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  | join _ _ l r =>
    obtain ⟨_, hl⟩ := l
    obtain ⟨_, hr⟩ := r
    exact ⟨_, join_lipschitz hl hr⟩

/-- A path in a real normed space that is continuously differentiable on each of finitely
many adjoining closed intervals is absolutely continuous on their union. -/
theorem PiecewiseC1.ac (h : PiecewiseC1 x a b) : AbsolutelyContinuousOnInterval x a b := by
  obtain ⟨L, hl⟩ := h.lipschitz
  rw [← uIcc_of_le h.le] at hl
  exact hl.absolutelyContinuousOnInterval

/-- A path in a real normed space that is continuously differentiable on each of finitely
many adjoining closed intervals is continuous throughout their union, including at the joins. -/
theorem PiecewiseC1.continuousOn (h : PiecewiseC1 x a b) : ContinuousOn x (Icc a b) := by
  obtain ⟨L, hl⟩ := h.lipschitz
  exact hl.continuousOn

end Pieces

variable {K : Type} [Fintype K] {S : Set (K → ℝ)}
    {g : (K → ℝ) → K → ℝ} {p : (K → ℝ) → ℝ} {P Q : (ℝ → K → ℝ) → Prop}

/-- Path independence includes existence of every integral as well as equality
for any two admitted paths in the domain with the same ordered endpoints. -/
def Independent (S : Set (K → ℝ)) (g : (K → ℝ) → K → ℝ) (P : (ℝ → K → ℝ) → Prop) : Prop :=
  (∀ x, P x → MapsTo x (Icc (0 : ℝ) 1) S → IntervalIntegrable (density g x) volume 0 1) ∧
  ∀ x y, P x → P y → MapsTo x (Icc (0 : ℝ) 1) S → MapsTo y (Icc (0 : ℝ) 1) S →
    x 0 = y 0 → x 1 = y 1 → lineIntegral g x = lineIntegral g y

/-- If a finite-dimensional allocation’s line integrals exist and depend only on the
endpoints for a class of paths in a type set over [0,1], the same holds for any subclass. -/
theorem Independent.mono (h : Independent S g P) (sub : ∀ x, Q x → P x) : Independent S g Q :=
  ⟨fun x hx => h.1 x (sub x hx), fun x y hx hy => h.2 x y (sub x hx) (sub y hy)⟩

/-- On any type set, truthful dot-product prices and allocations bounded on
compact subsets give path independence for every absolutely continuous path. -/
theorem independent_ac (hp : Obeys S dot g p) (hb : BoundedOnCompacts S g) :
    Independent S g (fun x => AbsolutelyContinuousOnInterval x 0 1) := by
  have e (x : ℝ → K → ℝ) (hx : AbsolutelyContinuousOnInterval x 0 1)
      (hs : MapsTo x (Icc (0 : ℝ) 1) S) :
      IntervalIntegrable (density g x) volume 0 1 ∧
      lineIntegral g x = rent dot g p (x 1) - rent dot g p (x 0) := by
    rw [← uIcc_of_le zero_le_one] at hs
    obtain ⟨M, hM⟩ := hb _ hs.image_subset (isCompact_uIcc.image_of_continuousOn hx.continuousOn)
    exact envelope hp hs hx (M := M) fun r hr => hM _ ⟨r, hr, rfl⟩
  refine ⟨fun x hx hs => (e x hx hs).1, ?_⟩
  intro x y hx hy hxs hys h0 h1
  rw [(e x hx hxs).2, (e y hy hys).2, h0, h1]

end
end Vohra.Contour
