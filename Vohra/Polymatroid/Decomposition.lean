module

public import Vohra.Polymatroid.Vertices

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border Optimal
noncomputable section

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]

/-- On finite bidder and type sets, real-valued score tables give only finitely many distinct
equal-tie allocation rules. -/
theorem finite_awards (I T : Type) [Fintype I] [DecidableEq I] [Fintype T] :
    (Set.range (award (I := I) (T := T))).Finite := by
  classical
  let build (win : (I → T) → Finset I) : Rule I T :=
    fun r i => if i ∈ win r then 1 / (win r).card else 0
  apply (Set.finite_range build).subset
  rintro _ ⟨w, rfl⟩
  exact ⟨fun r => winners fun i => w i (r i), rfl⟩

variable [LinearOrder T] {F : Prior I T} {f a : T → ℝ}

theorem finite_quasi (law : Common F f) (i : I) :
    {x | Quasi (Fintype.card I) f x}.Finite := by
  apply ((finite_awards I T).image (fun x => F.interim x i)).subset
  intro x hx
  exact ⟨sale I (priority x), ⟨fun _ => priority x, rfl⟩, Quasi.realize law hx i⟩

/-- For nonempty finite i.i.d. full-support bidders, (6.11) is exactly the convex hull of its
quasiefficient allocations. -/
theorem region_hull (law : Common F f) (i : I) :
    region (Fintype.card I) f = convexHull ℝ {x | Quasi (Fintype.card I) f x} := by
  let : Nonempty I := ⟨i⟩
  refine Set.Subset.antisymm ?_ (convexHull_min (fun _ hx => hx.1) (convex_region _ _))
  intro x hx
  apply mem_hull_of_domination (finite_quasi law i)
  intro c
  let v t := c t / f t
  obtain ⟨w, hw, _, _, cert⟩ := ironing_dual law i v
  refine ⟨chances F w i, quasi_chances law i hw.mono, ?_⟩
  have eq (z : T → ℝ) : payoff f v z = ∑ t, c t * z t := by
    exact sum_congr rfl fun t _ => by rw [show v t = c t / f t from rfl, mul_div_cancel₀ _ (law.positive t).ne']
  simpa only [eq] using cert.optimal hx.1 hx.2

/-- With a nonempty finite population and identical independent positive type masses, the extreme
points of (6.11) are exactly the quasiefficient allocations. -/
theorem extreme_iff (law : Common F f) (i : I) :
    a ∈ (region (Fintype.card I) f).extremePoints ℝ ↔ Quasi (Fintype.card I) f a := by
  let : Nonempty I := ⟨i⟩
  refine ⟨fun h => ?_, fun h => h.extreme law.positive Fintype.card_pos⟩
  rw [region_hull law i] at h
  exact extremePoints_convexHull_subset h

/-- With finite i.i.d. full-support bidders the extreme interim vectors are exactly those generated
by some nondecreasing score with equal shares at the highest nonnegative score. -/
theorem extreme_iff_sale (law : Common F f) (i : I) :
    a ∈ (region (Fintype.card I) f).extremePoints ℝ ↔
      ∃ w : T → ℝ, Monotone w ∧ chances F w i = a := by
  rw [extreme_iff law i]
  exact ⟨fun h => ⟨priority a, priority_mono h.1.2, h.realize law i⟩,
    by rintro ⟨w, hw, rfl⟩; exact quasi_chances law i hw⟩

/-- For finite i.i.d. full-support bidders a nonnegative monotone vector is extreme exactly when
each positive plateau has the printed probability-of-winning formula, with singleton plateaus
allowed. -/
theorem extreme_iff_blocks (law : Common F f) (i : I) :
    a ∈ (region (Fintype.card I) f).extremePoints ℝ ↔
      (∀ t, 0 ≤ a t) ∧ Monotone a ∧
      ∀ t, 0 < a t →
        a t = (outside f (above a (a t)) ^ Fintype.card I -
          outside f (atLeast a (a t)) ^ Fintype.card I) /
          ((Fintype.card I : ℝ) * ∑ u ∈ block a t, f u) := by
  have value (t : T) (pos : 0 < a t) :
      chances F (priority a) i t =
        (outside f (above a (a t)) ^ Fintype.card I -
          outside f (atLeast a (a t)) ^ Fintype.card I) /
          ((Fintype.card I : ℝ) * ∑ u ∈ block a t, f u) := by
    have pt : priority a t = a t := ite_eq_left pos
    have hi : above (priority a) (a t) = above a (a t) := by
      ext z
      simp only [above, mem_filter, mem_univ, true_and]
      unfold priority
      split <;> constructor <;> intro <;> linarith
    have lo : atLeast (priority a) (a t) = atLeast a (a t) := by
      ext z
      simp only [atLeast, mem_filter, mem_univ, true_and]
      unfold priority
      split <;> constructor <;> intro <;> linarith
    have tied : block (priority a) t = block a t := by
      ext z
      simp only [block, mem_filter, mem_univ, true_and, pt]
      unfold priority
      split <;> constructor <;> intro <;> linarith
    rw [block_chance law i t (pos.le.trans_eq pt.symm), pt, hi, lo, tied]
  rw [extreme_iff law i]
  constructor
  · intro h
    refine ⟨h.1.1.1, h.1.2, fun t pos => ?_⟩
    exact (congrFun (h.realize law i) t).symm.trans (value t pos)
  · rintro ⟨nn, mono, formula⟩
    have eq : chances F (priority a) i = a := by
      funext t
      rcases (nn t).eq_or_lt with e | pos
      · exact (none_below F i (by simp [priority, ← e])).trans e
      · exact (value t pos).trans (formula t pos).symm
    exact eq ▸ quasi_chances law i (priority_mono mono)

/-- Each feasible nondecreasing interim vector for finite i.i.d. full-support bidders is a finite
lottery over the extreme vectors of (6.11). -/
theorem decompose (law : Common F f) (i : I) (h : a ∈ region (Fintype.card I) f) :
    ∃ (J : Type) (_ : Fintype J) (p : J → ℝ) (x : J → T → ℝ),
      (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
      (∀ j, x j ∈ (region (Fintype.card I) f).extremePoints ℝ) ∧
      ∑ j, p j • x j = a := by
  rw [region_hull law i] at h
  obtain ⟨J, inst, p, x, nn, one, hx, eq⟩ := mem_convexHull_iff_exists_fintype.mp h
  exact ⟨J, inst, p, x, nn, one, fun j => (extreme_iff law i).mpr (hx j), eq⟩

end
end Vohra.Polymatroid
