module

public import Vohra.Polymatroid.Sale
public import Vohra.Polymatroid.Assignment

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border Optimal
noncomputable section

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    {F : Prior I T} {f : T → ℝ}

section
variable [LinearOrder T]

private theorem ordered_assignment (law : Common F f) (i : I) (d : Finset T) (up : Upper d) :
    ∃ w : T → ℝ, Function.Injective w ∧ scaled f (chances F w i) =
      select (rank (Fintype.card I) f) d := by
  let c (t : T) : ℝ := if t ∈ d then 1 else -1
  have mc : Monotone c := by
    intro s t st
    by_cases h : s ∈ d
    · simp [c, h, up s h t st]
    · unfold c
      rw [ite_eq_right h]
      split <;> norm_num
  have eq : univ.filter (fun t => 0 ≤ reserveScore c t) = d := by
    ext t
    rw [mem_filter, and_iff_right (mem_univ _), reserve_sign]
    unfold c
    split <;> simp_all
  exact ⟨_, (reserve_sorted mc).injective, (sale_gains law i (reserve_sorted mc)).trans (by rw [eq])⟩

private theorem ordered_extreme (law : Common F f) (i : I) {w : T → ℝ} (hw : StrictMono w) :
    scaled f (chances F w i) ∈ (poly (rank (Fintype.card I) f)).extremePoints ℝ := by
  let : Nonempty I := ⟨i⟩
  rw [sale_gains law i hw]
  apply select_extreme (border_rank (fun t => (law.positive t).le) law.normalized _)
  exact fun _ ht _ tu => mem_filter.mpr
    ⟨mem_univ _, le_trans (mem_filter.mp ht).2 (hw.monotone tu)⟩

end

variable [dec : DecidableEq T]

/-- For n ≥ 1 bidders drawing independently from one finite type distribution with positive
probabilities, the extreme feasible common interim chances weighted by type probabilities are
exactly those obtained by ranking types strictly, sharing one object equally among bidders of the
highest eligible type and withholding if no type meets the cutoff. -/
theorem full_extreme_iff (law : Common F f) (i : I) {x : T → ℝ} :
    x ∈ (poly (rank (Fintype.card I) f)).extremePoints ℝ ↔
      ∃ w : T → ℝ, Function.Injective w ∧ scaled f (chances F w i) = x := by
  let : Nonempty I := ⟨i⟩
  constructor
  · intro hx
    rw [poly_extreme (border_rank (fun t => (law.positive t).le) law.normalized _)] at hx
    obtain ⟨l, d, up, rfl⟩ := hx
    have e : dec = l.toDecidableEq := Subsingleton.elim _ _
    rw [e]
    exact @ordered_assignment I T _ _ _ F f l law i d up
  · rintro ⟨w, hw, rfl⟩
    let l := LinearOrder.lift' w hw
    have m : @StrictMono T ℝ l.toPreorder _ w := fun _ _ h => h
    rw [Subsingleton.elim dec l.toDecidableEq]
    exact @ordered_extreme I T _ _ _ F f l law i w m

/-- For n ≥ 1 bidders drawing independently from one finite type distribution with positive
probabilities, every feasible common interim vector for one object, even without monotonicity, comes
from a finite anonymous lottery over strict type rankings with cutoffs, equal shares among bidders
of the winning type and withholding if none qualify. -/
theorem full_lottery (law : Common F f) (i : I) {a : T → ℝ}
    (h : Reduced F (fun _ => a)) :
    ∃ (J : Type) (_ : Fintype J) (p : J → ℝ) (w : J → T → ℝ),
      (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ (∀ j, Function.Injective (w j)) ∧
      let x := mix p (fun j => sale I (w j))
      Feasible x ∧ Anonymous x ∧ F.interim x = fun _ => a := by
  let : Nonempty I := ⟨i⟩
  have hr := border_rank (fun t => (law.positive t).le) law.normalized (Fintype.card I)
  have mem := (reduced_iff_poly law a).mp h
  rw [poly_hull hr] at mem
  obtain ⟨J, inst, p, y, nn, one, hy, eq⟩ := mem_convexHull_iff_exists_fintype.mp mem
  choose w inj win using fun j => (full_extreme_iff law i).mp (corners_extreme hr (hy j))
  refine ⟨J, inst, p, w, nn, one, inj, mix_feasible nn one (fun _ => award_feasible _),
    mix_anonymous _ (fun _ => anonymous_sale _), ?_⟩
  funext k t
  rw [mix_interim]
  apply mul_left_cancel₀ (law.positive t).ne'
  have e := congrFun eq t
  simp [← win, scaled] at e
  simp [identical_chances law _ i, mul_sum, mul_left_comm (f t)]
  exact e

end
end Vohra.Polymatroid
