module

public import Vohra.Polymatroid.Sale
public import Vohra.Polymatroid.Assignment

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border Optimal
noncomputable section

/-- For one object and two bidders of one certain type, giving each a 1/2 chance is feasible and
meets the per-bidder rank bound, but multiplying each probability-weighted chance by two violates
that bound. -/
theorem printed_scale_fails :
    let F : Prior Bool Unit := ⟨fun _ _ => 1, fun _ _ => by norm_num, fun _ => by simp⟩
    let f : Unit → ℝ := fun _ => 1
    let a : Unit → ℝ := fun _ => 1/2
    Reduced F (fun _ => a) ∧ scaled f a ∈ poly (rank 2 f) ∧
      (fun t => 2 * f t * a t) ∉ poly (rank 2 f) := by
  intro F f a
  have law : Common F f := fun _ => rfl
  have feasible : Reduced F (fun _ => a) := by
    refine ⟨fun _ _ => 1/2, ⟨fun _ _ => by norm_num, fun _ => by norm_num⟩, ?_⟩
    funext i t
    simp only [Prior.interim, offers, ← sum_mul, F.prob_sum, one_mul, a]
  refine ⟨feasible, by simpa using (reduced_iff_poly law a).mp feasible, ?_⟩
  intro h
  have bound := h.2 univ
  rw [rank, outside, compl_univ] at bound
  norm_num [f, a] at bound

/-- With one object and one bidder of a single certain type, excluding zero priorities realizes the
extreme winning chance of zero but awarding at zero priority gives the bidder probability one. -/
theorem zero_priority_fails :
    let F : Prior Unit (Fin 1) := ⟨fun _ _ => 1, fun _ _ => by norm_num, fun _ => by simp⟩
    let f : Fin 1 → ℝ := fun _ => 1
    let a : Fin 1 → ℝ := fun _ => 0
    a ∈ (region 1 f).extremePoints ℝ ∧ chances F a () 0 = 1 ∧
      chances F (priority a) () 0 = 0 := by
  intro F f a
  have law : Common F f := fun _ => rfl
  have no : chances F (priority a) () = a :=
    funext fun _ => none_below F () (by norm_num [priority, a])
  have ex := (extreme_iff_sale law () (a := a)).mpr
    ⟨priority a, priority_mono monotone_const, no⟩
  refine ⟨by simpa using ex, ?_, congrFun no _⟩
  have win : ∀ r : Unit → Fin 1, sale Unit a r () = 1 := by
    intro r
    simp [sale, award, share, winners, a]
  simp only [chances, Prior.interim, offers, win, mul_one, F.prob_sum]

/-- When two bidders independently value one object at 1 or 2 with probability 1/10 of 2 and highest
reports win with equal tie chances, virtual values are positive and increasing and winning chances
rise from 9/20 to 19/20, yet the corresponding probability-weighted rank gains fall from 81/200 to
19/200. -/
theorem gains_can_decrease :
    let f : Fin 2 → ℝ := fun t => if t = 0 then 9/10 else 1/10
    let v : Fin 2 → ℝ := fun t => if t = 0 then 1 else 2
    let F : Prior Bool (Fin 2) := ⟨fun _ => f, fun _ t => by unfold f; split <;> norm_num,
      fun _ => by norm_num [f, Fin.sum_univ_two]⟩
    let a := chances F typeScore false
    let g := rank 2 f
    IsRank g ∧ 0 < virtual f v 0 ∧ virtual f v 0 < virtual f v 1 ∧
      a 0 = 9/20 ∧ a 1 = 19/20 ∧ marginal g 0 = 81/200 ∧ marginal g 1 = 19/200 ∧
      marginal g 1 < marginal g 0 := by
  intro f v F a g
  have law : Common F f := fun _ => rfl
  have first : nextType (0 : Fin 2) = 1 := by
    have := lt_next (show (0 : Fin 2) < 1 by decide)
    omega
  have last : nextType (1 : Fin 2) = 1 := by
    have := le_next (1 : Fin 2)
    omega
  refine ⟨border_rank (fun t => (law.positive t).le) law.normalized _, ?_⟩
  unfold a g
  rw [(example14 law false).2.2.2 0, (example14 law false).2.2.2 1,
    marginal_cdf, marginal_cdf]
  norm_num [virtual, first, last, f, v, tailMass, cdf, before, sum_filter, Fin.sum_univ_two]

end
end Vohra.Polymatroid
