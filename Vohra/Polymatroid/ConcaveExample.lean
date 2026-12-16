module

public import Vohra.Polymatroid.Separable

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border
noncomputable section

/-- For one object and two bidders drawing independently from two equally likely types, the sum of
returns x − x² on the two nonnegative probability-weighted chances, each at most 3/8 and together at
most 1/2, has a unique maximum at (1/4, 1/4) that beats every vertex obtained by filling whole
coordinates in priority order. -/
theorem concave_nonvertex :
    let f : Bool → ℝ := fun _ => 1/2
    let g := rank 2 f
    let u : Bool → ℝ → ℝ := fun _ t => t - t^2
    let x : Bool → ℝ := fun _ => 1/4
    IsRank g ∧ (∀ i, ConcaveOn ℝ Set.univ (u i) ∧ StrictMonoOn (u i) (Set.Icc 0 (1/2))) ∧
      x ∈ poly g ∧ (∀ y ∈ poly g, y ≠ x → totalUtility u y < totalUtility u x) ∧
      ∀ z ∈ corners g, totalUtility u z < totalUtility u x := by
  intro f g u x
  have law : ∑ i, f i = 1 := by norm_num [f, Fintype.sum_bool]
  have ok : IsRank g := border_rank (fun _ => by norm_num [f]) law _
  have full : g univ = 1/2 := by
    unfold g
    rw [rank, outside, compl_univ]
    norm_num
  have single (i : Bool) : g {i} = 3/8 := by
    have e : outside f {i} = 1 - ∑ j ∈ ({i} : Finset Bool), f j :=
      eq_sub_iff_add_eq.mpr ((sum_compl_add_sum _ f).trans law)
    unfold g
    rw [rank, e]
    norm_num [f]
  have feas (y : Bool → ℝ) (nn : ∀ i, 0 ≤ y i) (bound : ∀ i, y i ≤ 3/8)
      (cap : y true + y false = 1/2) : y ∈ poly g := by
    refine ⟨nn, fun s => ?_⟩
    by_cases h : s = univ
    · rw [h, full, Fintype.sum_bool, cap]
    have lt := card_lt_card (ssubset_univ_iff.mpr h)
    rw [card_univ, Fintype.card_bool] at lt
    rcases s.eq_empty_or_nonempty with e | ne
    · simp [e, ok.empty]
    have pos := card_pos.mpr ne
    obtain ⟨i, rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    rw [sum_singleton, single]
    exact bound i
  have mem : x ∈ poly g := feas x (fun _ => by norm_num [x]) (fun _ => by norm_num [x])
    (by norm_num [x])
  have best (y : Bool → ℝ) (hy : y ∈ poly g) (ne : y ≠ x) :
      totalUtility u y < totalUtility u x := by
    have cap := hy.2 univ
    rw [Fintype.sum_bool, full] at cap
    obtain ⟨i, diff⟩ := Function.ne_iff.mp ne
    have strict := sq_pos_of_ne_zero (sub_ne_zero.mpr diff)
    norm_num [totalUtility, Fintype.sum_bool, u, x]
    unfold x at strict
    cases i
    · nlinarith [sq_nonneg (y true - 1/4)]
    · nlinarith [sq_nonneg (y false - 1/4)]
  refine ⟨ok, ?_, mem, best, ?_⟩
  · intro i
    refine ⟨⟨convex_univ, ?_⟩, ?_⟩
    · intro a _ b _ p q hp hq one
      simp only [u, smul_eq_mul]
      have h := mul_nonneg (mul_nonneg hp hq) (sq_nonneg (a - b))
      rw [show q = 1 - p by linarith] at h ⊢
      linarith
    · intro a ha b hb lt
      have pos := mul_pos (sub_pos.mpr lt) (show 0 < 1 - a - b by linarith [hb.2])
      unfold u
      linarith
  · intro z hz
    have vertex := corners_extreme ok hz
    apply best z vertex.1
    rintro rfl
    let a : Bool → ℝ := fun i => if i then 1/8 else 3/8
    let b : Bool → ℝ := fun i => if i then 3/8 else 1/8
    have fa : a ∈ poly g := feas a (by intro i; cases i <;> norm_num [a])
      (by intro i; cases i <;> norm_num [a]) (by norm_num [a])
    have fb : b ∈ poly g := feas b (by intro i; cases i <;> norm_num [b])
      (by intro i; cases i <;> norm_num [b]) (by norm_num [b])
    have eq := vertex.2 fa fb ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by
      funext i; cases i <;> norm_num [a, b, x]⟩
    have := congrFun eq true
    norm_num [a, x] at this

end
end Vohra.Polymatroid
