module

public import Vohra.BorderLimit.Sharp

@[expose] public section

/-! When bidders may have different interim schedules, the bound is
exact for every grid. Focus on the bidder with a highest-mass bin and
give no allocation to any other bidder. -/

namespace Vohra.BorderLimit
open MeasureTheory Set
open Vohra.Continuous (Law)
noncomputable section

variable {I : Type} [Fintype I] (F : I → Law 0 1)

/-- For finite independent bidders with arbitrary unit-interval densities, any one bidder can have any nondecreasing probability schedule if no one else ever wins. -/
theorem one_bidder (i : I) {A : ℝ → ℝ} (ha : Shape A) :
    ∃ B ∈ region F, B i = A ∧ ∀ j, j ≠ i → B j = 0 := by
  classical
  let B : I → ℝ → ℝ := fun j => if j = i then A else 0
  have at_i : B i = A := ite_eq_left rfl
  have rest (j : I) (h : j ≠ i) : B j = 0 := ite_eq_right h
  refine ⟨B,⟨?_,?_⟩,at_i,rest⟩
  · intro j
    by_cases h : j = i
    · exact h.symm ▸ (at_i.symm ▸ ha : Shape (B i))
    rw [rest j h]
    exact ⟨fun _ _ _ _ _ => le_rfl,fun _ _ => left_mem_Icc.mpr zero_le_one⟩
  intro S _
  rw [Finset.sum_eq_single i,at_i]
  · have cmp : (∫ t in S i, A t ∂(F i).μ) ≤ ∫ _t in S i, (1 : ℝ) ∂(F i).μ := by
      apply integral_mono_ae (ha.integrable (F i)).integrableOn (integrable_const _)
      exact ae_restrict_of_ae ((F i).ae_mem.mono fun t ht => (ha.bounds t ht).2)
    rw [setIntegral_const,smul_eq_mul,mul_one] at cmp
    have ep := Finset.prod_le_prod_of_subset_of_le_one₀
      (f := fun j => 1 - (F j).μ.real (S j)) (Finset.subset_univ ({i} : Finset I))
      (fun _ _ => sub_nonneg.mpr measureReal_le_one)
      (fun _ _ _ => sub_le_self _ measureReal_nonneg)
    rw [Finset.prod_singleton] at ep
    linarith
  · intro j _ hj
    simp [rest j hj]
  simp

/-- For finite independent bidders with arbitrary unit-interval densities, each single coordinate of the full monotone Border region ranges over the entire set of nondecreasing probability schedules in that bidder's L¹ space. -/
theorem coordinate_image (i : I) :
    (fun x : Space F => x i) '' full F = monotoneSet (F i) := by
  ext x
  constructor
  · rintro ⟨_,⟨B,hB,rfl⟩,rfl⟩
    exact ⟨_,hB.1 i,rfl⟩
  rintro ⟨A,hA,rfl⟩
  obtain ⟨B,hB,e,_⟩ := one_bidder F i hA
  exact ⟨_,⟨B,hB,rfl⟩,congrArg (rep (F i)) e⟩

variable (hf : ∀ i, (F i).Positive) (n : ℕ)

/-- For finite independent bidders with unit-interval densities positive almost everywhere, half each bidder's largest bin mass bounds the product L¹ Hausdorff distance from below. -/
theorem full_hausdorff_lower (i : I) :
    largest (F i) n / 2 ≤ Metric.hausdorffDist (full F) (fullGrid F hf n) := by
  obtain ⟨k,e⟩ := largest_attained (F i) n
  obtain ⟨z,hz⟩ := bisect (F i) k
  have hd : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hx : rep (F i) (jump 1 z) ∈ monotoneSet (F i) := ⟨_,jump_shape hd z,rfl⟩
  rw [← coordinate_image F i] at hx
  obtain ⟨x,hx,he⟩ := hx
  obtain ⟨y,hy,_⟩ := full_approx F hf n x hx
  refine lower_of_point (full_compact F) ⟨y,hy⟩ (fullGrid_subset F hf n) hx ?_
  rintro _ ⟨a,_,rfl⟩
  refine le_trans ?_ (dist_le_pi_dist x (represent F (embedAll a)) i)
  change x i = _ at he
  rw [he,← e]
  have bound := hz.dist_le (F i) hd (a i)
  rw [mul_one] at bound
  exact bound

variable [Nonempty I]

def largestAll (n : ℕ) := Finset.univ.sup' Finset.univ_nonempty (fun i => largest (F i) n)

/-- For a nonempty finite family of independent unit-interval bidders with densities positive almost everywhere and bidder-specific monotone schedules, the exact Hausdorff distance in the maximum L¹ metric is half the largest bin mass across all bidders. -/
theorem full_hausdorff_exact :
    Metric.hausdorffDist (full F) (fullGrid F hf n) = largestAll F n / 2 := by
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => largest (F j) n)
  change largestAll F n = _ at e
  apply le_antisymm
  · exact full_hausdorff_le F hf n ((largest_nonneg (F i) n).trans_eq e.symm)
      (fun j => Finset.le_sup' (fun k => largest (F k) n) (Finset.mem_univ j))
  rw [e]
  exact full_hausdorff_lower F hf n i

/-- For a nonempty finite family of independent unit-interval bidders with densities positive almost everywhere, the embedded monotone grid region is a proper subset of the full continuous L¹ region. -/
theorem fullGrid_strict : fullGrid F hf n ⊂ full F := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ssubset_iff_subset_ne.mpr ⟨fullGrid_subset F hf n,fun e => ?_⟩
  have h := full_hausdorff_lower F hf n i
  rw [e,Metric.hausdorffDist_self_zero] at h
  exact (half_pos (largest_pos (F i) (hf i) n)).not_ge h

end
end Vohra.BorderLimit
