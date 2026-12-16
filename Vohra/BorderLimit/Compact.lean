module

public import Vohra.BorderLimit.MonotoneSet

@[expose] public section

/-! The continuous Border tests cut out closed half-spaces in L¹.
Intersecting them with the compact convex set of bounded monotone
schedules proves the topological assertion on page 134. -/

namespace Vohra.BorderLimit
open MeasureTheory Set Filter
open Vohra.Continuous (Law)
noncomputable section

section Tests

variable {X J : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (L : J → X →L[ℝ] ℝ) (r : J → ℝ) (P : J → Prop)

private def tests : Set X := {x | ∀ j, P j → L j x ≤ r j}

private theorem tests_closed : IsClosed (tests L r P) := by
  simp_rw [tests,ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (L j).continuous continuous_const

private theorem tests_convex : Convex ℝ (tests L r P) := by
  simp_rw [tests,ofPred_forall]
  exact convex_iInter₂ fun j _ => convex_halfSpace_le (L j).toLinearMap.isLinear _

end Tests

section Common

variable (F : Law 0 1) (m : ℕ)

def promise (S : Set ℝ) : Point F →L[ℝ] ℝ where
  toFun x := ∫ t in S, x t ∂F.μ
  map_add' x y := by
    rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add x y))]
    exact integral_add (L1.integrable_coeFn x).integrableOn (L1.integrable_coeFn y).integrableOn
  map_smul' c x := by
    rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c x))]
    exact integral_smul c (x : ℝ → ℝ)
  cont := continuous_setIntegral S

theorem promise_rep {A : ℝ → ℝ} (hi : Integrable A F.μ) (S : Set ℝ) :
    promise F S (rep F A) = ∫ t in S, A t ∂F.μ :=
  integral_congr_ae (ae_restrict_of_ae (rep_ae F hi))

private theorem Q_eq :
    Q F m = monotoneSet F ∩ tests (fun S => (m : ℝ) • promise F S)
      (fun S => 1 - (1 - F.μ.real S) ^ m) MeasurableSet := by
  ext x
  constructor
  · rintro ⟨A,hA,rfl⟩
    refine ⟨⟨A,hA.1,rfl⟩,fun S hS => ?_⟩
    change (m : ℝ) * promise F S (rep F A) ≤ _
    rw [promise_rep F (hA.1.integrable F)]
    exact (Continuous.Cuts.measure_iff F m A).mp hA.2 S hS
  rintro ⟨⟨A,hA,rfl⟩,hc⟩
  change Shape A at hA
  refine ⟨A,⟨hA,(Continuous.Cuts.measure_iff F m A).mpr ?_⟩,rfl⟩
  intro S hS
  rw [← promise_rep F (hA.integrable F)]
  exact hc S hS

/-- For independent bids with any common unit-interval density, the monotone continuous Border region is compact in L¹. -/
theorem Q_compact : IsCompact (Q F m) := by
  rw [Q_eq]
  exact (monotoneSet_compact F).inter_right (tests_closed _ _ _)

/-- For independent bids with any common unit-interval density, the monotone continuous Border region is convex in L¹. -/
theorem Q_convex : Convex ℝ (Q F m) := by
  rw [Q_eq]
  exact (monotoneSet_convex F).inter (tests_convex _ _ _)

end Common

section Different

variable {I : Type} [Fintype I] (F : I → Law 0 1)

def jointPromise (S : I → Set ℝ) : Space F →L[ℝ] ℝ where
  toFun x := ∑ i, promise (F i) (S i) (x i)
  map_add' x y := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]
  cont := continuous_finsetSum _ fun i _ =>
    (promise (F i) (S i)).continuous.comp (continuous_apply i)

theorem jointPromise_rep {A : I → ℝ → ℝ} (h : ∀ i, Shape (A i)) (S : I → Set ℝ) :
    jointPromise F S (represent F A) = ∑ i, ∫ t in S i, A i t ∂(F i).μ :=
  Finset.sum_congr rfl fun i _ => promise_rep (F i) ((h i).integrable (F i)) (S i)

private theorem full_eq :
    full F = (univ.pi fun i => monotoneSet (F i)) ∩
      tests (jointPromise F) (fun S => 1 - ∏ i, (1 - (F i).μ.real (S i)))
        (fun S => ∀ i, MeasurableSet (S i)) := by
  ext x
  constructor
  · rintro ⟨A,hA,rfl⟩
    exact ⟨mem_univ_pi.mpr fun i => ⟨_,hA.1 i,rfl⟩,
      fun S hS => (jointPromise_rep F hA.1 S).trans_le (hA.2 S hS)⟩
  rintro ⟨h,hc⟩
  have hh : ∀ i, ∃ A, Shape A ∧ rep (F i) A = x i := mem_univ_pi.mp h
  choose A ha e using hh
  have he : represent F A = x := funext e
  refine ⟨A,⟨ha,fun S hS => ?_⟩,he⟩
  rw [← jointPromise_rep F ha,he]
  exact hc S hS

/-- For finite independent bidders with arbitrary unit-interval densities, the monotone continuous Border region is compact in the maximum of the bidders' L¹ metrics. -/
theorem full_compact : IsCompact (full F) := by
  rw [full_eq]
  exact (isCompact_univ_pi fun i => monotoneSet_compact (F i)).inter_right (tests_closed _ _ _)

/-- For finite independent bidders with arbitrary unit-interval densities, the monotone continuous Border region is convex in the product of their L¹ spaces. -/
theorem full_convex : Convex ℝ (full F) := by
  rw [full_eq]
  exact (convex_pi fun i _ => monotoneSet_convex (F i)).inter (tests_convex _ _ _)

end Different
end
end Vohra.BorderLimit
