module

public import Vohra.BorderLimit.Compact

@[expose] public section

/-! Taking bin averages and embedding finite schedules are continuous
linear maps. Their composite fixes every embedded schedule, so it
projects the continuous Border region onto the embedded polytope. -/

namespace Vohra.BorderLimit
open MeasureTheory Set
open Vohra.Continuous (Law)
noncomputable section

variable (F : Law 0 1) (n : ℕ)

def compress : Point F →L[ℝ] (Bin n → ℝ) where
  toFun x k := promise F (cell k) x / mass F n k
  map_add' x y := by ext k; simp only [map_add,add_div,Pi.add_apply]
  map_smul' c x := by
    ext k
    simp only [map_smul,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_div_assoc]
  cont := continuous_pi fun k => (promise F (cell k)).continuous.div_const _

def step : (Bin n → ℝ) →L[ℝ] Point F where
  toFun a := rep F (embed a)
  map_add' a b := by
    have e := rep_combo F (integrable_embed F a) (integrable_embed F b) 1 1
    rw [one_smul,one_smul,one_smul,one_smul] at e
    exact e
  map_smul' c a := by
    have e := rep_combo F (integrable_embed F a) (integrable_embed F a) c 0
    rw [zero_smul,zero_smul,add_zero,add_zero] at e
    exact e
  cont := embed_continuous F n

def project : Point F →L[ℝ] Point F := (step F n).comp (compress F n)

theorem compress_rep {A : ℝ → ℝ} (hi : Integrable A F.μ) :
    compress F n (rep F A) = average F n A := by
  funext k
  exact congrArg (· / mass F n k) (promise_rep F hi _)

theorem project_rep {A : ℝ → ℝ} (hi : Integrable A F.μ) :
    project F n (rep F A) = rep F (embed (average F n A)) := by
  rw [project,ContinuousLinearMap.comp_apply,compress_rep F n hi]
  rfl

/-- Under a unit-interval density positive almost everywhere, averaging a step function in L¹ recovers every original finite coordinate exactly. -/
theorem compress_step (hf : F.Positive) (a : Bin n → ℝ) :
    compress F n (step F n a) = a :=
  (compress_rep F n (integrable_embed F a)).trans (average_embed F hf a)

/-- Under a unit-interval density positive almost everywhere, projecting an L¹ function onto its bin averages twice equals projecting once. -/
theorem project_idem (hf : F.Positive) (x : Point F) :
    project F n (project F n x) = project F n x := by
  simp only [project,ContinuousLinearMap.comp_apply,compress_step F n hf]

theorem rep_self (x : Point F) : rep F x = x :=
  Lp.ext (rep_ae F (L1.integrable_coeFn x))

/-- For every unit-interval density positive almost everywhere, the linear projection onto equal bins has Lipschitz constant at most one in L¹. -/
theorem project_dist (hf : F.Positive) (x y : Point F) :
    dist (project F n x) (project F n y) ≤ dist x y := by
  have hx := L1.integrable_coeFn x
  have hy := L1.integrable_coeFn y
  have e := averaging_contraction F hf hx hy n
  rwa [← project_rep F n hx,← project_rep F n hy,rep_self,rep_self] at e

variable (m : ℕ) [NeZero m] (hf : F.Positive)
include hf

/-- With at least one bidder and a common density positive almost everywhere on the unit interval, the finite Border polytope is the continuous linear image of the monotone L¹ region by bin averages. -/
theorem compress_Q : compress F n '' Q F m = commonGrid F m n := by
  rw [Q,image_image,← commonGrid_image F m hf n]
  exact image_congr fun _ h => compress_rep F n (h.1.integrable F)

/-- With at least one bidder and a common density positive almost everywhere on the unit interval, the projection maps the continuous monotone Border region onto the embedded finite polytope. -/
theorem project_Q : project F n '' Q F m = Qgrid F m n := by
  change _ = step F n '' commonGrid F m n
  rw [← compress_Q F n m hf,image_image]
  rfl

/-- For at least one bidder with a common density positive almost everywhere on the unit interval, the monotone finite Border polytope is compact and convex both in coordinates and in L¹. -/
theorem commonGrid_compact_convex :
    IsCompact (commonGrid F m n) ∧ Convex ℝ (commonGrid F m n) ∧
    IsCompact (Qgrid F m n) ∧ Convex ℝ (Qgrid F m n) := by
  rw [← compress_Q F n m hf,← project_Q F n m hf]
  exact ⟨(Q_compact F m).image (compress F n).continuous,
    (Q_convex F m).linear_image (compress F n).toLinearMap,
    (Q_compact F m).image (project F n).continuous,
    (Q_convex F m).linear_image (project F n).toLinearMap⟩

end
end Vohra.BorderLimit
