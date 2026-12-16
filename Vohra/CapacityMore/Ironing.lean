module

public import Vohra.CapacityMore.Program
public import Vohra.CapacityMore.Average

@[expose] public section

/-! Page 158. Ironing for the monotone program with arbitrary positive
joint masses. Only interim quantities have to agree on pairs with
positive multipliers. Profile choices at tied scores need to be made
jointly to respect those equalities. -/

namespace Vohra.Capacity.Ironing
open Finset Border
open Optimal (Prior Rule)
noncomputable section

variable {I : Type} {r k : ℕ} [Fintype I] [DecidableEq I]
  {F : Prior I (Bid r k)} {f v : Menu r k} {Q : ℝ} {x : Rule I (Bid r k)}
  {m : Pair r k → ℝ}

def BestAtEachProfile (v : Menu r k) (Q : ℝ) (x : Rule I (Bid r k)) :=
  ∀ (b : I → Bid r k) (y : I → ℝ), (∀ i, 0 ≤ y i ∧ y i ≤ level (b i).2) →
    ∑ i, y i ≤ Q → ∑ i, v (b i) * y i ≤ ∑ i, v (b i) * x b i

/-- With finite independent full-support draws, a feasible rule maximizes expected score exactly when it maximizes score in every profile. -/
theorem profile_iff (hq : 0 ≤ Q) (hx : Feasible Q x) :
    (∀ y, Feasible Q y → objective F v y ≤ objective F v x) ↔ BestAtEachProfile v Q x := by
  constructor
  · intro best
    let a := allocate Q (I := I) (fun _ => v)
    have le (b : I → Bid r k) (_ : b ∈ univ) :
        F.prob b * (∑ i, v (b i) * x b i) ≤ F.prob b * (∑ i, v (b i) * a b i) :=
      mul_le_mul_of_nonneg_left (profile_optimal hq (fun _ => v) b _ (hx b).1 (hx b).2)
        (F.prob_pos b).le
    have eq := (sum_eq_sum_iff_of_le le).mp
      (le_antisymm (sum_le_sum le) (best a (feasible hq _)))
    intro b y hy hs
    exact (profile_optimal hq (fun _ => v) b y hy hs).trans_eq
      (mul_left_cancel₀ (F.prob_pos b).ne' (eq b (mem_univ _))).symm
  intro best y hy
  exact sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (best b _ (hy b).1 (hy b).2) (F.prob_pos b).le

structure Certificate (F : Prior I (Bid r k)) (f v : Menu r k) (Q : ℝ)
    (m : Pair r k → ℝ) (x : Rule I (Bid r k)) : Prop where
  nonnegative : 0 ≤ m
  feasible : Feasible Q x
  anonymous : Anonymous x
  monotone : ∀ i, Monotone (F.interim x i)
  pooled : ∀ i, pools m (F.interim x i)
  best : BestAtEachProfile (adjusted f v m) Q x

variable [Nonempty I]

/-- For any common positive joint law and nonnegative divisible supply, there are transfers to higher types and an anonymous rule that maximizes adjusted surplus separately at every profile, has monotone interim quantities and pools each pair with positive transfer. -/
theorem ironing_exists (law : Common F f) (hq : 0 ≤ Q) (v : Menu r k) :
    ∃ m x, Certificate F f v Q m x := by
  obtain ⟨m,y,hn,hy,hm,hp,hb⟩ := transfers law hq v
  have ha := average_anonymous y
  have hf := mean_feasible hy
  rw [← total_average law y] at hm hp
  refine ⟨m,average y,hn,hf,ha,individual_order law ha hm,individual_pool law ha hp,?_⟩
  apply (profile_iff (F := F) hq hf).mp
  intro z hz
  rw [objective_average law]
  exact hb z hz

/-- Under a common full-support law, the pooled allocation of a certified solution earns exactly the same score before and after the adjustment. -/
theorem Certificate.exact (law : Common F f) (h : Certificate F f v Q m x) :
    objective F (adjusted f v m) x = objective F v x := by
  apply (objective_bound law h.nonnegative v (total_monotone h.monotone)).2.mpr
  intro e he
  exact sum_congr rfl fun i _ => h.pooled i e he

/-- Under i.i.d. full-support type draws, every feasible rule satisfying the transfer, pooling, order and profile conditions maximizes the original objective among feasible rules with monotone interim quantities. -/
theorem Certificate.optimal (law : Common F f) (hq : 0 ≤ Q) (h : Certificate F f v Q m x)
    {y : Rule I (Bid r k)} (hy : Feasible Q y) (hm : ∀ i, Monotone (F.interim y i)) :
    objective F v y ≤ objective F v x := by
  have hb := (profile_iff (F := F) hq h.feasible).mpr h.best y hy
  exact ((objective_bound law h.nonnegative v (total_monotone hm)).1.trans hb).trans_eq (h.exact law)

end
end Vohra.Capacity.Ironing
