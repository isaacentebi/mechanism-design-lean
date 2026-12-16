module

public import Vohra.BorderLimit.Feasible
public import Vohra.Border.Tails

@[expose] public section

/-! Page 134 uses one interim schedule and a common distribution.
The scalar regions here use precisely the common-set Border tests.
Both have equivalent upper-tail tests and anonymous implementations. -/

namespace Vohra.BorderLimit
open MeasureTheory Set
open Vohra.Continuous (Law)
noncomputable section

variable (F : Law 0 1)

/-- The common monotone interim probabilities for m independent draws from F. -/
def common (m : ℕ) : Set (ℝ → ℝ) :=
  {A | Shape A ∧ Continuous.Cuts.Inequalities F m A}

/-- The corresponding finite schedules with n+1 equal bins. -/
def commonGrid (m n : ℕ) : Set (Bin n → ℝ) :=
  {a | Monotone a ∧ (∀ k, 0 ≤ a k) ∧ Border.Inequalities m (mass F n) a}

variable {m n : ℕ} {a : Bin n → ℝ} {A : ℝ → ℝ}

/-- Under a common unit-interval density, the continuous Border region of nondecreasing interim probabilities is characterized by the upper-tail inequalities. -/
theorem common_tails :
    A ∈ common F m ↔ Shape A ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (m : ℝ) * (∫ t in s..1, F.pdf t * A t) ≤ 1 - F.cdf s ^ m :=
  and_congr_right fun h => Continuous.Cuts.tails_iff F m h.mono

/-- With common bin masses, a nonnegative monotone finite schedule passes all Border tests exactly when it passes the upper-tail tests. -/
theorem commonGrid_tails :
    a ∈ commonGrid F m n ↔ Monotone a ∧ (∀ k, 0 ≤ a k) ∧
      Border.TailBounds m (mass F n) a :=
  and_congr_right fun h => and_congr_right fun _ =>
    Border.tails_iff (fun _ => measureReal_nonneg) (mass_total F n) h m

variable (m) [NeZero m]

/-- With a positive number of independent draws from a common unit-interval density, one monotone schedule satisfies the common Border tests exactly when it passes the bidder-specific tests as a constant vector. -/
theorem common_iff :
    A ∈ common F m ↔ (fun _ : Fin m => A) ∈ region (fun _ => F) := by
  have he := Continuous.Cuts.common_sets (Fin m) F A
  rw [Fintype.card_fin] at he
  simp only [common,region,mem_ofPred_eq,he,forall_const]

/-- With a positive number of independent draws from a common unit-interval density positive almost everywhere, the common finite tests for a monotone nonnegative schedule are equivalent to the full vector of finite tests. -/
theorem commonGrid_iff (hf : F.Positive) :
    a ∈ commonGrid F m n ↔ (fun _ : Fin m => a) ∈ grid (fun _ => F) (fun _ => hf) n := by
  have law : Border.Common (Continuous.Grid.prior (fun _ : Fin m => F) (fun _ => hf) n)
      (mass F n) := fun _ => rfl
  have he := Border.common_sets (a := a) law
  rw [Fintype.card_fin] at he
  simp only [commonGrid,grid,mem_ofPred_eq,he,forall_const]

/-- With a positive number of independent draws from a common unit-interval density, each schedule in the continuous monotone Border region has an anonymous implementation at every report. -/
theorem common_anonymous (h : A ∈ common F m) :
    ∃ x : Optimal.Rule (Fin m) ℝ, Continuous.Feasible 0 1 x ∧ Border.Anonymous x ∧
      ∀ i, EqOn (Continuous.interim (fun _ => F) x i) A (Icc 0 1) := by
  obtain ⟨_,x,hx,e⟩ := region_iff.mp ((common_iff F m).mp h)
  exact Continuous.Cuts.anonymous F hx e

/-- With a positive number of bidders and a common density positive almost everywhere, every nonnegative finite schedule passing the common Border tests admits an anonymous implementation under the exact bin prior. -/
theorem common_tests_anonymous (hf : F.Positive) (h0 : ∀ k, 0 ≤ a k)
    (hc : Border.Inequalities m (mass F n) a) :
    ∃ x : Optimal.Rule (Fin m) (Bin n), Optimal.Feasible x ∧ Border.Anonymous x ∧
      (Continuous.Grid.prior (fun _ => F) (fun _ => hf) n).interim x = fun _ => a := by
  have law : Border.Common (Continuous.Grid.prior (fun _ : Fin m => F) (fun _ => hf) n)
      (mass F n) := fun _ => rfl
  rw [Border.anonymous_border law,Fintype.card_fin]
  exact ⟨h0,hc⟩

/-- With a positive number of bidders and a common density positive almost everywhere, every monotone schedule in the finite Border polytope admits an anonymous implementation under the exact bin prior. -/
theorem commonGrid_anonymous (hf : F.Positive) (h : a ∈ commonGrid F m n) :
    ∃ x : Optimal.Rule (Fin m) (Bin n), Optimal.Feasible x ∧ Border.Anonymous x ∧
      (Continuous.Grid.prior (fun _ => F) (fun _ => hf) n).interim x = fun _ => a :=
  common_tests_anonymous F m hf h.2.1 h.2.2

theorem commonGrid_bounds (hf : F.Positive) (h : a ∈ commonGrid F m n) (k : Bin n) :
    a k ∈ Icc (0 : ℝ) 1 :=
  grid_bounds ((commonGrid_iff F m hf).mp h) 0 k

/-- For at least one bidder and a common unit-interval density positive almost everywhere, extending a feasible monotone finite schedule by bins satisfies every continuous Border inequality. -/
theorem common_embed (hf : F.Positive) (h : a ∈ commonGrid F m n) :
    embed a ∈ common F m :=
  (common_iff F m).mpr (embed_feasible ((commonGrid_iff F m hf).mp h))

/-- For at least one bidder and a common unit-interval density positive almost everywhere, averaging any feasible monotone schedule on equal bins gives a feasible monotone finite schedule. -/
theorem common_average (hf : F.Positive) (h : A ∈ common F m) (n : ℕ) :
    average F n A ∈ commonGrid F m n :=
  (commonGrid_iff F m hf).mpr (average_feasible (fun _ => hf) ((common_iff F m).mp h) n)

/-- With a positive number of bidders and a common unit-interval density positive almost everywhere, the finite monotone Border polytope is exactly the image of the continuous region under bin averaging. -/
theorem commonGrid_image (hf : F.Positive) (n : ℕ) :
    average F n '' common F m = commonGrid F m n := by
  ext a
  constructor
  · rintro ⟨A,hA,rfl⟩
    exact common_average F m hf hA n
  intro h
  exact ⟨embed a,common_embed F m hf h,average_embed F hf a⟩

end
end Vohra.BorderLimit
