module

public import Vohra.Border.Multipliers

@[expose] public section

namespace Vohra.Border
open Finset Optimal
noncomputable section

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [LinearOrder T]
  {F : Prior I T} {f v : T → ℝ}

/-- In a finite i.i.d. single-object sale with strictly increasing
private values, the same ironed scores solve the interim program,
its partial Lagrange dual and the actual truthful revenue problem.
The seller's expected revenue is bidder count times the interim optimum. -/
theorem opt6_myerson (law : Common F f) (i : I) (hv : StrictMono v) :
    ∃ w, let raw := virtual f v
         let x := sale I w
         let p := charges (fun _ => v) x
         Ironed f raw w ∧
         Saddle (Fintype.card I) f raw (penalty f raw w) (chances F w i) ∧
         OptimalAuction F (fun _ => v) x p ∧
         F.expected p = Fintype.card I * payoff f raw (chances F w i) := by
  obtain ⟨w, h, _, _, k⟩ := ironing_dual law i (virtual f v)
  have same := show ∀ j, F.mass j = f from law
  have eq (j : I) : scores F (fun _ => v) j = virtual f v := by rw [scores, same]
  have ok (j : I) : Ironed (F.mass j) (scores F (fun _ => v) j) w := by
    rwa [same, eq]
  refine ⟨w, h, k, ironed_optimal (w := fun _ => w) (fun _ => hv) ok, ?_⟩
  rw [revenue_identity, Prior.weighted_eq, identical_chances law w i]
  simp [eq, same, payoff]

/-- For a finite ordered type space with positive mass on its greatest type, ironing
virtual values cannot lower the top type's score below its value. -/
theorem top_score {m : T} (greatest : ∀ t, t ≤ m) (pos : 0 < f m)
    {w : T → ℝ} (iron : Ironed f (virtual f v) w) : v m ≤ w m := by
  let x (t : T) : ℝ := if t = m then 1 else 0
  have mono : Monotone x := by
    intro s t st
    by_cases sm : s = m
    · have tm : t = m := le_antisymm (greatest t) (sm ▸ st)
      simp [sm, tm]
    simp [x, sm]
    split <;> simp
  have h := iron.bound x mono
  have last : nextType m = m := le_antisymm (greatest _) (le_next m)
  simp [x, mul_ite, virtual, last] at h
  exact le_of_mul_le_mul_left h pos

/-- Theorem 6.2.8 with a strictly positive top value. The optimal
multipliers for a finite i.i.d. full-support auction have a first
strictly positive ironed score and no decrease above it. -/
theorem positive_dual (law : Common F f) (i : I) {m : T}
    (greatest : ∀ t, t ≤ m) (pos : 0 < v m) :
    ∃ w k, Ironed f (virtual f v) w ∧
      (∀ t, k ≤ t → 0 < w t) ∧ (∀ t, t < k → w t ≤ 0) ∧
      Saddle (Fintype.card I) f (virtual f v) (penalty f (virtual f v) w) (chances F w i) := by
  let : Nonempty I := ⟨i⟩
  obtain ⟨w, h, cut, _, best⟩ := ironing_dual law i (virtual f v)
  rcases cut with no | ⟨k, above, below⟩
  · exact (pos.not_ge ((top_score greatest (law.positive m) h).trans (no m))).elim
  exact ⟨w, k, h, above, below, best⟩

/-- Even one nonnegative variable of unit weight cannot meet a negative upper bound. -/
theorem negative_capacity : ¬∃ x : Fin 1 → ℝ, Chain (fun _ => 1) (fun _ => -1) x := by
  rintro ⟨x, n, b⟩
  have e := b 0
  simp [tail] at e
  have h := n 0
  norm_num at *
  linarith

/-- Three equal positive coefficients and equal unit capacities admit
an optimal vector that puts all its mass on the first coordinate.
Moving a unit from the second to the third would make the second negative. -/
theorem move_fails :
    let a : Fin 3 → ℝ := fun _ => 1
    let x : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
    Chain a a x ∧ (∀ y, Chain a a y → ∑ i, a i * y i ≤ ∑ i, a i * x i) ∧
      (∑ i ∈ tail (2 : Fin 3), a i * x i) = 0 ∧ x 1 - 1 < 0 := by
  intro a x
  have full : tail (0 : Fin 3) = univ := by ext i; simp
  have amt : ∑ i, a i * x i = 1 := by simp [a, x]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, by norm_num [x]⟩
  · intro j
    unfold x
    split <;> simp
  · intro r
    simp [a, x]
    split <;> simp
  · intro y h
    simpa only [full, amt] using h.2 0
  · simp [a, x, tail]

end
end Vohra.Border
