module

public import Vohra.LP.Cuts

@[expose] public section

/-! A fractional form of Hall's criterion, with arbitrary nonnegative
real supplies and demands. Repeated recipients and empty markets are allowed. -/

namespace Vohra.LP.Transport
open Finset
noncomputable section

variable {W I K : Type} [Fintype W] [Fintype I] [Fintype K] [DecidableEq K]

def delivered (key : W → I → K) (z : W × I → ℝ) (k : K) :=
  ∑ w, ∑ i, if k = key w i then z (w, i) else 0

def Within (c : W → ℝ) (z : W × I → ℝ) :=
  0 ≤ z ∧ ∀ w, ∑ i, z (w, i) ≤ c w

def Feasible (key : W → I → K) (c : W → ℝ) (d : K → ℝ) :=
  ∃ z, Within c z ∧ delivered key z = d

variable {key : W → I → K} {c : W → ℝ} {d : K → ℝ} {z : W × I → ℝ}

section
variable [DecidableEq W]

private def routing (key : W → I → K) : W ⊕ K → W × I → ℝ
  | .inl w, (w', _) => if w = w' then 1 else 0
  | .inr k, (w, i) => if k = key w i then -1 else 0

private def limit (c : W → ℝ) (d : K → ℝ) : W ⊕ K → ℝ := Sum.elim c (-d)

omit [Fintype K] in
private theorem primal_iff :
    Primal (routing key) (limit c d) z ↔ Within c z ∧ d ≤ delivered key z := by
  have supply (w : W) :
      ∑ b, routing key (.inl w) b * z b = ∑ i, z (w, i) := by
    simp [Fintype.sum_prod_type, routing, ite_mul]
    rw [sum_comm]
    simp
  have target (k : K) :
      ∑ b, routing key (.inr k) b * z b = -delivered key z k := by
    simp [Fintype.sum_prod_type, routing, ite_mul, delivered, ← sum_neg_distrib, neg_ite]
  constructor
  · rintro ⟨nz, h⟩
    refine ⟨⟨nz, fun w => (supply w).symm.trans_le (h _)⟩, fun k => ?_⟩
    exact neg_le_neg_iff.mp ((target k).symm.trans_le (h _))
  · rintro ⟨⟨nz, h⟩, e⟩
    refine ⟨nz, ?_⟩
    rintro (w | k)
    · exact (supply w).trans_le (h w)
    · exact (target k).trans_le (neg_le_neg (e k))

omit [Fintype I] in
private theorem dual_iff (y : W ⊕ K → ℝ) :
    Dual (routing key) 0 y ↔ Covers key (fun k => y (.inr k)) (fun w => y (.inl w)) := by
  have edge (w : W) (i : I) :
      ∑ b, y b * routing key b (w, i) = y (.inl w) - y (.inr (key w i)) := by
    simp [Fintype.sum_sum_type, routing, mul_ite, sub_eq_add_neg]
  constructor
  · rintro ⟨n, e⟩
    exact ⟨fun _ => n _, fun _ => n _, fun w i => sub_nonneg.mp ((e _).trans_eq (edge w i))⟩
  · rintro ⟨n, m, e⟩
    refine ⟨?_, ?_⟩
    · rintro (w|k)
      · exact m w
      · exact n k
    · rintro ⟨w, i⟩
      exact (sub_nonneg.mpr (e w i)).trans_eq (edge w i).symm

omit [DecidableEq K] [DecidableEq W] in
private theorem cost_iff (y : W ⊕ K → ℝ) :
    0 ≤ dot (limit c d) y ↔ dot d (fun k => y (.inr k)) ≤ dot c (fun w => y (.inl w)) := by
  simp [limit, dot, Fintype.sum_sum_type, sum_neg_distrib]

end

/-- With finitely many sources, routes and recipients and nonnegative capacities, nonnegative
shipments can meet or exceed given real targets exactly when each group’s total target is at
most the combined capacity of sources reaching that group. -/
theorem at_least (cap : 0 ≤ c) :
    (∃ z, Within c z ∧ d ≤ delivered key z) ↔ Cuts key c d := by
  classical
  simp_rw [← primal_iff]
  rw [farkas, cuts_iff cap]
  constructor
  · intro h u p cov
    exact (cost_iff (Sum.elim p u)).mp (h _ ((dual_iff _).mpr cov))
  · intro h y hy
    exact (cost_iff _).mpr (h _ _ ((dual_iff _).mp hy))

omit [Fintype K] in
private theorem trim (cap : Within c z) (nn : 0 ≤ d) (target : d ≤ delivered key z) :
    Feasible key c d := by
  let scale (k : K) := d k / delivered key z k
  have nz (k : K) := (nn k).trans (target k)
  have low (k : K) : 0 ≤ scale k := div_nonneg (nn k) (nz k)
  have high (k : K) : scale k ≤ 1 := by
    rcases (show 0 ≤ delivered key z k from nz k).eq_or_lt with e|e
    · simp [scale, ← e]
    exact (div_le_one e).mpr (target k)
  let x (b : W × I) := scale (key b.1 b.2) * z b
  refine ⟨x, ⟨fun b => mul_nonneg (low _) (cap.1 b), fun w => ?_⟩, ?_⟩
  · exact (sum_le_sum (fun i _ =>
      mul_le_of_le_one_left (show 0 ≤ z (w, i) from cap.1 _) (high (key w i)))).trans (cap.2 w)
  · funext k
    have e : delivered key x k = scale k * delivered key z k := by
      simp only [delivered, mul_sum]
      apply sum_congr rfl
      intro w _
      apply sum_congr rfl
      intro i _
      by_cases v : k = key w i <;> simp [x, v]
    rw [e]
    rcases (show 0 ≤ delivered key z k from nz k).eq_or_lt with a | a
    · have h : d k = 0 := le_antisymm ((target k).trans_eq a.symm) (nn k)
      rw [← a, mul_zero, h]
    · exact div_mul_cancel₀ _ a.ne'

/-- With finitely many sources, routes and recipients and nonnegative capacities and demands,
splitting supply among eligible recipients can meet every demand exactly if and only if each
group’s demand fits within the combined capacity of sources reaching it. -/
theorem feasible_iff (cap : 0 ≤ c) (nn : 0 ≤ d) :
    Feasible key c d ↔ Cuts key c d := by
  rw [← at_least cap]
  exact ⟨fun ⟨z, h, e⟩ => ⟨z, h, e.ge⟩, fun ⟨_, h, k⟩ => trim h nn k⟩

end
end Vohra.LP.Transport
