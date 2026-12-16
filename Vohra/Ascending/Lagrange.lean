module

public import Vohra.LP.Duality

@[expose] public section

/-! Pages 99–100. Partial relaxation of a finite maximization LP.
The slack b − Ax is a subgradient of the minimized upper bound. -/

namespace Vohra.Ascending.Lagrange
open Finset LP
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {A : I → J → ℝ} {B : K → J → ℝ} {b : I → ℝ} {d : K → ℝ} {c x : J → ℝ}
  {p q : I → ℝ}

def slack (A : I → J → ℝ) (b : I → ℝ) (x : J → ℝ) (i : I) := b i - dot (A i) x

def objective (A : I → J → ℝ) (b : I → ℝ) (c : J → ℝ) (p : I → ℝ) (x : J → ℝ) :=
  dot c x + dot p (slack A b x)

def Maximum (A : I → J → ℝ) (b : I → ℝ) (B : K → J → ℝ) (d : K → ℝ)
    (c : J → ℝ) (p : I → ℝ) (r : ℝ) :=
  IsGreatest {z | ∃ x, Primal B d x ∧ z = objective A b c p x} r

omit [Fintype K] in
theorem penalty_nonneg (hx : Primal A b x) (hp : 0 ≤ p) :
    dot c x ≤ objective A b c p x :=
  le_add_of_nonneg_right (sum_nonneg (fun i _ =>
    mul_nonneg (hp i) (sub_nonneg.mpr (hx.2 i))))

private theorem upper {y : (I ⊕ K) → ℝ} (dual : Dual (Sum.elim A B) c y)
    (hx : Primal B d x) :
    objective A b c (fun i => y (.inl i)) x ≤ dot (Sum.elim b d) y := by
  have cmp (j : J) (_ : j ∈ univ) := mul_le_mul_of_nonneg_right (dual.2 j) (hx.1 j)
  have le := sum_le_sum cmp
  rw [← regroup, Fintype.sum_sum_type] at le
  simp only [Sum.elim_inl, Sum.elim_inr] at le
  have tail := sum_le_sum (s := univ) (fun k _ =>
    mul_le_mul_of_nonneg_left (hx.2 k) (dual.1 (.inr k)))
  rw [dot_comm (Sum.elim b d)]
  unfold objective slack dot
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_sub, sum_sub_distrib]
  linarith

/-- For a finite real linear program maximizing with upper bounds and nonnegative variables, if
the program and its dual are both feasible, relaxing any group of constraints and adding their
slacks weighted by nonnegative multipliers gives an upper bound whose minimum is attained and
equals the original maximum. -/
theorem partial_duality
    (hp : ∃ x, Primal (Sum.elim A B) (Sum.elim b d) x)
    (hd : ∃ y, Dual (Sum.elim A B) c y) :
    ∃ x p, Primal A b x ∧ Primal B d x ∧ 0 ≤ p ∧
      (∀ z, Primal A b z → Primal B d z → dot c z ≤ dot c x) ∧
      Maximum A b B d c p (dot c x) ∧
      ∀ q, 0 ≤ q → ∃ z, Primal B d z ∧ dot c x ≤ objective A b c q z := by
  obtain ⟨x, y, hx, hy, tight⟩ := strong hp hd
  let p := fun i => y (.inl i)
  have a : Primal A b x := ⟨hx.1, fun i => hx.2 (.inl i)⟩
  have k : Primal B d x := ⟨hx.1, fun j => hx.2 (.inr j)⟩
  have pos : 0 ≤ p := fun i => hy.1 (.inl i)
  have max (z : J → ℝ) (h : Primal B d z) : objective A b c p z ≤ dot c x :=
    (upper (b := b) hy h).trans_eq tight.symm
  refine ⟨x, p, a, k, pos, ?_, ⟨⟨x, k, le_antisymm (penalty_nonneg a pos) (max x k)⟩, ?_⟩,
    fun q hq => ⟨x, k, penalty_nonneg a hq⟩⟩
  · exact fun z az bz => (penalty_nonneg az pos).trans (max z bz)
  · rintro _ ⟨z, hz, rfl⟩
    exact max z hz

omit [Fintype K] in
/-- For a finite real linear program with nonnegative variables and upper bounds, a choice
satisfying the retained constraints gives a lower bound on the attained relaxed maximum at any
new multipliers by adding each multiplier change times its slack to the old relaxed payoff, so
an optimizer’s slacks form a subgradient. -/
theorem subgradient {r s : ℝ} (hx : Primal B d x) (hr : objective A b c p x = r)
    (hs : Maximum A b B d c q s) :
    r + dot (q - p) (slack A b x) ≤ s := by
  have le := hs.2 ⟨x, hx, rfl⟩
  rw [← hr]
  simp only [objective, dot, Pi.sub_apply, sub_mul, sum_sub_distrib] at le ⊢
  linarith

def shift (p g : I → ℝ) (δ : ℝ) (i : I) := p i - δ * g i
def projected (p g : I → ℝ) (δ : ℝ) (i : I) := max (shift p g δ i) 0

omit [Fintype I] in
theorem shift_eq (A : I → J → ℝ) (b : I → ℝ) (x : J → ℝ) (p : I → ℝ) (δ : ℝ) (i : I) :
    shift p (slack A b x) δ i = p i + δ * (dot (A i) x - b i) := by
  unfold shift slack
  ring

omit [Fintype I] in
/-- In a projected descent step a violated constraint gets a strictly
larger multiplier, and a slack constraint's multiplier can only fall. -/
theorem change (A : I → J → ℝ) (b : I → ℝ) (x : J → ℝ) (hp : 0 ≤ p)
    {δ : ℝ} (pos : 0 < δ) (i : I) :
    (b i < dot (A i) x → p i < projected p (slack A b x) δ i) ∧
    (dot (A i) x ≤ b i → projected p (slack A b x) δ i ≤ p i) := by
  rw [projected, shift_eq]
  exact ⟨fun h => lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos pos (sub_pos.mpr h)))
    (le_max_left _ _), fun h => max_le
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr h))) (hp i)⟩

/-- For one variable between zero and one with zero objective, relaxing the inequality 0 ≤ 1 and
starting its multiplier at zero makes the first unprojected update negative at every positive
step size while projection keeps it at zero. -/
theorem projection_needed (δ : ℝ) (pos : 0 < δ) :
    let A : Unit → Unit → ℝ := 0
    let B : Unit → Unit → ℝ := fun _ _ => 1
    let b : Unit → ℝ := fun _ => 1
    Primal A b 0 ∧ Primal B b 0 ∧ Maximum A b B b 0 0 0 ∧
      shift 0 (slack A b 0) δ () < 0 ∧ projected 0 (slack A b 0) δ () = 0 := by
  intro A B b
  have a : Primal A b 0 := ⟨le_rfl, by simp [b]⟩
  have k : Primal B b 0 := ⟨le_rfl, by simp [b]⟩
  refine ⟨a, k, ⟨⟨0, k, by simp [objective, dot]⟩, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    simp [objective, dot]
  · simp [shift, slack, dot, b, pos]
  · simp [projected, shift, slack, dot, b, max_eq_right (neg_nonpos.mpr pos.le)]

end
end Vohra.Ascending.Lagrange
