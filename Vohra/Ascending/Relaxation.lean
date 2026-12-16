module

public import Vohra.Ascending.Bundle
public import Vohra.Ascending.Lagrange

@[expose] public section

/-! Pages 100–102. Relax the CAP3 linking constraints, retaining the
seller's and buyers' separate unit bounds. The subgradient is the vector
of supplied quantities minus demanded quantities. -/

namespace Vohra.Ascending.Relaxation
open Finset Efficiency.Packages
noncomputable section

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [DecidableEq B]
  {m : A → I → B} {e : B} {v p q y : I → B → ℝ} {w : A → ℝ} {a : A} {b : I → B}

structure Feasible (y : I → B → ℝ) (w : A → ℝ) : Prop where
  qty : ∀ i x, 0 ≤ y i x
  unit : ∀ i, ∑ x, y i x ≤ 1
  mass : ∀ t, 0 ≤ w t
  total : ∑ t, w t ≤ 1

def lagrangian (m : A → I → B) (v p y : I → B → ℝ) (w : A → ℝ) :=
  objective v y + ∑ i, ∑ x, p i x * ((∑ t, if m t i = x then w t else 0) - y i x)

/-- For arbitrary real prices the relaxation separates into one
net-surplus objective per buyer and the seller's expected revenue. -/
theorem separates (m : A → I → B) (v p y : I → B → ℝ) (w : A → ℝ) :
    lagrangian m v p y w = (∑ i, ∑ x, (v i x - p i x) * y i x) + ∑ t, sales m p t * w t := by
  have eq : ∑ i, ∑ x, p i x * (∑ t, if m t i = x then w t else 0) =
      ∑ t, sales m p t * w t := by
    simp only [sales, sum_mul, mul_sum]
    rw [sum_comm (f := fun t i => p i (m t i) * w t)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp [mul_ite]
  simp only [lagrangian, objective, mul_sub, sub_mul, sum_sub_distrib, eq]
  ring

variable [Nonempty B] [Nonempty A]

omit [DecidableEq B] in
private theorem average {T : Type} [Fintype T] {f α : T → ℝ} {r : ℝ} (pos : 0 ≤ r)
    (cap : ∀ t, f t ≤ r) (nn : ∀ t, 0 ≤ α t) (unit : ∑ t, α t ≤ 1) :
    ∑ t, f t * α t ≤ r := by
  calc
    _ ≤ ∑ t, r * α t := sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (cap t) (nn t)
    _ ≤ r := by rw [← mul_sum]; exact mul_le_of_le_one_right pos unit

theorem upper (m : A → I → B) (hv : Normal e v) (hp : Normal e p) (h : Feasible y w) :
    lagrangian m v p y w ≤ bound m v p := by
  rw [separates, bound, add_comm]
  exact add_le_add (average (dual m hv hp).seller (sales_le _ _) h.mass h.total)
    (sum_le_sum (fun i _ => average (surplus_nonneg hv hp i) (net_le v p i) (h.qty i) (h.unit i)))

/-- For finitely many buyers and bundles, a finite nonempty set of assignments and nonnegative
real values with nothing worth zero, at nonnegative personalized prices with the empty bundle
free, any best bundle by value minus price for each buyer and any assignment maximizing receipts
solve relaxed CAP3 when nonnegative weights total at most one separately for each buyer and the
seller and prices replace constraints linking purchases to supply. -/
theorem solution [DecidableEq A] (hv : Normal e v) (hp : Normal e p)
    (round : Bundle.Round m v p a b) :
    let y := fun i x => if b i = x then (1:ℝ) else 0
    let w := fun t => if a = t then (1:ℝ) else 0
    Feasible y w ∧ lagrangian m v p y w = bound m v p ∧
      ∀ y' w', Feasible y' w' → lagrangian m v p y' w' ≤ lagrangian m v p y w := by
  intro y w
  have feasible : Feasible y w := by
    refine ⟨?_, by simp [y], ?_, by simp [w]⟩
    · intro i x
      unfold y
      split <;> simp
    · intro t
      unfold w
      split <;> simp
  have eq : lagrangian m v p y w = bound m v p := by
    rw [separates]
    have sold : sales m p a = revenue m p := round.seller
    have d (i : I) : v i (b i) - p i (b i) = surplus v p i := round.buyers i
    simp [y, w, mul_ite, d, sold, bound, add_comm]
  exact ⟨feasible, eq, fun _ _ h => (upper m hv hp h).trans_eq eq.symm⟩

omit [DecidableEq B] in
/-- For finitely many buyers and bundles, a finite nonempty set of assignments and nonnegative
real values with nothing worth zero, the least sum of maximum receipts and buyers’ best values
minus prices over nonnegative personalized prices with the empty bundle free equals maximum
total value. -/
theorem minimum (m : A → I → B) (hv : Normal e v) :
    IsLeast {r | ∃ p, Normal e p ∧ r = bound m v p} (value m v univ) := by
  have zero (i : I) : surplus v v i = 0 := by
    obtain ⟨x, d⟩ := demand_exists v v i
    exact (Eq.symm d).trans (sub_self _)
  refine ⟨⟨v, hv, by simp [bound, revenue, zero]⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact weak m hv hp

def imbalance (m : A → I → B) (a : A) (b : I → B) (ix : I × B) : ℝ :=
  (if m a ix.1 = ix.2 then 1 else 0) - (if b ix.1 = ix.2 then 1 else 0)

def flat (p : I → B → ℝ) (ix : I × B) := p ix.1 ix.2

/-- For finitely many buyers and bundles, a finite nonempty set of assignments and real values
and personalized prices, any assignment maximizing receipts and any choice of one best bundle by
value minus price per buyer give a subgradient of maximum receipts plus buyers’ best net payoffs
by subtracting each buyer’s demand from their supply for each bundle. -/
theorem subgradient (round : Bundle.Round m v p a b) (q : I → B → ℝ) :
    bound m v p + LP.dot (flat q - flat p) (imbalance m a b) ≤ bound m v q := by
  have eq : LP.dot (flat q - flat p) (imbalance m a b) =
      (sales m q a - sales m p a) - ∑ i, (q i (b i) - p i (b i)) := by
    rw [LP.dot, Fintype.sum_prod_type]
    simp [flat, imbalance, mul_sub, mul_ite, sum_sub_distrib, sales]
  have lt := sum_le_sum (s := univ) (fun i _ => net_le v q i (b i))
  have d := sum_congr (s₁ := univ) rfl (fun i _ =>
    show v i (b i) - p i (b i) = surplus v p i from round.buyers i)
  rw [eq, show sales m p a = _ from round.seller]
  simp only [sum_sub_distrib, bound] at lt d ⊢
  linarith [sales_le m q a]

omit [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
/-- Before projection an unmet bid rises by the step, a supplied but
unrequested bundle falls by the step, and every other price is unchanged. -/
theorem changes (m : A → I → B) (p : I → B → ℝ) (a : A) (b : I → B)
    (δ : ℝ) (i : I) (x : B) :
    Lagrange.shift (flat p) (imbalance m a b) δ (i,x) =
      if b i = x ∧ m a i ≠ x then p i x + δ
      else if b i ≠ x ∧ m a i = x then p i x - δ else p i x := by
  by_cases asked : b i = x <;> by_cases sold : m a i = x <;>
    simp [Lagrange.shift, flat, imbalance, asked, sold]

end
end Vohra.Ascending.Relaxation
