module

public import Vohra.Ascending.Projected
public import Vohra.Ascending.Faces

@[expose] public section

/-! The finite CAP3 relaxation needs no square-summability condition for
its price limit. Its tight constraints record the maximizing buyer and
seller choices and the active zero-price bounds. -/

namespace Vohra.Ascending.Projected
open Finset Filter Topology Lagrange Relaxation Efficiency.Packages
open scoped Classical
noncomputable section

variable {I A B : Type} [Fintype I] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
  [DecidableEq B] {m : A → I → B} {e : B} {v : I → B → ℝ} {a : ℕ → A}
  {p : ℕ → Vector I B} {b : ℕ → I → B} {δ : ℕ → ℝ} {q y z : Vector I B}

private abbrev Row (I A B : Type) := (A × (I → B)) ⊕ (I × B)

private def equal (m : A → I → B) (v : I → B → ℝ) (q : Vector I B) : Row I A B → Prop
  | .inl (a, b) => cost m v q = (∑ i, v i (b i)) + LP.dot q (imbalance m a b)
  | .inr ix => q ix = 0

private def tight (m : A → I → B) (v : I → B → ℝ) (q : Vector I B) :=
  univ.filter (equal m v q)

private theorem active_row {j : Row I A B} : j ∈ tight m v q ↔ equal m v q j := by
  simp [tight]

private theorem closed (m : A → I → B) (v : I → B → ℝ) (j : Row I A B) :
    IsClosed {q | j ∈ tight m v q} := by
  simp only [active_row]
  rcases j with ⟨a,b⟩ | ix
  · exact isClosed_eq (continuous_cost m v) (continuous_const.add
      (continuous_finsetSum _ (fun _ _ => (continuous_apply _).mul continuous_const)))
  · exact isClosed_eq (continuous_apply ix) continuous_const

private theorem current (h : Process m e v δ p a b) (n : ℕ) :
    Sum.inl (a n, b n) ∈ tight m v (p n) := by
  rw [active_row, equal]
  have seller : ∑ i, p n (i, m (a n) i) = revenue m (table (p n)) := (h.response n).seller
  have buyer (i : I) : surplus v (table (p n)) i = v i (b n i) - p n (i,b n i) :=
    Eq.symm ((h.response n).buyers i)
  rw [LP.dot, Fintype.sum_prod_type, cost, bound]
  simp [buyer, imbalance, mul_sub, mul_ite, sum_sub_distrib, seller]
  ring

private theorem perpendicular (hv : Normal e v) (steps : Steps δ) (h : Process m e v δ p a b)
    (hy : Accumulates p y) (hz : Accumulates p z) (same : tight m v z = tight m v y)
    (n : ℕ) (atN : tight m v (p n) ⊆ tight m v y)
    (atNext : tight m v (p (n+1)) ⊆ tight m v y) :
    LP.dot (p n) (z - y) = LP.dot (p (n+1)) (z - y) := by
  let g := imbalance m (a n) (b n)
  have both : cost m v z = cost m v y :=
    (hz.value (continuous_cost m v) (values hv steps h)).trans
      (hy.value (continuous_cost m v) (values hv steps h)).symm
  have atY := atN (current h n)
  have atZ := same.symm ▸ atY
  rw [active_row, equal] at atY atZ
  have zero : LP.dot (z - y) g = 0 := by
    have eq : LP.dot (z - y) g = LP.dot z g - LP.dot y g := by
      simp [LP.dot, sub_mul, sum_sub_distrib]
    rw [eq]
    unfold g
    linarith
  have agree : LP.dot (p (n+1)) (z - y) = LP.dot (shift (p n) g (δ n)) (z - y) := by
    apply sum_congr rfl
    intro ix _
    by_cases zeroed : p (n+1) ix = 0
    · have yrow := atNext ((active_row (j := .inr ix)).mpr zeroed)
      have zrow := same.symm ▸ yrow
      rw [active_row, equal] at yrow zrow
      simp [yrow, zrow]
    · have val : p (n+1) ix = shift (p n) g (δ n) ix := by
        rw [h.next, update] at zeroed ⊢
        split
        · rename_i eq
          exact (zeroed (ite_eq_left eq)).elim
        · rename_i ne
          rw [ite_eq_right ne] at zeroed
          exact max_eq_left (le_of_not_gt fun lt => zeroed (max_eq_right lt.le))
      rw [val]
  rw [agree]
  have eq : LP.dot (shift (p n) g (δ n)) (z-y) =
      LP.dot (p n) (z-y) - δ n * LP.dot (z-y) g := by
    rw [LP.dot_comm (z-y)]
    simp [LP.dot, shift, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
  rw [eq, zero, mul_zero, sub_zero]

/-- In a finite bundle market with at least one assignment and nonnegative real values (zero for
nothing), personalized prices converge to an optimal price list if they start at zero, keep the
empty bundle free and otherwise add the step times excess demand with a zero floor, using any
best bundles by value minus price, any revenue maximizer and positive steps tending to zero with
infinite sum. -/
theorem limit (hv : Normal e v) (steps : Steps δ) (h : Process m e v δ p a b) :
    ∃ q, Normal e (table q) ∧ Tendsto p atTop (𝓝 q) ∧
      Optimal m v (surplus v (table q)) (revenue m (table q)) (table q) := by
  obtain ⟨K, compact, sub, inside⟩ := h.box hv steps
  have move : ∀ ε > 0, ∀ᶠ n in atTop, distSq (p (n+1)) (p n) < ε := by
    intro ε pos
    have small : Tendsto (fun n => (δ n)^2 * (Fintype.card (I × B) : ℝ)) atTop (𝓝 0) := by
      simpa using (steps.vanishes.pow 2).mul_const (Fintype.card (I × B) : ℝ)
    filter_upwards [small.eventually_lt_const pos] with n near
    have le := (h.descent steps).step (h.valid n) n
    rw [sub_self, mul_zero, add_zero, show distSq (p n) (p n) = 0 by simp [distSq], zero_add] at le
    exact le.trans_lt near
  obtain ⟨q, hq, lim⟩ := finite_faces compact inside move (closed m v)
    (fun _ _ => perpendicular hv steps h)
  have norm : Normal e (table q) :=
    sub (compact.isClosed.mem_of_tendsto lim (Eventually.of_forall inside))
  have eq := hq.value (continuous_cost m v) (values hv steps h)
  exact ⟨q, norm, lim, (optimal_iff hv.nonneg).mpr ⟨dual m hv norm, eq⟩⟩

end
end Vohra.Ascending.Projected
