module

public import Vohra.Ascending.Bundle

@[expose] public section

/-! Termination and efficiency of i-Bundle. The step size matters.
The sum of all quoted prices provides a bound even for a fixed step
that need not divide every valuation. -/

namespace Vohra.Ascending.Bundle
open Finset Efficiency.Packages
noncomputable section

variable {I A B : Type} [Fintype I] [Fintype B] [Nonempty B]
  {m : A → I → B} {e : B} {v p q : I → B → ℝ} {a : A} {b : I → B}
  {K : Finset I} {δ : ℝ} {mode : Mode I} {n : ℕ}

def total (p : I → B → ℝ) := ∑ i, ∑ x, p i x
def fixed (δ : ℝ) : ℝ → Prop := fun r => r = δ

omit [Nonempty B] in
theorem total_mono (pq : p ≤ q) : total p ≤ total q :=
  sum_le_sum (fun i _ => sum_le_sum fun x _ => pq i x)

variable [Fintype A] [Nonempty A]

/-- In a finite market with nonnegative bundle prices no greater than values and a free empty
bundle worth zero, a revenue-maximizing assignment giving each buyer with positive attainable
surplus a demanded bundle gives every buyer a demanded bundle. -/
theorem Halt.clears (h : Halt m v p a) (hv : Normal e v) (hp : Normal e p) (le : p ≤ v) :
    Clears m v p a := by
  obtain ⟨b, round, done⟩ := h
  refine ⟨round.seller, fun i => ?_⟩
  by_cases hi : i ∈ active v p
  · rw [done i hi]
    exact round.buyers i
  have eq := inactive_empty hv hp hi
  unfold Demands at eq ⊢
  rw [hv.empty, hp.empty, sub_self] at eq
  exact le_antisymm (net_le _ _ _ _) (eq.symm.trans_le (sub_nonneg.mpr (le i _)))

variable [DecidableEq B]

theorem Move.positive_net (u : Move m v mode p a b K δ) {i : I} (hi : i ∈ K) :
    p i (b i) < v i (b i) :=
  sub_pos.mp (lt_of_lt_of_eq (mem_active.mp (mem_conflicts.mp (u.chosen hi)).1)
    (Eq.symm (u.buyers i)))

variable [DecidableEq I]

theorem Step.normal (hv : Normal e v) (hp : Normal e p) (h : Step m v mode p q δ) :
    Normal e q := by
  refine ⟨fun i x => (hp.nonneg i x).trans (h.mono i x), ?_⟩
  obtain ⟨a, b, K, u, rfl⟩ := h
  intro i
  have no : ¬(i ∈ K ∧ e = b i) := by
    rintro ⟨hi, eq⟩
    exact active_nonempty hv hp (mem_conflicts.mp (u.chosen hi)).1
      (eq.symm ▸ u.buyers i)
  simp [raise, hp.empty, no]

theorem Trace.normal {allowed : ℝ → Prop} (hv : Normal e v) (hp : Normal e p)
    (h : Trace m v mode allowed p n q) : Normal e q := by
  induction h with
  | refl => exact hp
  | step _ u _ ih => exact u.normal hv ih

theorem Step.total (h : Step m v mode p q δ) :
    Bundle.total p + δ ≤ Bundle.total q := by
  obtain ⟨a, b, K, u, rfl⟩ := h
  have row (i : I) : ∑ x, raise p b K δ i x =
      (∑ x, p i x) + if i ∈ K then δ else 0 := by
    by_cases hi : i ∈ K <;> simp [raise, sum_add_distrib, hi]
  have sum : (∑ i, if i ∈ K then δ else 0) = (K.card : ℝ) * δ := by
    rw [← sum_filter, show univ.filter (fun i => i ∈ K) = K by ext; simp, sum_const,
      nsmul_eq_mul]
  have le : (1 : ℝ) ≤ K.card := by exact_mod_cast card_pos.mpr u.nonempty
  simp only [Bundle.total, row, sum_add_distrib, sum]
  linarith [mul_le_mul_of_nonneg_right le u.positive.le]

theorem Trace.ceiling (hv : Normal e v) (pos : 0 < δ)
    (h : Trace m v mode (fixed δ) 0 n p) : p ≤ fun i x => v i x + δ := by
  induction h with
  | refl => exact fun i x => add_nonneg (hv.nonneg i x) pos.le
  | @step n p q r _ step ok ih =>
    change r = δ at ok
    subst r
    obtain ⟨a, b, K, u, rfl⟩ := step
    intro i x
    unfold raise
    split
    · rename_i h
      rw [h.2]
      exact add_le_add_left (u.positive_net h.1).le _
    · rw [add_zero]
      exact ih i x

theorem Trace.spent (h : Trace m v mode (fixed δ) 0 n p) : (n : ℝ) * δ ≤ total p := by
  induction h with
  | refl => simp [total]
  | @step n p q r _ u ok ih =>
    change r = δ at ok
    subst r
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add_left ih _).trans u.total

/-- In a finite bundle market with at least one assignment and nonnegative real values (zero for
nothing), if the seller maximizes receipts, buyers each bid for one best bundle by value minus
price and each round raises a nonempty subset of unmatched positive-surplus bids by a fixed
amount δ > 0 from prices starting at zero, the number of rounds cannot exceed the sum of (value
+ δ)/δ over all buyer and bundle pairs. -/
theorem Trace.length (hv : Normal e v) (pos : 0 < δ)
    (h : Trace m v mode (fixed δ) 0 n p) :
    n ≤ ⌊total (fun i x => v i x + δ) / δ⌋₊ :=
  Nat.le_floor ((le_div_iff₀ pos).mpr (h.spent.trans (total_mono (h.ceiling hv pos))))

/-- In a finite bundle market with at least one assignment and nonnegative real values (zero for
nothing), any run from zero can reach a stop if the seller maximizes receipts, buyers each bid
for one best bundle by value minus price and the rule always allows a fixed positive raise on
some nonempty subset of unmatched bids with positive surplus while any remain. -/
theorem complete (hv : Normal e v) (sel : Selectable mode) (pos : 0 < δ)
    (prev : Trace m v mode (fixed δ) 0 n p) :
    ∃ t q a, Trace m v mode (fixed δ) p t q ∧ Halt m v q a := by
  let limit := ⌊total (fun i x => v i x + δ) / δ⌋₊
  obtain ⟨fuel, bound⟩ : ∃ fuel, limit < n + fuel := ⟨limit+1, by omega⟩
  induction fuel generalizing p n with
  | zero =>
    have le : n ≤ limit := prev.length hv pos
    omega
  | succ fuel ih =>
    obtain ⟨a, b, round⟩ := round_exists m v p
    rcases round.continue sel pos with done | ⟨K, u⟩
    · exact ⟨0, p, a, .refl, done⟩
    have step : Step m v mode p (raise p b K δ) δ := ⟨a, b, K, u, rfl⟩
    obtain ⟨t, q, z, path, done⟩ := ih (prev.step step rfl) (by omega)
    have first : Trace m v mode (fixed δ) p 1 (raise p b K δ) := Trace.refl.step step rfl
    exact ⟨1+t, q, z, first.trans path, done⟩

/-- With integral values and unit price increments, every price remains
integral and no quoted bid can exceed its bidder's value. -/
theorem Trace.unit (hv : Normal e v) (integer : Integral v)
    (h : Trace m v mode (fixed 1) 0 n p) : Integral p ∧ p ≤ v := by
  induction h with
  | refl => exact ⟨fun _ _ => Whole.zero, hv.nonneg⟩
  | @step n p q r _ step ok ih =>
    change r = 1 at ok
    subst r
    obtain ⟨a, b, K, u, rfl⟩ := step
    constructor
    · intro i x
      apply (ih.1 i x).add
      split
      · exact Whole.one
      · exact Whole.zero
    · intro i x
      unfold raise
      split
      · rename_i h
        rw [h.2]
        exact (ih.1 i _).gap (integer _ _) (u.positive_net h.1)
      · rw [add_zero]
        exact ih.2 i x

/-- (Lemma 5.4.9) In a finite bundle market with at least one assignment and nonnegative integer
values (zero for nothing), if the seller maximizes receipts, each buyer bids for one best bundle
by value minus price and each round raises only a nonempty subset of unmatched bids with
positive surplus by one starting at zero, every stopping assignment maximizes welfare and the
final personalized prices minimize maximum receipts plus buyers’ best net payoffs. -/
theorem efficient (hv : Normal e v) (integer : Integral v)
    (h : Trace m v mode (fixed 1) 0 n p) (done : Halt m v p a) :
    value m v univ = ∑ i, v i (m a i) ∧ Optimal m v (surplus v p) (revenue m p) p := by
  have hp := h.normal hv (normal_zero e)
  exact (done.clears hv hp (h.unit hv integer).2).optimal hv hp

/-- In a finite bundle market with at least one assignment and nonnegative integer values (zero
for nothing), an efficient stop is reachable from zero if the seller maximizes receipts, buyers
each bid for one best bundle by value minus price and the rule always permits raising a nonempty
subset of unmatched bids with positive surplus by one while any remain. -/
theorem termination (m : A → I → B) (hv : Normal e v) (integer : Integral v)
    (sel : Selectable mode) :
    ∃ n p a, Trace m v mode (fixed 1) 0 n p ∧ Halt m v p a ∧
      value m v univ = ∑ i, v i (m a i) := by
  obtain ⟨n, p, a, h, done⟩ := complete hv sel zero_lt_one
    (Trace.refl (m := m) (start := 0))
  exact ⟨n, p, a, h, done, (efficient hv integer h done).1⟩

/-- In a finite bundle market with at least one assignment and nonnegative real values (zero for
nothing), if the seller maximizes receipts, each buyer bids for one best bundle by value minus
price and each round raises only a nonempty subset of unmatched bids with positive surplus by a
fixed positive amount from zero until none remain, final welfare falls short of its maximum by
at most one increase per buyer. -/
theorem approximate (hv : Normal e v) (pos : 0 < δ)
    (h : Trace m v mode (fixed δ) 0 n p) (done : Halt m v p a) :
    value m v univ ≤ (∑ i, v i (m a i)) + Fintype.card I * δ := by
  obtain ⟨b, round, stop⟩ := done
  have hp := h.normal hv (normal_zero e)
  have le (i : I) (_ : i ∈ univ) : p i (m a i) + surplus v p i ≤ v i (m a i) + δ := by
    by_cases hi : i ∈ active v p
    · rw [stop i hi]
      have d := round.buyers i
      unfold Demands at d
      linarith
    have eq := inactive_empty hv hp hi
    unfold Demands at eq
    rw [hp.empty, hv.empty, sub_self] at eq
    rw [← eq, add_zero]
    exact h.ceiling hv pos _ _
  have sum := sum_le_sum le
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ] at sum
  have ub := weak m hv hp
  rw [bound, ← show sales m p a = revenue m p from round.seller] at ub
  exact ub.trans sum

end
end Vohra.Ascending.Bundle
