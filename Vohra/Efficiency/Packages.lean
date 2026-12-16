module

public import Vohra.Efficiency.Groves

@[expose] public section

/-! Section 5.2. The finite type A enumerates feasible assignments. In
a sale of indivisible goods B can be the set of bundles and m a i the
bundle delivered to bidder i by assignment a. A coalition keeps the
parts for its members and can discard the others. -/

namespace Vohra.Efficiency.Packages
open Finset
noncomputable section

variable {I A B : Type} [Fintype A] [Nonempty A]

def value (m : A → I → B) (v : I → B → ℝ) (s : Finset I) :=
  univ.sup' univ_nonempty (fun a => ∑ i ∈ s, v i (m a i))

variable (m : A → I → B) (v : I → B → ℝ)

theorem assignment_le (s : Finset I) (a : A) :
    ∑ i ∈ s, v i (m a i) ≤ value m v s :=
  le_sup' (fun a => ∑ i ∈ s, v i (m a i)) (mem_univ a)

theorem attains (s : Finset I) : ∃ a : A, value m v s = ∑ i ∈ s, v i (m a i) := by
  obtain ⟨a, _, e⟩ := exists_mem_eq_sup' (s := (univ : Finset A)) univ_nonempty
    (fun a => ∑ i ∈ s, v i (m a i))
  exact ⟨a, e⟩

theorem value_mono (hv : ∀ i b, 0 ≤ v i b) : Monotone (value m v) := by
  intro s t st
  obtain ⟨a, e⟩ := attains m v s
  rw [e]
  exact (sum_le_sum_of_subset_of_nonneg st (fun i _ _ => hv i _)).trans (assignment_le m v t a)

@[simp] theorem value_empty : value m v ∅ = 0 := by
  obtain ⟨a, e⟩ := attains m v ∅
  simpa using e

theorem value_nonneg (hv : ∀ i b, 0 ≤ v i b) (s : Finset I) : 0 ≤ value m v s := by
  simpa using value_mono m v hv (empty_subset s)

variable [Fintype I]

/-- DP3 uses a bidder-specific price for every bundle and a bound on
the seller's revenue under every assignment. -/
structure Dual (m : A → I → B) (v : I → B → ℝ) (u : I → ℝ) (r : ℝ)
    (p : I → B → ℝ) : Prop where
  buyers : ∀ i, 0 ≤ u i
  seller : 0 ≤ r
  prices : ∀ i b, 0 ≤ p i b
  cover : ∀ i b, v i b ≤ p i b + u i
  revenue : ∀ a, ∑ i, p i (m a i) ≤ r

variable {m v} {u : I → ℝ} {r : ℝ} {p : I → B → ℝ}

/-- Any feasible dual leaves at least as much total surplus with the
seller and any group of buyers as those parties could generate on their own. -/
theorem Dual.coalition (d : Dual m v u r p) (s : Finset I) :
    value m v s ≤ r + ∑ i ∈ s, u i := by
  obtain ⟨a, e⟩ := attains m v s
  rw [e]
  refine (sum_le_sum (fun i _ => d.cover i (m a i))).trans ?_
  rw [sum_add_distrib]
  exact add_le_add_left ((sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun i _ _ => d.prices i (m a i))).trans (d.revenue a)) _

def Optimal (m : A → I → B) (v : I → B → ℝ) (u : I → ℝ) (r : ℝ) (p : I → B → ℝ) :=
  Dual m v u r p ∧ ∀ u' r' p', Dual m v u' r' p' → r + ∑ i, u i ≤ r' + ∑ i, u' i

/-- With nonnegative values, charging each buyer their full stated value
for each bundle is feasible in DP3 and the seller's revenue bound is tight. -/
theorem full_prices (m : A → I → B) (hv : ∀ i b, 0 ≤ v i b) :
    Dual m v (fun _ => 0) (value m v univ) v :=
  ⟨fun _ => le_rfl, value_nonneg m v hv _, hv, fun _ _ => by simp, assignment_le m v _⟩

/-- For finitely many buyers with nonnegative bundle values and a finite nonempty assignment
set, a DP3 solution is optimal exactly when it is feasible and its seller revenue bound plus
buyer surplus bounds equal maximum welfare. -/
theorem optimal_iff (hv : ∀ i b, 0 ≤ v i b) :
    Optimal m v u r p ↔ Dual m v u r p ∧ r + ∑ i, u i = value m v univ := by
  constructor
  · rintro ⟨d, lo⟩
    exact ⟨d, le_antisymm (by simpa using lo _ _ _ (full_prices m hv)) (d.coalition _)⟩
  · rintro ⟨d, e⟩
    exact ⟨d, fun _ _ _ d' => e.trans_le (d'.coalition _)⟩

/-- For finitely many buyers with nonnegative real bundle values and a finite nonempty set of
assignments, if nonnegative personalized prices and bounds minimize the sum of bounds covering
each buyer’s value minus price and the seller’s receipts on every assignment, every welfare
maximizer gives each buyer a best bundle and the seller maximum receipts. -/
theorem support (hv : ∀ i b, 0 ≤ v i b) (op : Optimal m v u r p) {a : A}
    (best : value m v univ = ∑ i, v i (m a i)) :
    (∀ i, v i (m a i) - p i (m a i) = u i ∧
      ∀ b, v i b - p i b ≤ v i (m a i) - p i (m a i)) ∧
    (∑ i, p i (m a i)) = r := by
  obtain ⟨d, tight⟩ := (optimal_iff hv).mp op
  have cmp (i : I) (_ : i ∈ univ) := d.cover i (m a i)
  have e : ∑ i, v i (m a i) = ∑ i, (p i (m a i) + u i) := by
    refine le_antisymm (sum_le_sum cmp) ?_
    rw [sum_add_distrib, ← best, ← tight]
    exact add_le_add_left (d.revenue a) _
  constructor
  · intro i
    have j := (sum_eq_sum_iff_of_le cmp).mp e i (mem_univ i)
    constructor
    · linarith
    · intro b
      linarith [d.cover i b]
  · rw [sum_add_distrib] at e
    linarith

section
variable [Fintype B] [DecidableEq B]

structure Relaxation (m : A → I → B) (y : I → B → ℝ) (δ : A → ℝ) : Prop where
  qty : ∀ i b, 0 ≤ y i b
  mass : ∀ a, 0 ≤ δ a
  capacity : ∀ i b, y i b ≤ ∑ a, if m a i = b then δ a else 0
  unit : ∀ i, ∑ b, y i b ≤ 1
  total : ∑ a, δ a ≤ 1

def objective (v y : I → B → ℝ) := ∑ i, ∑ b, v i b * y i b

/-- With finitely many buyers and bundles, a finite nonempty assignment set and nonnegative real
values, fractional welfare cannot exceed the best whole assignment if nonnegative assignment
weights total at most one and each buyer’s nonnegative quantities total at most one and are
covered bundle by bundle by those weights. -/
theorem relaxation_le {y : I → B → ℝ} {δ : A → ℝ} (hv : ∀ i b, 0 ≤ v i b)
    (h : Relaxation m y δ) : objective v y ≤ value m v univ := by
  have row (i : I) : ∑ b, v i b * y i b ≤ ∑ a, v i (m a i) * δ a := by
    refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h.capacity i b) (hv i b)).trans ?_
    simp only [mul_sum]
    rw [sum_comm]
    simp [mul_ite]
  refine (sum_le_sum (fun i _ => row i)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ a, value m v univ * δ a := by
      apply sum_le_sum
      intro a _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (assignment_le m v _ a) (h.mass a)
    _ ≤ value m v univ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (value_nonneg m v hv _) h.total

/-- (Theorem 5.2.1) For finitely many buyers and bundles, a finite nonempty set of assignments
and nonnegative real values, a whole assignment attains both the minimum personalized price
bound and the maximum fractional welfare when nonnegative assignment weights total at most one
and each buyer’s nonnegative quantities total at most one and cannot exceed the weight assigning
them each bundle. -/
theorem cap3 (m : A → I → B) (hv : ∀ i b, 0 ≤ v i b) :
    ∃ (y : I → B → ℝ) (δ : A → ℝ), Relaxation m y δ ∧
      (∀ i b, y i b = 0 ∨ y i b = 1) ∧ (∀ a, δ a = 0 ∨ δ a = 1) ∧
      objective v y = value m v univ ∧
      (∀ y' δ', Relaxation m y' δ' → objective v y' ≤ objective v y) ∧
      Optimal m v (fun _ => 0) (objective v y) v := by
  classical
  obtain ⟨a, ha⟩ := attains m v univ
  let y (i : I) (b : B) : ℝ := if m a i = b then 1 else 0
  let δ (z : A) : ℝ := if z = a then 1 else 0
  have e : objective v y = value m v univ := by simp [objective, y, mul_ite, ha]
  refine ⟨y, δ, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, e, ?_, ?_⟩
  · intro i b
    unfold y; split <;> simp
  · intro z
    unfold δ; split <;> simp
  · intro i b
    refine (le_of_eq ?_).trans (single_le_sum (f := fun z => if m z i = b then δ z else 0)
      (by intros; unfold δ; split_ifs <;> simp) (mem_univ a))
    simp [y, δ]
  · intro i
    simp [y]
  · simp [δ]
  · intro i b
    unfold y
    split <;> simp
  · intro z
    unfold δ
    split <;> simp
  · intro y' δ' h
    rw [e]
    exact relaxation_le hv h
  · rw [e, optimal_iff hv]
    exact ⟨full_prices m hv, by simp⟩

end
end
end Vohra.Efficiency.Packages
