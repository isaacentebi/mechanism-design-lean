module

public import Vohra.CapacityCases.Scores

@[expose] public section

/-! The two-bidder descending sale with a threshold on the printed score.
We compute the same profile quantities as the general fractional knapsack
allocation and use the general conditional virtual value theorem to prove
optimality at the corrected threshold. -/

namespace Vohra.CapacityCases
open Capacity Finset Function
open Optimal (Prior Rule offers)
noncomputable section

/-- Serve the highest printed score first, up to capacity, withholding
from any type below c. Equal reports split the remaining supply. -/
def sale (Q c : ℝ) : Rule Bool T :=
  allocate Q (fun _ => shifted c)

def quantity (Q c : ℝ) (s t : T) : ℝ :=
  if c ≤ w s then
    min (level s.2)
      (max 0 (Q - if w s < w t then level t.2 else 0) / (if w t = w s then 2 else 1))
  else 0

private theorem pair_sum (i : Bool) (g : Bool → ℝ) :
    ∑ j, g j = g i + g (!i) := by
  cases i <;> simp [add_comm]

private theorem allocation_eq (Q c : ℝ) (g : Menu 1 1)
    (eligible : ∀ s, 0 ≤ g s ↔ c ≤ w s)
    (order : ∀ s t, rank g s < rank g t ↔ w s < w t) (b : Bool → T) (i : Bool) :
    allocate Q (fun _ => g) b i = quantity Q c (b i) (b (!i)) := by
  have tied (s t : T) : rank g s = rank g t ↔ w s = w t := by
    rw [le_antisymm_iff, le_antisymm_iff (a := w s)]
    simp only [← not_lt, order]
  have count : (↑(Knapsack.tied (priority (fun _ => g) b)
      (priority (fun _ => g) b i)).card : ℝ) =
      if w (b (!i)) = w (b i) then 2 else 1 := by
    have card (u : Finset Bool) : (u.card : ℝ) = ∑ _ ∈ u, (1:ℝ) := by simp
    rw [card, Knapsack.tied, sum_filter, pair_sum i]
    simp only [priority, tied, ↓reduceIte]
    split <;> norm_num
  have points_eq (s : T) : points (rank g s) = g s := rfl
  have demand_eq (s : T) : demand (rank g s) = level s.2 := rfl
  rw [allocate, Knapsack.fill, count, quantity]
  simp only [Knapsack.before, Knapsack.ahead, sum_filter, pair_sum i, priority,
    order, points_eq, demand_eq, eligible, lt_self_iff_false, ↓reduceIte, zero_add]

/-- With two bidders and any supply and cutoff, the descending rule matches
the explicit formula subtracting a higher rival's capacity and splitting a tie. -/
theorem sale_eq (Q c : ℝ) (b : Bool → T) (i : Bool) :
    sale Q c b i = quantity Q c (b i) (b (!i)) :=
  allocation_eq Q c (shifted c) (fun _ => sub_nonneg) (shifted_order c) b i

/-- For either bidder a negative printed score receives nothing at cutoff
zero, while cutoff −6 admits every report under the specified joint law. -/
theorem thresholds (Q : ℝ) (b : Bool → T) (i : Bool) :
    (w (b i) < 0 → sale Q 0 b i = 0) ∧
    sale Q (-6) b i = min (level (b i).2)
      (max 0 (Q - if w (b i) < w (b (!i)) then level (b (!i)).2 else 0) /
        (if w (b (!i)) = w (b i) then 2 else 1)) := by
  rw [sale_eq, sale_eq, quantity, quantity, ite_eq_left (printed_floor _)]
  exact ⟨fun h => ite_eq_right h.not_ge, rfl⟩

/-- With two bidders of capacities at least one, admitting all printed
scores exhausts every nonnegative supply up to two units. -/
theorem exhausted {Q : ℝ} (hq : 0 ≤ Q) (hu : Q ≤ 2) (b : Bool → T) :
    ∑ i, sale Q (-6) b i = Q := by
  have cap (i : Bool) : 1 ≤ level (b i).2 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  rw [Fintype.sum_bool, (thresholds _ _ _).2, (thresholds _ _ _).2]
  simp only [Bool.not_true, Bool.not_false]
  rcases lt_trichotomy (w (b true)) (w (b false)) with h | h | h
  · simp [h, h.not_gt, h.ne, h.ne', max_eq_right hq]
    simp only [max_def, min_def]
    split_ifs <;> linarith [cap true, cap false]
  · simp [h, max_eq_right hq, min_eq_right (show Q / 2 ≤ level (b true).2 by linarith [cap true]),
      min_eq_right (show Q / 2 ≤ level (b false).2 by linarith [cap false])]
  · simp [h, h.not_gt, h.ne, h.ne', max_eq_right hq]
    simp only [max_def, min_def]
    split_ifs <;> linarith [cap true, cap false]

/-- For the specified two-bidder joint law, cutoff −1 on the printed score
produces exactly the descending nonnegative conditional-score allocation. -/
theorem corrected (Q : ℝ) :
    sale Q (-1) = allocate Q (scores F) := by
  funext b i
  rw [sale_eq]
  exact (allocation_eq Q (-1) (score f) cutoff conditional_order b i).symm

/-- For two bidders, nonnegative divisible supply, no capacity inflation
and zero outside option, every threshold on the strictly increasing printed
scores gives anonymous, feasible, monotone quantities with anonymous,
dominant-strategy truthful, ex-post voluntary charges. -/
theorem valid {Q : ℝ} (hq : 0 ≤ Q) (c : ℝ) :
    Border.Anonymous (sale Q c) ∧ Border.Anonymous (charges (sale Q c)) ∧
    Feasible Q (sale Q c) ∧ (∀ i, Monotone (F.interim (sale Q c) i)) ∧
    (∀ i b, Truthful (offers (sale Q c) i b) (offers (charges (sale Q c)) i b) ∧
      Voluntary (offers (sale Q c) i b) (offers (charges (sale Q c)) i b)) ∧
    BIC F (sale Q c) (charges (sale Q c)) ∧ InterimIR F (sale Q c) (charges (sale Q c)) := by
  have anon : Border.Anonymous (sale Q c) := allocation_anonymous _ _
  have ok : Feasible Q (sale Q c) := feasible hq _
  have m : ∀ i, Monotone (F.interim (sale Q c) i) :=
    interim_monotone F Q (fun _ => shifted_mono c)
  have interim_ok (i : Bool) := tariff_implements (interim_bounds F ok i).1
    (interim_bounds F ok i).2 (m i)
  refine ⟨anon, charges_anonymous anon, ok, m, ?_, ?_, ?_⟩
  · intro i b
    rw [offers_charges]
    have h := tariff_implements (offer_bounds ok i b).1 (offer_bounds ok i b).2
      (allocate_monotone Q (fun _ => shifted_mono c) i b)
    exact ⟨h.1, h.2.1⟩
  · intro i
    rw [interim_charges]
    exact (interim_ok i).1
  · intro i
    rw [interim_charges]
    exact (interim_ok i).2.1

/-- Under this joint law with nonnegative supply, no capacity inflation
and zero outside option, no payments satisfying even the downward relaxation
can improve on the normalized charges for a fixed threshold allocation. -/
theorem maximal {Q : ℝ} (hq : 0 ≤ Q) (c : ℝ) (p : Rule Bool T)
    (h : Downward F (sale Q c) p) :
    F.expected p ≤ F.expected (charges (sale Q c)) := by
  obtain ⟨_, _, ok, mono, _⟩ := valid hq c
  rw [F.expected_eq, F.expected_eq]
  apply sum_le_sum
  intro i _
  rw [interim_charges]
  have up := downward_bound (interim_bounds F ok i).1
    (fun _ _ _ l => mono i ⟨le_rfl, l⟩) ⟨(h i).1, (h i).2.1⟩ (h i).2.2
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (up t) (F.pos i t).le

/-- With this joint law and any nonnegative supply, cutoff zero maximizes
the displayed score objective even over all feasible allocations. -/
theorem printed_best {Q : ℝ} (hq : 0 ≤ Q) {x : Rule Bool T} (hx : Feasible Q x) :
    F.weighted (fun _ => w) x ≤ F.weighted (fun _ => w) (sale Q 0) := by
  have eq : shifted 0 = w := by funext t; simp [shifted]
  rw [sale, eq]
  exact weighted_best F hq _ hx

/-- For this joint law, nonnegative divisible supply, no capacity inflation
and zero outside option, cutoff −1 with normalized charges maximizes actual
revenue even over the full downward relaxation. -/
theorem optimal_sale {Q : ℝ} (hq : 0 ≤ Q) :
    Optimum F Q (sale Q (-1)) (charges (sale Q (-1))) := by
  rw [corrected]
  exact optimal F hq fun _ => conditional_mono

end
end Vohra.CapacityCases
