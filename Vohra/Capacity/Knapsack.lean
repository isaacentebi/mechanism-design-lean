module

public import Vohra.Optimal.Prior

@[expose] public section

/-! Section 6.5.2, p. 157. A profile orders bidders by priority.
Equal priorities have the same unit score and capacity. Serve whole
priority groups in descending order, dividing the remaining supply
equally within the last group served. -/

namespace Vohra.Capacity.Knapsack
open Finset
noncomputable section

variable {I L : Type} [Fintype I] [LinearOrder L]

def ahead (a : I → L) (u : L) := univ.filter fun i => u < a i

def tied (a : I → L) (u : L) := univ.filter fun i => a i = u

def before (d : L → ℝ) (a : I → L) (u : L) :=
  ∑ i ∈ ahead a u, d (a i)

def fill (Q : ℝ) (w d : L → ℝ) (a : I → L) (u : L) :=
  if 0 ≤ w u then min (d u) (max 0 (Q - before d a u) / (tied a u).card) else 0

def Pack (Q : ℝ) (d : L → ℝ) (a : I → L) (y : I → ℝ) :=
  (∀ i, 0 ≤ y i ∧ y i ≤ d (a i)) ∧ ∑ i, y i ≤ Q

variable {Q : ℝ} {a : I → L} {w d : L → ℝ}

@[simp] theorem mem_ahead {i : I} {u : L} : i ∈ ahead a u ↔ u < a i := by
  simp [ahead]

@[simp] theorem mem_tied {i : I} {u : L} : i ∈ tied a u ↔ a i = u := by
  simp [tied]

theorem card_pos (a : I → L) (i : I) : 0 < ((tied a (a i)).card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, mem_tied.mpr rfl⟩)

theorem fill_bounds (Q : ℝ) (w : L → ℝ) (hd : ∀ u, 0 ≤ d u) (a : I → L) (u : L) :
    0 ≤ fill Q w d a u ∧ fill Q w d a u ≤ d u := by
  unfold fill
  split
  · exact ⟨le_min (hd _) (div_nonneg (le_max_left _ _) (Nat.cast_nonneg _)), min_le_left _ _⟩
  exact ⟨le_rfl,hd _⟩

private theorem group_sum (a : I → L) (i : I) (f : L → ℝ) :
    ∑ j ∈ tied a (a i), f (a j) = (tied a (a i)).card * f (a i) := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun _ hj => congrArg f (mem_tied.mp hj)

private theorem group_fill (Q : ℝ) (a : I → L) (d : L → ℝ) (i : I) (hw : 0 ≤ w (a i)) :
    ∑ j ∈ tied a (a i), fill Q w d a (a j) =
      min (∑ j ∈ tied a (a i), d (a j)) (max 0 (Q - before d a (a i))) := by
  rw [group_sum a i (fill Q w d a), group_sum a i d, fill, ite_eq_left hw,
    mul_min_of_nonneg _ _ (card_pos a i).le, mul_div_cancel₀ _ (card_pos a i).ne']

private theorem min_add {B D : ℝ} (hd : 0 ≤ D) :
    min Q B + min D (max 0 (Q - B)) = min Q (B + D) := by
  rcases le_total Q B with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), min_eq_right hd,
      add_zero, min_eq_left (by linarith)]
  rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
  rcases le_total D (Q - B) with e | e
  · rw [min_eq_left e, min_eq_right (by linarith)]
  rw [min_eq_right e, min_eq_left (by linarith)]
  ring

/- At every nonnegative cutoff, fill as much as possible and beat
any feasible rival at every lower baseline score. -/
private theorem frontier (hq : 0 ≤ Q) (hw : Monotone w) (hd : ∀ u, 0 ≤ d u)
    (a : I → L) (S : Finset I)
    (upper : ∀ i ∈ S, ∀ j, a i ≤ a j → j ∈ S) (pos : ∀ i ∈ S, 0 ≤ w (a i))
    (z : ℝ) (hz : ∀ i ∈ S, z ≤ w (a i)) :
    (∑ i ∈ S, fill Q w d a (a i)) = min Q (∑ i ∈ S, d (a i)) ∧
    ∀ y, Pack Q d a y → (∑ i ∈ S, (w (a i) - z) * y i) ≤
      ∑ i ∈ S, (w (a i) - z) * fill Q w d a (a i) := by
  induction S using Finset.strongInductionOn generalizing z with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp [min_eq_right hq]
    obtain ⟨b,hb,hmin⟩ := exists_min_image S a hs
    have sub : ahead a (a b) ⊆ S := fun i hi => upper b hb i (mem_ahead.mp hi).le
    have proper : ahead a (a b) ⊂ S :=
      ⟨sub, fun e => (lt_irrefl _) (mem_ahead.mp (e hb))⟩
    have split (f : I → ℝ) :
        ∑ i ∈ S, f i = ∑ i ∈ ahead a (a b), f i + ∑ i ∈ tied a (a b), f i := by
      have e : S.filter (fun i => a b < a i) = ahead a (a b) := by
        ext i
        rw [mem_filter, mem_ahead]
        exact ⟨And.right, fun h => ⟨upper b hb i h.le,h⟩⟩
      have g : S.filter (fun i => ¬a b < a i) = tied a (a b) := by
        ext i
        rw [mem_filter, mem_tied, not_lt]
        exact ⟨fun h => le_antisymm h.2 (hmin _ h.1),
          fun h => ⟨upper b hb i h.ge,h.le⟩⟩
      rw [← sum_filter_add_sum_filter_not S (fun i => a b < a i) f, e, g]
    obtain ⟨amt,cmp⟩ := ih _ proper
      (fun _ hi _ h => mem_ahead.mpr ((mem_ahead.mp hi).trans_le h))
      (fun _ hi => pos _ (sub hi)) (w (a b)) (fun _ hi => hw (mem_ahead.mp hi).le)
    have total : (∑ i ∈ S, fill Q w d a (a i)) = min Q (∑ i ∈ S, d (a i)) := by
      rw [split, split (fun i => d (a i)), amt, group_fill Q a d b (pos b hb)]
      exact min_add (sum_nonneg fun _ _ => hd _)
    refine ⟨total,fun y hy => ?_⟩
    have ly : ∑ i ∈ S, y i ≤ ∑ i ∈ S, fill Q w d a (a i) := by
      rw [total]
      exact le_min ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun i _ _ => (hy.1 i).1)).trans hy.2) (sum_le_sum fun i _ => (hy.1 i).2)
    have parts (x : I → ℝ) :
        ∑ i ∈ S, (w (a i) - z) * x i =
          ∑ i ∈ ahead a (a b), (w (a i) - w (a b)) * x i +
            (w (a b) - z) * ∑ i ∈ S, x i := by
      have equal : ∑ i ∈ tied a (a b), (w (a i) - w (a b)) * x i = 0 :=
        sum_eq_zero fun i hi => by rw [mem_tied.mp hi, sub_self, zero_mul]
      rw [← add_zero (∑ i ∈ ahead a (a b), (w (a i) - w (a b)) * x i),
        ← equal, ← split, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [parts y, parts (fun i => fill Q w d a (a i))]
    exact add_le_add (cmp y hy) (mul_le_mul_of_nonneg_left ly (sub_nonneg.mpr (hz b hb)))

/-- For finitely many bidders with nonnegative divisible supply and capacities and scores
nondecreasing in priority, serving nonnegative scores in descending priority order with equal
shares within each priority group is feasible and maximizes total score times quantity. -/
theorem optimal (hq : 0 ≤ Q) (hw : Monotone w) (hd : ∀ u, 0 ≤ d u) (a : I → L) :
    Pack Q d a (fun i => fill Q w d a (a i)) ∧
      ∀ y, Pack Q d a y → (∑ i, w (a i) * y i) ≤ ∑ i, w (a i) * fill Q w d a (a i) := by
  let S := univ.filter fun i => 0 ≤ w (a i)
  have pos : ∀ i ∈ S, 0 ≤ w (a i) := fun _ hi => (mem_filter.mp hi).2
  obtain ⟨amt,cmp⟩ := frontier hq hw hd a S
    (fun i hi j h => mem_filter.mpr ⟨mem_univ _,(pos i hi).trans (hw h)⟩) pos 0 pos
  have full : (∑ i, fill Q w d a (a i)) = ∑ i ∈ S, fill Q w d a (a i) := by
    symm
    apply sum_subset (subset_univ S)
    intro i hi h
    exact ite_eq_right fun e => h (mem_filter.mpr ⟨hi,e⟩)
  refine ⟨⟨fun i => fill_bounds Q w hd a _, by rw [full, amt]; exact min_le_left _ _⟩,
    fun y hy => ?_⟩
  rw [← sum_filter_add_sum_filter_not univ (fun i => 0 ≤ w (a i)) (fun i => w (a i) * y i),
      ← sum_filter_add_sum_filter_not univ (fun i => 0 ≤ w (a i))
        (fun i => w (a i) * fill Q w d a (a i))]
  refine add_le_add (by simpa only [sub_zero] using cmp y hy) (sum_le_sum fun i hi => ?_)
  have h := (mem_filter.mp hi).2
  rw [fill, ite_eq_right h, mul_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (hy.1 i).1

theorem permute (Q : ℝ) (w d : L → ℝ) (a : I → L) (u : L) (e : Equiv.Perm I) :
    fill Q w d (a ∘ e) u = fill Q w d a u := by
  have hb : before d (a ∘ e) u = before d a u :=
    sum_equiv e (by simp) (fun _ _ => rfl)
  have he : (tied (a ∘ e) u).card = (tied a u).card :=
    card_equiv e (by simp)
  rw [fill, fill, hb, he]

variable {b : I → L} {i : I}

/- After a strict priority increase, every rival now ahead of or tied
with this bidder was previously ahead. -/
private theorem before_change [DecidableEq I] (hd : ∀ u, 0 ≤ d u) (hi : a i < b i)
    (other : ∀ j, j ≠ i → b j = a j) :
    before d b (b i) + ∑ j ∈ (tied b (b i)).erase i, d (b j) ≤ before d a (a i) := by
  let S := ahead b (b i) ∪ (tied b (b i)).erase i
  have both (j : I) (hj : j ∈ S) : j ≠ i ∧ b i ≤ b j := by
    rcases mem_union.mp hj with h | h
    · have hlt := mem_ahead.mp h
      exact ⟨fun e => hlt.ne (congrArg b e.symm), hlt.le⟩
    exact ⟨(mem_erase.mp h).1,(mem_tied.mp (mem_erase.mp h).2).ge⟩
  have sub : S ⊆ ahead a (a i) := by
    intro j hj
    obtain ⟨ne,le⟩ := both j hj
    rw [mem_ahead, ← other j ne]
    exact hi.trans_le le
  have dis : Disjoint (ahead b (b i)) ((tied b (b i)).erase i) :=
    disjoint_left.mpr fun _ h h' => (mem_ahead.mp h).ne (mem_tied.mp (mem_erase.mp h').2).symm
  unfold before
  rw [← sum_union dis]
  calc
    _ = ∑ j ∈ S, d (a j) := sum_congr rfl fun j hj => congrArg d (other j (both j hj).1)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => hd _

/-- With monotone scores and nonnegative capacities, raising one bidder's priority and weakly raising that bidder's capacity while fixing all rivals cannot reduce the quantity assigned. -/
theorem fill_monotone (Q : ℝ) (hw : Monotone w) (hd : ∀ u, 0 ≤ d u)
    (hi : a i ≤ b i) (hc : d (a i) ≤ d (b i)) (other : ∀ j, j ≠ i → b j = a j) :
    fill Q w d a (a i) ≤ fill Q w d b (b i) := by
  classical
  rcases hi.eq_or_lt with he | lt
  · have eq : a = b := funext fun j => by
      by_cases h : j = i
      · rwa [h]
      exact (other j h).symm
    rw [eq]
  let x := fill Q w d a (a i)
  have xn := (fill_bounds Q w hd a (a i)).1
  rcases xn.eq_or_lt with h | xp
  · rw [← h]
    exact (fill_bounds Q w hd b (b i)).1
  have pos : 0 ≤ w (a i) := by
    by_contra h
    rw [fill, ite_eq_right h] at xp
    exact (lt_irrefl _) xp
  have bx : x ≤ d (b i) := (fill_bounds Q w hd a _).2.trans hc
  have rx : x ≤ Q - before d a (a i) := by
    have one : 1 ≤ ((tied a (a i)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (show (tied a (a i)).Nonempty from ⟨i,mem_tied.mpr rfl⟩)
    have h : x ≤ max 0 (Q - before d a (a i)) := by
      unfold x fill
      rw [ite_eq_left pos]
      exact (min_le_right _ _).trans (div_le_self (le_max_left _ _) one)
    exact (le_max_iff.mp h).resolve_left (not_le.mpr xp)
  have mx : x * (tied b (b i)).card ≤ x + ∑ j ∈ (tied b (b i)).erase i, d (b j) := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const, ← add_sum_erase _ _ (show i ∈ tied b (b i) from mem_tied.mpr rfl)]
    apply add_le_add le_rfl
    exact sum_le_sum fun _ hj => by rw [mem_tied.mp (mem_erase.mp hj).2]; exact bx
  change x ≤ fill Q w d b (b i)
  rw [fill, ite_eq_left (pos.trans (hw hi))]
  refine le_min bx ((le_div_iff₀ (card_pos b i)).mpr ?_)
  exact le_trans (by linarith [before_change hd lt other]) (le_max_right _ _)

end
end Vohra.Capacity.Knapsack
