module

public import Vohra.Interpretation.Prices

@[expose] public section

/-! A finite clue about the rival in Example 13. Only the bidder worth two can
benefit from the clue under these bills. The joint probabilities of a signal
and a rival bid are the corresponding conditional probabilities divided by two. -/

namespace Vohra.Interpretation
open Correlated.Example13
noncomputable section

variable {S : Type} [Fintype S]

structure Signal (S : Type) [Fintype S] where
  low : S → ℝ
  high : S → ℝ
  low_nonneg : ∀ s, 0 ≤ low s
  high_nonneg : ∀ s, 0 ≤ high s
  low_sum : ∑ s, low s = 1
  high_sum : ∑ s, high s = 1

namespace Signal

variable (C : Signal S) (d : ℝ)

/-- The expected contribution of one possible clue to the gain from changing bids. -/
def part (t r : T) (s : S) : ℝ :=
  C.low s / 2 * (net d t r 1 - net d t t 1) +
  C.high s / 2 * (net d t r 2 - net d t t 2)

def advantage (t : T) (act : S → T) : ℝ := ∑ s, C.part d t (act s) s

def respond (s : S) : T := if C.high s < C.low s then 1 else 2

def value : ℝ := d / 4 * ∑ s, |C.low s - C.high s|

private theorem nonpos {t r : T} (h : ¬(t = 2 ∧ r = 1)) (s : S)
    (hd : d ∈ Set.Icc (0:ℝ) (1/2)) : C.part d t r s ≤ 0 := by
  have H (i : T) : net d t r i - net d t t i ≤ 0 :=
    sub_nonpos.mpr <| le_of_not_gt fun h' => h (only_switch hd i t r h')
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (C.low_nonneg s) (by norm_num)) (H 1))
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (C.high_nonneg s) (by norm_num)) (H 2))

private theorem part_one (s : S) :
    C.part d 2 1 s = d / 2 * (C.low s - C.high s) := by
  rw [part, (switch d).1, (switch d).2]
  ring

private theorem part_best (s : S) :
    C.part d 2 (C.respond s) s =
      d / 4 * (|C.low s - C.high s| + (C.low s - C.high s)) := by
  unfold respond
  split
  next h => rw [part_one, abs_of_pos (sub_pos.mpr h)]; ring
  next h => rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]; simp [part]

private theorem dominates (hd : d ∈ Set.Icc (0:ℝ) (1/2)) (s : S) (r : T) :
    C.part d 2 r s ≤ C.part d 2 (C.respond s) s := by
  have h0 := hd.1
  unfold respond
  split
  next h =>
    by_cases hr : r = 1
    · exact le_of_eq (by rw [hr])
    refine (C.nonpos d (by simp [hr]) s hd).trans ?_
    rw [part_one]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h.le)
  next h =>
    have hz : C.part d 2 2 s = 0 := by simp [part]
    rw [hz]
    by_cases hr : r = 1
    · rw [hr, part_one]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_gt h))
    exact C.nonpos d (by simp [hr]) s hd

/-- Under Example 13's equally likely rival bids and a shift from zero to one half, no bid
chosen using any finite clue improves on truthful expected payoff for a type below two. -/
theorem low_no_gain {t : T} (ht : t ≠ 2) (hd : d ∈ Set.Icc (0:ℝ) (1/2))
    (act : S → T) : C.advantage d t act ≤ 0 :=
  Finset.sum_nonpos fun s _ => C.nonpos d (by simp [ht]) s hd

/-- Under Example 13's fair rival bids and a shift from zero to one half, a bidder worth two
maximizes expected value minus payment by bidding one exactly on clues more likely under one,
earning the shift times one quarter of the sum of absolute likelihood differences over honesty. -/
theorem best (hd : d ∈ Set.Icc (0:ℝ) (1/2)) :
    C.advantage d 2 C.respond = C.value d ∧
    ∀ act, C.advantage d 2 act ≤ C.value d := by
  have he : C.advantage d 2 C.respond = C.value d := by
    unfold advantage value
    simp_rw [part_best]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      C.low_sum, C.high_sum, sub_self, add_zero]
  refine ⟨he, fun act => ?_⟩
  rw [← he]
  exact Finset.sum_le_sum fun s _ => C.dominates d hd s (act s)

/-- With equally likely rival bids and a shift from zero to one half in Example 13, even
random bids based only on the clue cannot improve on the best deterministic response for
a bidder worth two. -/
theorem mixed_le (hd : d ∈ Set.Icc (0:ℝ) (1/2)) (p : S → T → ℝ)
    (hp : ∀ s r, 0 ≤ p s r) (ht : ∀ s, ∑ r, p s r = 1) :
    (∑ s, ∑ r, p s r * C.part d 2 r s) ≤ C.value d := by
  rw [← (C.best d hd).1]
  apply Finset.sum_le_sum
  intro s _
  calc
    _ ≤ ∑ r, p s r * C.part d 2 (C.respond s) s :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (C.dominates d hd s r) (hp s r)
    _ = _ := by rw [← Finset.sum_mul, ht, one_mul]

/-- For fair rival bids and a shift between zero and one half in Example 13, honesty
maximizes expected payoff for all types even after using a finite clue exactly when the shift
is zero or every clue has the same probability under either rival bid. -/
theorem no_gain_iff (hd : d ∈ Set.Icc (0:ℝ) (1/2)) :
    (∀ t act, C.advantage d t act ≤ 0) ↔ d = 0 ∨ C.low = C.high := by
  constructor
  · intro h
    by_cases hz : d = 0
    · exact Or.inl hz
    right
    have hu := h 2 C.respond
    rw [(C.best d hd).1, value] at hu
    have hpos : 0 < d := lt_of_le_of_ne hd.1 (Ne.symm hz)
    funext s
    by_contra hb
    have ha : 0 < |C.low s - C.high s| := abs_pos.mpr (sub_ne_zero.mpr hb)
    have hs : 0 < ∑ x, |C.low x - C.high x| :=
      ha.trans_le <| Finset.single_le_sum (f := fun x => |C.low x - C.high x|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ _)
    exact hu.not_gt (mul_pos (by positivity) hs)
  · intro h t act
    by_cases ht : t = 2
    · subst t
      refine ((C.best d hd).2 act).trans ?_
      rcases h with hz|hz <;> simp [value, hz]
    exact C.low_no_gain d ht hd act

def binary (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : Signal (Fin 2) where
  low := ![p, 1 - p]
  high := ![1 - p, p]
  low_nonneg := by intro s; fin_cases s <;> norm_num <;> linarith [hp.1, hp.2]
  high_nonneg := by intro s; fin_cases s <;> norm_num <;> linarith [hp.1, hp.2]
  low_sum := by simp [Fin.sum_univ_two]
  high_sum := by simp [Fin.sum_univ_two]

/-- With equally likely rival bids, a quarter shift and a clue identifying each bid with
the same probability p, the best expected gain for a bidder worth two is |2p − 1|/8. -/
theorem binary_gain (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (binary p hp).advantage (1/4) 2 (binary p hp).respond = |2*p - 1|/8 ∧
    ∀ act, (binary p hp).advantage (1/4) 2 act ≤ |2*p - 1|/8 := by
  have he : (binary p hp).value (1/4) = |2*p - 1|/8 := by
    simp only [value, binary, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_sub_comm (1 - p) p, show p - (1 - p) = 2*p - 1 by ring]
    ring
  rw [← he]
  exact (binary p hp).best _ (by norm_num [Set.mem_Icc])

/-- With fair rival bids and a quarter shift in Example 13, the optimal clue-based response
of a bidder worth two gains zero for a coin flip, 1/16 at 75 percent accuracy in each state
and 1/8 for an exact observation, all measured before seeing the clue. -/
theorem three_cases :
    (binary (1/2) (by norm_num [Set.mem_Icc])).value (1/4) = 0 ∧
    (binary (3/4) (by norm_num [Set.mem_Icc])).value (1/4) = 1/16 ∧
    (binary 1 (by norm_num [Set.mem_Icc])).value (1/4) = 1/8 := by
  norm_num [value, binary, Fin.sum_univ_two]

end Signal
end
end Vohra.Interpretation
