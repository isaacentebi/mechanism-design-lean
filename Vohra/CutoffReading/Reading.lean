module

public import Vohra.CutoffReading.Example

@[expose] public section

/-! Pages 137–138 define the cutoffs by first occurrences.  The weak
inequality in item (1) instead permits the lower cutoff to be excluded.
Keep those two readings separate. -/

namespace Vohra.CutoffReading
open Finset Optimal Border Budget
noncomputable section

private theorem successor (i : T) : nextType i = ![1, 2, 3, 3] i := by
  have adj {j k : T} (h : j.val + 1 = k.val) : nextType j = k := by
    have lt : j < k := by rw [Fin.lt_def, ← h]; exact Nat.lt_succ_self _
    apply le_antisymm (next_le lt)
    rw [Fin.le_def, ← h]
    exact lt_next lt
  fin_cases i
  · exact adj (by decide)
  · exact adj (by decide)
  · exact adj (by decide)
  · exact le_antisymm ((show ∀ j : T, j ≤ 3 by decide) _) (le_next _)

private theorem scores (η : ℝ) :
    corrected f value η = ![-2/9 + 20/9*η, 4/5 + 4*η, 5/2 + 5*η, 4 + 10*η] := by
  funext t
  fin_cases t <;>
    norm_num [corrected, virtual, successor, value, f, tailMass, sum_filter, Fin.sum_univ_four] <;>
    ring

private theorem printed : tieRate f value 1 = 11/70 := by
  norm_num [tieRate, successor, value, survival, tail, sum_filter, Fin.sum_univ_four, Fin.le_def, f]

private theorem wrong_sign : corrected f value (tieRate f value 1) 0 = 8/63 := by
  rw [printed, scores]
  norm_num

/-- With two bidders drawing values 1 through 4 with probabilities 9, 5, 4 and 2 divided by 20
and budget 79/40, the optimum first assigns a positive chance at 2, first charges the budget at 3,
and earns 22/25 per bidder. -/
theorem menu :
    price value q = ![0, 23/20, budget, budget] ∧
    IsLeast {t | 0 < q t} 1 ∧ IsLeast {t | price value q t = budget} 2 ∧
    q 1 = efficient 2 f 1 ∧ q 2 = q 3 ∧ payoff f (virtual f value) q = 22/25 := by
  have prices : price value q = ![0, 23/20, budget, budget] := by
    funext t
    rw [grid_price values_step]
    fin_cases t <;> norm_num [value, sum_filter, Fin.sum_univ_four, q, budget]
  refine ⟨prices, ⟨by norm_num [q], ?_⟩, ⟨by norm_num [prices], ?_⟩, ?_, rfl, ?_⟩
  · intro t h
    fin_cases t <;> norm_num [q] at h <;> decide
  · intro t h
    fin_cases t <;> norm_num [prices, budget] at h <;> decide
  · norm_num [q, efficient, survival, tail, tailMass, sum_filter, Fin.sum_univ_four, f]
  · rw [payoff, ← virtual_identity regular.1, prices]
    norm_num [Fin.sum_univ_four, f, budget]

/-- With two bidders drawing values 1 through 4 with probabilities 9, 5, 4 and 2 divided by 20
and budget 79/40, applying (6.28) at the first binding payment gives 11/70 and a strictly positive
score of 8/63 below the first winner, so even changing item (1) to strict exclusion leaves the
cutoff in item (4) wrong. -/
theorem first_winner_fails :
    tieRate f value 1 = 11/70 ∧ corrected f value (tieRate f value 1) 0 = 8/63 ∧
    ¬ Support 2 f value budget (tieRate f value 1) q ∧
    ∀ (a : T → ℝ) (r i : T), Solves 2 f value budget a →
      IsLeast {t | 0 < a t} r → IsLeast {t | price value a t = budget} (nextType i) →
      (∃ t, t < r ∧ 0 < corrected f value (tieRate f value i) t) ∧
      ¬ IsLeast {t | 0 ≤ corrected f value (tieRate f value i) t} r := by
  refine ⟨printed, wrong_sign, by rw [support_iff, printed]; norm_num, ?_⟩
  intro a r i opt win bind
  rw [(unique a).mp opt] at win bind
  have hr := win.unique menu.2.1
  have hi := bind.unique menu.2.2.1
  rw [successor] at hi
  have ei : i = 1 := by
    fin_cases i <;> norm_num at hi
    decide
  subst i r
  have pos : 0 < corrected f value (tieRate f value 1) 0 := by rw [wrong_sign]; norm_num
  exact ⟨⟨0, by decide, pos⟩, fun h => (show ¬(1 : T) ≤ 0 by decide) (h.2 pos.le)⟩

/-- With two bidders drawing values 1 through 4 with probabilities 9, 5, 4 and 2 divided by 20
and budget 79/40, complementary slackness at the optimum makes (6.28) violate the dual inequality
for value 1 on page 137 independently of the virtual value assigned to the top pool. -/
theorem first_dual_row :
    mass f q (tail 0) < 1/2 ∧ q 0 < q 1 ∧
    ¬ ∃ β lam : ℝ, β * (1/2 - mass f q (tail 0)) = 0 ∧ lam * (q 1 - q 0) = 0 ∧
      f 0 * virtual f value 0 ≤ -tieRate f value 1 + f 0 * β + lam := by
  have slack : mass f q (tail 0) < 1/2 := by
    norm_num [mass, tail, sum_filter, Fin.sum_univ_four, Fin.le_def, q, f]
  have rise : q 0 < q 1 := by norm_num [q]
  refine ⟨slack, rise, ?_⟩
  rintro ⟨β, lam, hb, hl, dual⟩
  rw [(mul_eq_zero.mp hb).resolve_right (sub_pos.mpr slack).ne',
      (mul_eq_zero.mp hl).resolve_right (sub_pos.mpr rise).ne', printed] at dual
  norm_num [virtual, successor, value, tailMass, sum_filter, Fin.sum_univ_four, f] at dual

-- Pages 136–137 fix the pool at 3 and impose the budget as an equality,
-- so its multiplier is unrestricted.  Write w for the pool's virtual
-- value, c and d for the two remaining supply multipliers.  The first
-- supply bound and both monotonicity inequalities are slack at q.
def PooledDual (w η c d : ℝ) : Prop :=
  0 ≤ c ∧ 0 ≤ d ∧ f 0 * virtual f value 0 ≤ -η ∧
  -η + f 1 * c = f 1 * virtual f value 1 ∧
  value (2 : T) * η + survival f 2 * (c + d) = survival f 2 * w ∧
  budget * η + (1 - (1 - survival f 1)^2)/2 * c + (1 - (1 - survival f 2)^2)/2 * d =
    f 0 * q 0 * virtual f value 0 + f 1 * q 1 * virtual f value 1 + survival f 2 * q 2 * w

/-- For two bidders drawing values 1 through 4 with probabilities 9, 5, 4 and 2 divided by 20
and budget 79/40, fixing the pool at 3 with either its original or recomputed virtual value gives
an interval of matching dual solutions with zero monotonicity multipliers and a strictly positive
pool supply multiplier, contrary to (6.25). -/
theorem pooled_iff (w η c d : ℝ) (hw : w = virtual f value 2 ∨ w = value (2 : T)) :
    PooledDual w η c d ↔ -1/5 ≤ η ∧ η ≤ 1/10 ∧
      c = 4/5 + 4*η ∧ d = w - 4/5 - 14*η ∧ 3/10 ≤ d := by
  have lower : 5/2 ≤ w := by
    rcases hw with rfl | rfl <;>
      norm_num [virtual, successor, value, tailMass, sum_filter, Fin.sum_univ_four, f]
  norm_num [PooledDual, budget, q, virtual, successor, value, survival, tail, tailMass,
    sum_filter, Fin.sum_univ_four, f]
  constructor
  · rintro ⟨_, _, first, second, third, _⟩
    repeat' apply And.intro
    all_goals linarith
  · rintro ⟨lo, hi, h₂, h₃, pos⟩
    repeat' apply And.intro
    all_goals linarith

/-- With two bidders drawing values 1 through 4 with probabilities 9, 5, 4 and 2 divided by 20
and budget 79/40, (6.28) at 3 identifies the last excluded value 1 while applying it at 4 instead
gives a supporting rate and the first winner 2 but misses the start of the pool at 3. -/
theorem other_conventions :
    IsLeast {t | 0 ≤ corrected f value (tieRate f value 1) t} 0 ∧
    (∀ t, q t = 0 ↔ t ≤ 0) ∧ q 0 < efficient 2 f 0 ∧
    tieRate f value 2 = 1/30 ∧ Support 2 f value budget (tieRate f value 2) q ∧
    IsLeast {t | 0 ≤ corrected f value (tieRate f value 2) t} 1 ∧
    price value q 3 = budget ∧ ¬ IsLeast {t | price value q t = budget} 3 ∧
    efficient 2 f 2 < q 2 := by
  have rate : tieRate f value 2 = 1/30 := by
    norm_num [tieRate, successor, value, survival, tail, sum_filter, Fin.sum_univ_four,
      Fin.le_def, f]
  refine ⟨⟨?_, fun _ _ => Fin.zero_le _⟩, ?_, ?_, rate, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · change 0 ≤ corrected f value (tieRate f value 1) 0
    rw [wrong_sign]
    norm_num
  · intro t
    fin_cases t <;> norm_num [q, Fin.le_def]
  · norm_num [efficient, survival, tail, tailMass, sum_filter, Fin.sum_univ_four, q, f]
  · rw [support_iff, rate]
    norm_num
  · norm_num [scores, rate]
  · intro t h
    fin_cases t <;> norm_num [scores, rate] at h <;> decide
  · rw [menu.1]
    rfl
  · exact fun h => (show (3 : T) ≠ 2 by decide) (h.unique menu.2.2.1)
  · norm_num [efficient, survival, tail, tailMass, sum_filter, Fin.sum_univ_four, q, f]

/-- With two bidders drawing values 1 through 4 with probabilities 9, 5, 4 and 2 divided by 20
and budget 79/40, the multiplier 1/20 certifies the optimum with reserve 2, pool starting at 3
and scores −1/9, 1, 5/2 and 5/2. -/
theorem repaired :
    Cutoffs 2 f value budget (1/20) 1 2 2 q ∧
    score f value (1/20) 2 = ![-1/9, 1, 5/2, 5/2] := by
  have pool : poolScore f value (1/20) = ![19/20, 20/11, 5/2, 2] := by
    funext t
    fin_cases t <;>
      norm_num [poolScore, net, survival, tail, sum_filter, Fin.sum_univ_four, Fin.le_def,
        value, f]
  have peak : Peak f value (1/20) 2 := by
    constructor
    · intro t
      fin_cases t <;> norm_num [pool]
    · intro t lt
      fin_cases t <;> norm_num [Fin.lt_def] at lt <;> norm_num [pool]
  have sup := (support_iff (1/20)).mpr (by norm_num)
  obtain ⟨hf, total, dec, _, reg⟩ := regular
  have strict := corrected_strict hf dec.antitone sup.nonneg reg
  have cert := sup.certificate (by decide) hf total values_step strict.monotone peak
  obtain ⟨r, s, h⟩ := cert.cutoffs (by decide) hf total values_strict values_positive
    values_step strict
  have hr : r = 1 := by
    have lo := h.reserve 0
    have hi := h.reserve 1
    fin_cases r <;> norm_num [scores, Fin.le_def] at lo <;>
      norm_num [scores, Fin.le_def] at hi
    decide
  have hs : s = 2 := by
    rcases h.start with e | ⟨lt, _, jump, _⟩
    · exact e
    · fin_cases s <;> norm_num [Fin.lt_def] at lt
      norm_num [q] at jump
  subst r s
  refine ⟨h, ?_⟩
  funext t
  fin_cases t <;> norm_num [score, scores, pool, Fin.lt_def]

end
end Vohra.CutoffReading
