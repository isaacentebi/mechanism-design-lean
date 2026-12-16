module

public import Vohra.ProfilePrices.Payments

@[expose] public section

/-! A failed full scan supplies one fixed-opponent cycle. Its total gain
is independent of the chosen charge schedule, since each charge occurs
once with each sign for every visit to its vertex. -/

namespace Vohra.Profiles
open Function
attribute [local instance] Network.complete
variable {m n k : ℕ} {M : Market m n k} {i : Fin m} {r : Profile m n}
  {a : Fin n} {moves : List (Floyd.Move n)} {w : ℚ}

/-- A finite market's returned obstruction is exactly the original checker's cycle at the listed bidder and opponents. -/
theorem obstruction_some (h : obstruction M = some (i,r,a,moves,w)) :
    Checker.solve (M.input i r) = .cycle a moves w :=
  (obstruction_start h).2

/-- Every obstruction for a finite rational market satisfies the single-bidder checker's full certificate at the indicated opponents' reports. -/
theorem obstruction_correct (h : obstruction M = some (i,r,a,moves,w)) :
    Checker.Correct (M.input i r) (.cycle a moves w) := by
  have hc := Checker.solve_correct (M.input i r)
  rw [obstruction_some h] at hc
  exact hc

/-- For a fixed allocation on all combinations of a shared finite report set, with finitely many
bidders and rational private values, every cycle returned by the scan is a closed sequence of
reports with strictly negative total cost for the named bidder at the stated opposing reports. -/
theorem obstruction_cycle (h : obstruction M = some (i,r,a,moves,w)) :
    w < 0 ∧ ∃ c : Network.Route a a, Floyd.reports c = moves ∧
      Network.cost (IC.arc (IC.slice M.realValue M.give i r)) c = (w : ℝ) :=
  ⟨(obstruction_correct h).2.1,(obstruction_correct h).1⟩

/-- For a fixed allocation on all combinations of a shared finite report set, with finitely many
bidders, rational private values and payoff equal to value minus charge, a cycle returned by the
scan rules out any real charges or subsidies making honesty weakly dominant. -/
theorem obstruction_impossible (h : obstruction M = some (i,r,a,moves,w)) :
    ¬ ∃ q, IC.DSIC M.realValue M.give q := by
  rw [← obstruction_none_iff_dsic,h]
  exact nofun

/-- For any real profile charges on a finite rational market, the sum of the gains from the listed deviations in a returned obstruction equals the negative of its weight. -/
theorem obstruction_gain (h : obstruction M = some (i,r,a,moves,w))
    (q : Fin m → Profile m n → ℝ) :
    (moves.map fun b => IC.gain (IC.slice M.realValue M.give i r)
      (fun t => q i (update r i t)) b.1 b.2).sum = -(w : ℝ) :=
  (obstruction_correct h).2.2.2.1 _

/-- For a fixed allocation on all combinations of a shared finite report set, with finitely many
bidders, rational private values and payoff equal to value minus charge, under any real charges
or subsidies a cycle returned by the scan contains a strictly profitable lie for the named
bidder with the other reports fixed. -/
theorem obstruction_lie (h : obstruction M = some (i,r,a,moves,w))
    (q : Fin m → Profile m n → ℝ) :
    ∃ b ∈ moves, M.realValue i b.1 (M.give (update r i b.1)) - q i (update r i b.1) <
      M.realValue i b.1 (M.give (update r i b.2)) - q i (update r i b.2) := by
  by_contra! hq
  have hw : 0 < -(w : ℝ) := neg_pos.mpr (Rat.cast_lt_zero.mpr (obstruction_cycle h).1)
  apply (not_le_of_gt hw)
  rw [← obstruction_gain h q]
  refine le_trans (List.sum_le_length_nsmul _ 0 ?_) (by simp)
  intro x hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
  exact sub_nonpos.mpr (hq b hb)

/-- For a fixed allocation on all combinations of a shared finite report set, with finitely many
bidders and rational private values and charges, the checker finds a change on any returned
cycle that strictly increases the named bidder’s value minus charge with the other reports
fixed. -/
theorem obstruction_findLie (h : obstruction M = some (i,r,a,moves,w)) (p : Charges m n) :
    ∃ b, Checker.findLie (M.input i r) (schedule p i r) moves = some b ∧ b ∈ moves ∧
      M.value i b.1 (M.give (update r i b.1)) - p i (update r i b.1) <
      M.value i b.1 (M.give (update r i b.2)) - p i (update r i b.2) := by
  obtain ⟨b,hb,hm,hg⟩ := (obstruction_correct h).2.2.2.2 (schedule p i r)
  exact ⟨b,hb,hm,sub_pos.mp hg⟩

end Vohra.Profiles
