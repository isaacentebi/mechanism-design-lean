module

public import Vohra.Interpretation.Bills
public import Vohra.Interpretation.Fit
public import Vohra.Interpretation.Signal
public import Vohra.Interpretation.Scope

@[expose] public section

/-! What can one infer from a table of average charges? -/

namespace Vohra.Interpretation
open IC Correlated.Example13 Profiles
noncomputable section

namespace Signal

variable {S : Type} [Fintype S] (C : Signal S)

def joint (s : S) : T → ℝ := ![0, C.low s / 2, C.high s / 2]

/-- Every finite clue with the specified conditional probabilities gives nonnegative joint
probabilities and preserves Example 13's rival distribution when the clue is ignored. -/
theorem marginal : (∀ s t, 0 ≤ C.joint s t) ∧ (fun t => ∑ s, C.joint s t) = law := by
  constructor
  · intro s t
    fin_cases t <;> norm_num [joint]
    · exact div_nonneg (C.low_nonneg s) (by norm_num)
    · exact div_nonneg (C.high_nonneg s) (by norm_num)
  · funext t
    fin_cases t <;> norm_num [joint, law, ← Finset.sum_div, C.low_sum, C.high_sum]

/-- Under Example 13's joint distribution with a finite clue, the gain computed from the
conditional probabilities for each clue equals the change in overall expected payoff for
every true type, shift and clue-dependent bidding strategy. -/
theorem comparison (d : ℝ) (t : T) (policy : S → T) :
    C.advantage d t policy = Information.gain C.joint (net d) t policy := by
  simp [advantage, part, Information.gain, Information.contribution, joint, Fin.sum_univ_three]

/-- With equally likely rival bids and a shift from zero to one half in Example 13,
every fixed report ties or loses to honesty, but some clue-dependent report is strictly
better exactly when the shift is positive and the clue distributions differ. -/
theorem information_matters {d : ℝ} (hd : d ∈ Set.Icc (0:ℝ) (1/2)) :
    (∀ t r, C.advantage d t (fun _ => r) ≤ 0) ∧
    ((∃ t act, 0 < C.advantage d t act) ↔ 0 < d ∧ C.low ≠ C.high) := by
  constructor
  · simp_rw [comparison]
    have h := (average_suffices (averages d)).1
    rw [← C.marginal.2] at h
    exact (Information.ignore_clue C.joint gross (shifted d)).mp h
  · have h := not_congr (C.no_gain_iff d hd)
    simp only [not_forall, not_le, not_or] at h
    exact h.trans <| and_congr
      (show d ≠ 0 ↔ 0 < d from ⟨fun h => lt_of_le_of_ne hd.1 (Ne.symm h), ne_of_gt⟩) Iff.rfl

end Signal

/-- Even with Example 13's allocation, free exit and nonnegative truthful payoffs against
either positive rival bid, no test of average bills under the fair prior alone can decide
whether honesty maximizes payoff against each of those bids. -/
theorem averages_miss_lie :
    ¬ ∃ test : (T → ℝ) → Prop, ∀ P : T → T → ℝ, (∀ s, P 0 s = 0) →
      safe P → (test (expectedPay law P) ↔ honest P) := by
  rintro ⟨test,h⟩
  have free (d : ℝ) (s : T) : shifted d 0 s = 0 := by
    fin_cases s <;> norm_num [shifted, charge]
  have ok (d : ℝ) (hd : d ∈ Set.Icc (0:ℝ) (1/2)) :
      test price ↔ honest (shifted d) := by
    rw [← averages d]
    exact h _ (free d) (fun s _ => every_state_ir hd s)
  have accepts := (ok 0 (by norm_num [Set.mem_Icc])).mpr
    (fun s _ => (all_reports_iff 0).mpr rfl s)
  have fail := (ok (1/4) (by norm_num [Set.mem_Icc])).mp accepts 1 (by decide) 2 1
  have le : net (1/4) 2 1 1 ≤ net (1/4) 2 2 1 := fail
  linarith [(switch (1/4)).1]

/-- With Example 13's allocation and free exit, no test of average bills under the fair
prior alone can decide whether every truthful payoff is nonnegative against each positive
rival bid. -/
theorem averages_miss_exit :
    ¬ ∃ test : (T → ℝ) → Prop, ∀ P : T → T → ℝ, (∀ s, P 0 s = 0) →
      (test (expectedPay law P) ↔ safe P) := by
  rintro ⟨test,h⟩
  have b := h charge (by intro s; fin_cases s <;> norm_num [charge])
  have f := h (fun r _ => price r) (fun _ => truthful.2.2)
  rw [implementation.2.1] at b
  rw [flat_averages] at f
  have le : 0 ≤ gross 1 1 2 - price 1 :=
    (f.mp (b.mpr (fun s _ => implementation.2.2.2.2 s))) 2 (by decide) 1
  linarith [flat_charge_fails.1]

/-- In the shifted file at bids one and two, a bidder worth two can still profit by
bidding one if both available payoffs are accurate to strictly less than one eighth, and
allowing one eighth of error in each can turn the gain into a tie. -/
theorem quarter_margin :
    let honestPay : ℝ := payoff InformationTables.market InformationTables.shifted 1 ![1,2] 2
    let liePay : ℝ := payoff InformationTables.market InformationTables.shifted 1 ![1,2] 1
    (∀ u v : ℝ, |u - honestPay| < 1/8 → |v - liePay| < 1/8 → u < v) ∧
    (∃ w : ℝ, |w - honestPay| ≤ 1/8 ∧ |w - liePay| ≤ 1/8) := by
  dsimp only
  rw [InformationTables.shifted_checks.2.1, InformationTables.shifted_checks.2.2.1]
  constructor
  · intro u v hu hv
    norm_num at hu hv
    linarith [abs_lt.mp hu, abs_lt.mp hv]
  · exact ⟨3/8, by norm_num⟩

end
end Vohra.Interpretation
