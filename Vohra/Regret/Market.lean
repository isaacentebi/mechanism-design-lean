module

public import Vohra.Profiles.All
public import Vohra.Regret.Optimum

@[expose] public section

/-! Chapters 3–4. A single bound on the gains from unilateral deviations
must work for every bidder and every combination of opposing reports.
For a fixed bidder and opponents, changing the bidder’s own report only
selects a different entry in the same charge schedule. -/

namespace Vohra.Regret.Full
open Profiles Function
variable {m n k : ℕ} (M : Market m n k)

/-- Every bidder, at any fixed opposing reports, gains at most e by submitting
any other report in place of their true type under the given real charges. -/
def Within (e : ℝ) (p : Fin m → Profile m n → ℝ) : Prop :=
  ∀ i r, Bound (M.input i r) e (fun s => p i (update r i s))

/-- Only one own report is needed to price a fixed set of opposing reports. -/
def scan (a : ℚ) (u : Fin m × Profile m n) : ℚ :=
  if (u.2 u.1).val = 0 then max a (compute (M.input u.1 u.2)).limit else a

/-- Take the maximum of zero and the least achievable bound for every bidder
and every combination of opposing reports. -/
def limit : ℚ := (Profiles.cases m n).foldl (scan M) 0

/-- Use the same tolerance for every bidder at every profile. -/
def pay (e : ℚ) : Charges m n :=
  fun i r => Regret.schedule (M.input i r) e (r i)

/-- On a finite rational private-value table listing every report profile, the
computed market limit is at most a real number e exactly when e is nonnegative
and bounds each bidder’s computed limit at every fixed set of opposing reports. -/
theorem limit_le (e : ℝ) :
    (limit M : ℝ) ≤ e ↔ 0 ≤ e ∧ ∀ i r, ((compute (M.input i r)).limit : ℝ) ≤ e := by
  have fold (l : List (Fin m × Profile m n)) (a : ℚ) :
      ((l.foldl (scan M) a : ℚ) : ℝ) ≤ e ↔ (a : ℝ) ≤ e ∧
        ∀ u ∈ l, (u.2 u.1).val = 0 → ((compute (M.input u.1 u.2)).limit : ℝ) ≤ e := by
    induction l generalizing a with
    | nil => simp
    | cons u l ih =>
      by_cases h : (u.2 u.1).val = 0 <;>
        simp [ih, scan, h, Rat.cast_max, max_le_iff, and_assoc]
  rw [limit, fold, Rat.cast_zero]
  apply and_congr_right
  intro _
  constructor
  · intro h i r
    let z : Fin n := ⟨0, Nat.zero_lt_of_lt (r i).isLt⟩
    have hs := h (i, update r i z) (mem_cases _ _) (by simp [z])
    simpa only [Market.input_update] using hs
  rintro h ⟨i,r⟩ _ _
  exact h i r

/-- The computed maximum gain for a complete finite rational market is
nonnegative, including when there are no bidders or no types. -/
theorem limit_nonneg : 0 ≤ limit M :=
  Rat.cast_nonneg.mp (((limit_le M (limit M)).mp le_rfl).1)

/-- For a fixed allocation on a complete finite rational private-value table,
at any rational tolerance at least the computed limit, these charges are greatest
at every bidder and profile among real charges and subsidies keeping truthful
value minus charge nonnegative and every unilateral gain within the tolerance. -/
theorem pay_greatest {e : ℚ} (he : limit M ≤ e) :
    IsGreatest {p | Within M e p ∧ Participates M p} (realCharges (pay M e)) := by
  have h := ((limit_le M e).mp (Rat.cast_le.mpr he)).2
  have best (i : Fin m) (r : Profile m n) :=
    Regret.schedule_greatest (M.input i r) (Rat.cast_le.mp (h i r))
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i r
    simpa only [realCharges, pay, Market.input_update, update_self] using (best i r).1.1
  · intro i r
    have hp := (best i r).1.2 (r i)
    rw [M.real_input] at hp
    simpa only [IC.slice, IC.table, update_eq_self, realCharges, pay] using hp
  rintro p ⟨hp,hv⟩ i r
  have le := (best i r).2 ⟨hp i r, PriceSearch.voluntary_slice hv i r⟩ (r i)
  rw [update_eq_self] at le
  exact le

/-- For a fixed allocation on all profiles of a finite rational private-value
market, the returned charges are greatest at every bidder and profile among all
real schedules attaining the least nonnegative bound on unilateral gains and
giving each truthful bidder nonnegative value minus charge. -/
theorem optimal :
    IsGreatest {p | Within M (limit M) p ∧ Participates M p}
      (realCharges (pay M (limit M))) :=
  pay_greatest M le_rfl

/-- On a complete finite rational private-value table with fixed allocation
and payoff equal to value minus charge, the computed limit is the least
nonnegative upper bound on all unilateral reporting gains achievable with
arbitrary real charges and subsidies, even without requiring participation. -/
theorem limit_iff (e : ℝ) :
    (limit M : ℝ) ≤ e ↔ 0 ≤ e ∧ ∃ p, Within M e p := by
  constructor
  · intro he
    exact ⟨((limit_le M e).mp he).1, realCharges (pay M (limit M)),
      fun i r t s => ((optimal M).1.1 i r t s).trans he⟩
  rintro ⟨he,p,hp⟩
  exact (limit_le M e).mpr ⟨he, fun i r =>
    (Regret.limit_iff (M.input i r) e).mpr ⟨he,_,hp i r⟩⟩

/-- At fixed rational charges on a complete finite rational private-value table, a real
bound on unilateral gains holds exactly when every report checked at every profile
raises the bidder’s value minus charge by at most that amount. -/
theorem within_charges_iff (e : ℝ) (p : Charges m n) :
    Within M e (realCharges p) ↔
      ∀ i r s, ((payoff M p i r s - payoff M p i r (r i) : ℚ) : ℝ) ≤ e := by
  constructor
  · intro h i r s
    simpa only [IC.gain, Checker.realTable, Market.input, IC.table, realCharges, payoff,
      Rat.cast_sub] using h i r (r i) s
  intro h i r t s
  simpa only [IC.gain, Checker.realTable, Market.input, IC.table, realCharges, payoff,
    Rat.cast_sub, update_self, update_idem] using h i (update r i t) s

/-- At fixed real charges on a complete finite rational private-value table,
no unilateral change raises value minus charge exactly when truthful reporting
is weakly dominant for each bidder. -/
theorem within_zero_iff (p : Fin m → Profile m n → ℝ) :
    Within M 0 p ↔ IC.DSIC M.realValue M.give p := by
  simp only [Within, Bound, IC.gain, Market.real_input, sub_nonpos, IC.DSIC, IC.Honest]

/-- On a complete finite rational private-value table with payoff equal to
value minus charge, the computed limit is zero exactly when some real charges
and subsidies make truth weakly dominant for the given allocation. -/
theorem zero_iff :
    limit M = 0 ↔ ∃ p, IC.DSIC M.realValue M.give p := by
  rw [le_antisymm_iff, and_iff_left (limit_nonneg M), ← Rat.cast_le (K := ℝ),
    Rat.cast_zero, limit_iff, and_iff_right le_rfl]
  simp only [within_zero_iff]

/-- For a fixed allocation on a complete finite rational private-value table,
the computed limit is zero exactly when the cycle scan finds no obstruction
for any bidder at any fixed combination of opposing reports. -/
theorem zero_iff_obstruction : limit M = 0 ↔ obstruction M = none :=
  (zero_iff M).trans obstruction_none_iff_dsic.symm

/-- If a complete finite rational market has no bidders or no types, its computed
bound on unilateral gains is zero. -/
theorem limit_of_empty (h : m = 0 ∨ n = 0) : limit M = 0 := by
  refine (zero_iff M).mpr ⟨fun _ _ => 0, ?_⟩
  intro i r
  rcases h with hm | hn
  · subst m
    exact Fin.elim0 i
  subst n
  exact Fin.elim0 (r i)

/-- If a complete finite rational private-value table passes the cycle scan,
zero tolerance returns exactly the highest charges that make truth weakly
dominant and each bidder’s truthful value minus charge nonnegative. -/
theorem pay_zero (h : obstruction M = none) : pay M 0 = highest M := by
  have hp := pay_greatest M ((zero_iff_obstruction M).mpr h).le
  simp only [Rat.cast_zero, within_zero_iff] at hp
  have he := hp.unique (highest_greatest h)
  funext i r
  simpa only [realCharges, Rat.cast_inj] using congrFun (congrFun he i) r

end Vohra.Regret.Full
