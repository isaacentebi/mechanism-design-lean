module

public import Vohra.CapacityCases.Receipts

@[expose] public section

/-! The two errors on pages 156–158 are separate. Stopping at zero
optimizes the printed objective. With cumulative joint masses that
objective still differs from revenue. -/

namespace Vohra.CapacityCases
open Capacity Finset
open Optimal (Rule)
noncomputable section

/-- For joint masses 1/8, 3/8, 1/4, 1/4 and any interim allocation, the
normalized revenue minus the printed expression equals each column's
quantity sum weighted by the mass outside that column, added across columns. -/
theorem discrepancy (A : Menu 1 1) :
    (∑ t, f t * tariff A t) - (∑ t, f t * w t * A t) =
       5/8 * (A (0,0) + A (1,0)) + 3/8 * (A (0,1) + A (1,1)) := by
  rw [revenue_identity (f := f) (F.pos false), conditional_table, printed_table]
  norm_num [sum4, f, four]
  ring

/-- For this four-type law, every nonzero nonnegative monotone interim
allocation bounded by capacity has truthful and voluntary charges violating
the proposed bound when capacity inflation is excluded. -/
theorem bound_failure {A : Menu 1 1} (ha : Bounded A) (hn : ∀ t, 0 ≤ A t)
    (hm : Monotone A) (ne : A ≠ 0) :
    Truthful A (tariff A) ∧ Voluntary A (tariff A) ∧
    ∑ t, f t * w t * A t < ∑ t, f t * tariff A t := by
  obtain ⟨ht, hv, _⟩ := tariff_implements ha hn hm
  refine ⟨ht, hv, sub_pos.mp ?_⟩
  rw [discrepancy]
  obtain ⟨⟨v,j⟩, h⟩ := Function.ne_iff.mp ne
  have pos := (hn (v,j)).lt_of_ne (Ne.symm h)
  fin_cases v <;> fin_cases j <;> norm_num at pos <;>
    linarith [hn (0,0), hn (0,1), hn (1,0), hn (1,1)]

/-- With two independent bidders drawn from the four-type law and either
one or two units, even payments optimal under the downward relaxation
for either printed rule earn less than the conditional-score optimum. -/
theorem printed_loses {Q c : ℝ} (hQ : Q = 1 ∨ Q = 2) (hc : c = -6 ∨ c = 0)
    (p : Rule Bool T) (h : Downward F (sale Q c) p) :
    F.expected p < receipts Q (-1) := by
  have hq : 0 ≤ Q := by rcases hQ with hQ | hQ <;> norm_num [hQ]
  apply lt_of_le_of_lt (maximal hq c p h)
  change receipts Q c < receipts Q (-1)
  rcases hQ with rfl | rfl <;> rcases hc with rfl | rfl <;>
    norm_num [one_receipts.1, one_receipts.2.1, one_receipts.2.2,
      two_receipts.1, two_receipts.2.1, two_receipts.2.2]

/-- With two independent bidders from the four-type law and supply one or
two, both the conditional optimum and the rule withholding at negative
printed scores violate the printed revenue bound even per bidder. -/
theorem per_bidder_failure {Q c : ℝ} (hQ : Q = 1 ∨ Q = 2) (hc : c = -1 ∨ c = 0)
    (i : Bool) :
    bound Q c i < ∑ t, f t * F.interim (charges (sale Q c)) i t := by
  have hq : 0 ≤ Q := by rcases hQ with hQ | hQ <;> norm_num [hQ]
  rw [per_bidder hq]
  obtain ⟨a, b, d, e⟩ := printed_amounts i
  rcases hQ with rfl | rfl <;> rcases hc with rfl | rfl <;>
    norm_num [a, b, d, e, one_receipts.2.1, one_receipts.2.2,
      two_receipts.2.1, two_receipts.2.2]

/-- For two independent risk-neutral bidders whose private (unit value, capacity) pairs (1, 1),
(1, 2), (2, 1) and (2, 2) have probabilities 1/8, 3/8, 1/4 and 1/4, with quasilinear payoffs up to
capacity, no overstating capacity, Bayesian truthfulness and interim participation at zero,
serving the distinct increasing printed scores highest first with equal shares for identical
reports misses the optimum of 101/64 for one divisible unit or 87/32 for two whether supply is
exhausted or negative scores are skipped, and each bidder’s expected envelope payment exceeds the
printed bound at both the true and printed optima (6.5.11 and 6.5.12). -/
theorem two_bidder_capacity {Q : ℝ} (hQ : Q = 1 ∨ Q = 2) :
    StrictMono w ∧ Function.Injective w ∧ Monotone (score f) ∧
    Optimum F Q (sale Q (-1)) (charges (sale Q (-1))) ∧
    (∀ x, Feasible Q x → F.weighted (fun _ => w) x ≤ F.weighted (fun _ => w) (sale Q 0)) ∧
    (∀ c p, (c = -6 ∨ c = 0) → BIC F (sale Q c) p → InterimIR F (sale Q c) p →
      F.expected p < receipts Q (-1)) ∧
    ∀ c, (c = -1 ∨ c = 0) → ∀ i,
      bound Q c i < ∑ t, f t * F.interim (charges (sale Q c)) i t := by
  have hq : 0 ≤ Q := by rcases hQ with hQ | hQ <;> norm_num [hQ]
  refine ⟨strict_printed, no_ties, conditional_mono, optimal_sale hq,
    fun _ => printed_best hq, ?_, fun _ hc => per_bidder_failure hQ hc⟩
  intro c p hc ht hr
  exact printed_loses hQ hc p (downward_of_bic (valid hq c).2.2.1 ht hr)

end
end Vohra.CapacityCases
