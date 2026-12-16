module

public import Vohra.Ascending.PrimalDual

@[expose] public section

/-! Pages 96–98. A coalition tight in the dual can be served in one
seller optimum. This identifies the marginal contribution that protects
an individual bidder against an excessive increase. -/

namespace Vohra.Ascending
open Finset Efficiency.Packages
noncomputable section

variable {I A B : Type} [Fintype I] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
  [DecidableEq I] {m : A → I → B} {e : B} {v p : I → B → ℝ} {a : A} {K S : Finset I}
  {i : I} {rule : Policy I B}

omit [DecidableEq I] in
/-- In a compatible seller optimum, exactly the satisfied buyers pay
all revenue, and that coalition attains its DP3 bound. -/
theorem Compatible.tight (hv : Normal e v) (hp : Normal e p) (h : Compatible m e v p a) :
    value m v (served m v p a) = revenue m p + ∑ j ∈ served m v p a, surplus v p j := by
  let T := served m v p a
  have eq : ∑ j ∈ T, p j (m a j) = revenue m p := by
    refine Eq.trans (sum_subset (subset_univ T) ?_) h.1
    intro j _ miss
    rw [(h.2 j).resolve_left miss, hp.empty]
  refine le_antisymm ((dual m hv hp).coalition _) (le_trans ?_ (assignment_le m v _ a))
  rw [← eq, ← sum_add_distrib]
  exact sum_le_sum fun j hj => by
    have d := mem_served.mp hj
    unfold Demands at d
    linarith

/-- At nonnegative normalized prices with all unwanted bundles free,
every coalition attaining its DP3 bound can be served simultaneously. -/
theorem serve_tight (env : Market m e v) (hp : Prices e v p)
    (eq : value m v S = revenue m p + ∑ i ∈ S, surplus v p i) : CanServe m e v p S := by
  obtain ⟨z, hz⟩ := attains m v S
  have d := dual m env.values hp.normal
  have cmp (i : I) (_ : i ∈ S) := d.cover i (m z i)
  have ps : ∑ i ∈ S, p i (m z i) ≤ sales m p z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => hp.normal.nonneg i _)
  have le := sales_le m p z
  have sum := sum_le_sum cmp
  rw [sum_add_distrib] at sum
  have best : Supplies m p z := le_antisymm le (by linarith)
  have tight : ∑ i ∈ S, v i (m z i) = ∑ i ∈ S, (p i (m z i) + surplus v p i) := by
    rw [sum_add_distrib]
    linarith
  obtain ⟨a, ha, sub⟩ := compatible_supply env.discard hp.normal hp.fresh best
  refine ⟨a, ha, fun i hi => sub (mem_served.mpr ?_)⟩
  unfold Demands
  linarith [(sum_eq_sum_iff_of_le cmp).mp tight i hi]

/-- Every bidder in a minimally undersupplied set has surplus strictly
above their marginal contribution to some smaller coalition. -/
theorem contribution_bound (env : Market m e v) (hp : Prices e v p)
    (h : MinimalShortage m e v p K) (hi : i ∈ K) :
    ∃ S : Finset I, i ∉ S ∧ value m v (insert i S) - value m v S < surplus v p i := by
  obtain ⟨a, ha, sub, miss⟩ := h.witness hi
  let T := served m v p a
  have kt : K ⊆ insert i T := by
    intro j hj
    by_cases same : j = i
    · exact mem_insert.mpr (.inl same)
    exact mem_insert.mpr (.inr (sub (mem_erase.mpr ⟨same, hj⟩)))
  have strict := ((dual m env.values hp.normal).coalition (insert i T)).lt_of_ne
    (fun eq => h.short ((serve_tight env hp eq).mono kt))
  rw [sum_insert miss] at strict
  refine ⟨T, miss, ?_⟩
  have eq : value m v T = revenue m p + ∑ j ∈ T, surplus v p j :=
    ha.tight env.values hp.normal
  linarith

omit [Fintype B] [Nonempty B] [Fintype A] [Nonempty A] in
theorem value_split (m : A → I → B) (v : I → B → ℝ) (i : I) (a : A) :
    ∑ j, v j (m a j) = v i (m a i) + ∑ j ∈ univ.erase i, v j (m a j) :=
  (add_sum_erase univ _ (mem_univ i)).symm

theorem initial_lower (m : A → I → B) (v : I → B → ℝ) (i : I) :
    marginal m v i ≤ surplus v 0 i := by
  obtain ⟨a, ha⟩ := attains m v univ
  unfold marginal
  rw [ha, value_split m v i]
  have best := net_le v 0 i (m a i)
  simp only [Pi.zero_apply, sub_zero] at best
  linarith [assignment_le m v (univ.erase i) a]

/-- The policy raises this bidder's prices only above their full-market
marginal product. -/
def Protected (m : A → I → B) (e : B) (v : I → B → ℝ) (rule : Policy I B) (i : I) :=
  ∀ p K, Prices e v p → MinimalShortage m e v p K → rule p K → i ∈ K →
    marginal m v i < surplus v p i

/-- Give bidder i priority by using an undersupplied set avoiding i
whenever at least one such minimal set exists. -/
def priority (m : A → I → B) (e : B) (v : I → B → ℝ) (i : I) : Policy I B :=
  fun p K => i ∈ K → ∀ L, MinimalShortage m e v p L → i ∈ L

/-- At every overdemanded price list, some minimal shortage complies
with the rule to avoid a fixed bidder whenever possible. -/
theorem priority_choice (m : A → I → B) (e : B) (v : I → B → ℝ) (i : I) :
    CanChoose m e v (priority m e v i) := by
  intro p _ h
  by_cases all : ∀ L, MinimalShortage m e v p L → i ∈ L
  · obtain ⟨K, hK⟩ := h.minimal
    exact ⟨K, hK, fun _ => all⟩
  push Not at all
  obtain ⟨K, hK, miss⟩ := all
  exact ⟨K, hK, fun hi => (miss hi).elim⟩

/-- In a finite bundle market allowing any buyer’s bundle to be discarded, with at least one
assignment, nonnegative integer values and personalized prices, the empty bundle free and worth
zero and undemanded bundles free, a buyer in every minimally undersupplied group has best net
payoff above their welfare contribution whenever such a group exists. -/
theorem priority_protects (env : Market m e v) (i : I) :
    Protected m e v (priority m e v i) i := by
  intro p K hp h rule hi
  have ok : CanServe m e v p ((active v p).erase i) := by
    by_contra no
    obtain ⟨L, sub, bad⟩ := exists_minimal (erase_subset _ _) no
    exact (mem_erase.mp (sub (rule hi L bad))).1 rfl
  obtain ⟨a, ha, sub⟩ := ok
  have od := h.overdemand (hp.compatible env.discard)
  have eq : served m v p a = univ.erase i := by
    ext j
    rw [mem_erase, and_iff_left (mem_univ j)]
    constructor
    · intro servedJ same
      subst j
      refine od.2 ⟨a, ha, fun j hj => ?_⟩
      by_cases ji : j = i
      · exact ji.symm ▸ servedJ
      exact sub (mem_erase.mpr ⟨ji, hj⟩)
    · intro ji
      by_cases act : j ∈ active v p
      · exact sub (mem_erase.mpr ⟨ji, act⟩)
      exact ha.inactive env.values hp.normal act
  have tight := ha.tight env.values hp.normal
  rw [eq] at tight
  have lt := od.strict env.values hp.normal
  rw [bound, ← add_sum_erase _ _ (mem_univ i)] at lt
  unfold marginal
  linarith

/-- A bidder's contribution on entry into any smaller coalition is at
least their contribution on entry into the full market. -/
def LastContribution (m : A → I → B) (v : I → B → ℝ) (i : I) :=
  ∀ S : Finset I, i ∉ S → marginal m v i ≤ value m v (insert i S) - value m v S

theorem contribution_protects (env : Market m e v) (low : LastContribution m v i)
    (rule : Policy I B) : Protected m e v rule i := by
  intro p K hp h _ hi
  obtain ⟨S, miss, strict⟩ := contribution_bound env hp h hi
  exact (low S miss).trans_lt strict

variable [DecidableEq B]

theorem Protected.lower (env : Market m e v) (guard : Protected m e v rule i)
    {n : ℕ} (path : Path m e v rule 0 n p) : marginal m v i ≤ surplus v p i := by
  induction path with
  | refl => exact initial_lower _ _ _
  | @step n q K path h sel ih =>
    have hp := path.prices env (initial _ _)
    rw [surplus_after env.integer hp.integer, buyerChange]
    split
    · rename_i hi
      have strict := guard q K hp h sel hi
      linarith [(env.integer.marginal m i).gap (env.integer.surplus hp.integer i) strict]
    simpa using ih

theorem Protected.payoff (env : Market m e v) (guard : Protected m e v rule i)
    (done : Finished m e v rule p a) : v i (m a i) - p i (m a i) = marginal m v i := by
  obtain ⟨n, path⟩ := done.1
  exact (show v i (m a i) - p i (m a i) = _ from done.2.2 i).trans
    (le_antisymm (optimal_upper env.values.nonneg (done.optimal env).2 i) (guard.lower env path))

/-- (Theorem 5.4.4) In a finite bundle market with at least one assignment, freedom to discard
any buyer’s bundle and nonnegative integer values (zero for nothing), unit raises from zero on
every demanded bundle of a minimally undersupplied group chosen to exclude a designated buyer
whenever possible give that buyer a payoff at clearing equal to the welfare lost by removing
them. -/
theorem priority_payoff (env : Market m e v)
    (done : Finished m e v (priority m e v i) p a) :
    v i (m a i) - p i (m a i) = marginal m v i :=
  (priority_protects env i).payoff env done

/-- In a finite bundle market with at least one assignment, freedom to discard any buyer’s
bundle and nonnegative integer values (zero for nothing), if each buyer adds least to welfare
when joining last, every run clearing after unit raises from zero on every demanded bundle of a
minimally undersupplied group charges each buyer the welfare their presence costs the others. -/
theorem vickrey (env : Market m e v) (low : ∀ i, LastContribution m v i)
    (done : Finished m e v rule p a) (i : I) :
    p i (m a i) = value m v (univ.erase i) - ∑ j ∈ univ.erase i, v j (m a j) := by
  have eq := (contribution_protects env (low i) rule).payoff env done
  rw [marginal, (done.optimal env).1, value_split m v i] at eq
  linarith

end
end Vohra.Ascending
