module

public import Vohra.FullRationing.Profiles

@[expose] public section

/-! Example 10, pages 65–66. The dictator receives its report and the
others divide the remainder equally, regardless of their own reports. -/

namespace Vohra.FullRationing
open IC Function Finset Network
open IC.Rationing (D)
open Efficiency (Independent)
attribute [local instance] Network.complete
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def dictatorial (d : I) (r : Profile I) (i : I) : ℝ :=
  if i = d then (r d).val else (1 - (r d).val) / (Fintype.card I - 1 : ℝ)

/-- With positive demands at most one, equal division of the remainder
uses the full unit if there is another retailer and only the report otherwise. -/
theorem dictatorial_sum (d : I) (r : Profile I) :
    ∑ i, dictatorial d r i = if 1 < Fintype.card I then 1 else (r d).val := by
  have hc : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨d⟩
  have rest : ∑ i ∈ univ.erase d, dictatorial d r i =
      ∑ _i ∈ univ.erase d, (1 - (r d).val) / (Fintype.card I - 1 : ℝ) :=
    sum_congr rfl fun _ hi => ite_eq_right (mem_erase.mp hi).1
  rw [← add_sum_erase _ _ (mem_univ d), rest, sum_const, nsmul_eq_mul,
    card_erase_of_mem (mem_univ d), card_univ, Nat.cast_sub hc, Nat.cast_one]
  rw [dictatorial, ite_eq_left rfl]
  split
  · rename_i h
    have pos : (1 : ℝ) < Fintype.card I := by exact_mod_cast h
    rw [mul_div_cancel₀ _ (sub_pos.mpr pos).ne']
    ring
  · rename_i h
    simp [le_antisymm (not_lt.mp h) hc]

/-- For finitely many retailers reporting demands in (0,1], giving a designated retailer its
report and dividing the remainder of one unit equally among the others, if any, gives each a
quantity in [0,1] and uses at most one unit. -/
theorem dictatorial_feasible (d : I) : Feasible (dictatorial d) := by
  apply feasible_of_sum
  · intro r i
    have hc : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨d⟩
    unfold dictatorial
    split
    · exact (r d).property.1.le
    · exact div_nonneg (sub_nonneg.mpr (r d).property.2) (sub_nonneg.mpr (by exact_mod_cast hc))
  · intro r
    rw [dictatorial_sum]
    split
    · exact le_rfl
    · exact (r d).property.2

/-- For finitely many retailers reporting demands in (0,1], a retailer changing only its own
report receives that new amount if designated and otherwise keeps its equal share of the unit
left after the designated retailer receives its report. -/
theorem dictatorial_own (d i : I) (r : Profile I) (t : D) :
    own (dictatorial d) i r t =
      if i = d then t.val else (1 - (r d).val) / (Fintype.card I - 1 : ℝ) := by
  by_cases e : i = d
  · subst i
    simp [own, dictatorial]
  · simp [own, dictatorial, e, update_of_ne (Ne.symm e)]

def refund (d i : I) (r : Profile I) : ℝ := if i = d then (r d).val - 1 else 0

/-- For finitely many retailers reporting demands in (0,1], refunding only the designated
retailer one minus its report makes the total signed charge equal to that report minus one. -/
theorem refund_total (d : I) (r : Profile I) : ∑ i, refund d i r = (r d).val - 1 := by
  simp [refund]

/-- For finitely many retailers with private demands in (0,1] minimizing unmet demand plus charge,
if the dictator gets its report and the others split the remainder of one unit equally, both zero
charges and refunding only the dictator one minus its report make honesty a dominant strategy. -/
theorem dictatorial_dsic (d : I) :
    DSIC values (dictatorial d) 0 ∧ DSIC values (dictatorial d) (refund d) := by
  have h (i : I) (r : Profile I) :
      Honest (table Rationing.value (own (dictatorial d) i r)) (fun _ => 0) ∧
      Honest (table Rationing.value (own (dictatorial d) i r))
        (fun t => refund d i (update r i t)) := by
    by_cases e : i = d
    · subst i
      have eq : own (dictatorial d) d r = fun t => t.val := by
        funext t
        simp [dictatorial_own]
      rw [eq]
      exact ⟨Rationing.exact_demand.1, by simpa [refund] using Rationing.exact_demand.2.1⟩
    · simp [Honest, table, dictatorial_own, refund, e]
  exact ⟨fun i r => (h i r).1, fun i r => (h i r).2⟩

/-- Under Example 10, any charges independent of each retailer's own report
can be added to either schedule without affecting dominant strategies. -/
theorem dictatorial_shifts (d : I) {C : Charges I} (hc : Independent C) :
    DSIC values (dictatorial d) C ∧ DSIC values (dictatorial d) (refund d + C) := by
  obtain ⟨free, paid⟩ := dictatorial_dsic d
  exact ⟨by simpa using add_independent free hc, add_independent paid hc⟩

omit [Fintype I] in
/-- When retailers can report any demand in (0,1], refunding only the designated retailer one
minus its report makes that retailer’s charge vary with its own report. -/
theorem refund_varies (d : I) : ¬Independent (refund d) := by
  intro hi
  have h := hi d (fun _ => unitDemand) ⟨1/2, by norm_num⟩
  norm_num [refund, unitDemand] at h

/-- For finitely many retailers with demands in (0,1] minimizing unmet demand plus charge,
giving a designated retailer its report and splitting the rest of one unit equally among any
others admits two truthful schedules whose difference depends on a retailer’s own report. -/
theorem dictatorial_not_unique (d : I) : ¬UniquePrices (dictatorial d) := by
  intro h
  obtain ⟨free, paid⟩ := dictatorial_dsic d
  obtain ⟨C, hc, e⟩ := h _ _ paid free
  exact refund_varies d (by rwa [e, zero_add])

/-- For a finite group of at least two retailers with private demands in (0,1] minimizing unmet
demand plus charge, giving the dictator its report and dividing the rest of one unit equally makes
both zero charges and a refund to the dictator of one minus its report truthful, so price
differences are not unique (Example 10). -/
theorem example10 (d : I) (hn : 1 < Fintype.card I) :
    Feasible (dictatorial d) ∧ (∀ r, ∑ i, dictatorial d r i = 1) ∧
    DSIC values (dictatorial d) 0 ∧ DSIC values (dictatorial d) (refund d) ∧
    ¬UniquePrices (dictatorial d) :=
  ⟨dictatorial_feasible d, fun r => (dictatorial_sum d r).trans (ite_eq_left hn),
    (dictatorial_dsic d).1, (dictatorial_dsic d).2, dictatorial_not_unique d⟩

/-- For finitely many retailers with demands in (0,1], when the designated retailer gets its
report and the others split the rest of one unit equally, reporting s instead of true demand
t at fixed other reports increases unmet demand by max(0,t − s) for the designated retailer
and zero for anyone else. -/
theorem dictatorial_arc (d i : I) (r : Profile I) (s t : D) :
    arc (slice values (dictatorial d) i r) s t = if i = d then max 0 (t.val - s.val) else 0 := by
  change arc (table Rationing.value (own (dictatorial d) i r)) s t = _
  rw [arc, table, table, dictatorial_own, dictatorial_own]
  split <;> simp [Rationing.value]
  rcases le_total s.val t.val with le | le
  · rw [min_eq_right (sub_nonpos.mpr le), neg_sub, max_eq_right (sub_nonneg.mpr le)]
  · rw [min_eq_left (sub_nonneg.mpr le), neg_zero, max_eq_left (sub_nonpos.mpr le)]

/-- For finitely many retailers with private demands in (0,1] minimizing unmet demand plus charge,
if the dictator gets its report and the others split the rest of one unit equally, honesty is
dominant exactly when the dictator’s charge never falls or rises faster than its own report at
fixed other reports and everyone else’s charge ignores their own report. -/
theorem dictatorial_charges_iff (d : I) (P : Charges I) :
    DSIC values (dictatorial d) P ↔ ∀ i r (s t : D), s ≤ t →
      P i (update r i t) - P i (update r i s) ∈
        Set.Icc (0 : ℝ) (if i = d then t.val - s.val else 0) := by
  constructor
  · intro hp i r s t le
    change s.val ≤ t.val at le
    have h := honest_iff.mp (hp i r)
    have up := h (i := s) (j := t) ()
    have down := h (i := t) (j := s) ()
    rw [dictatorial_arc, max_eq_right (sub_nonneg.mpr le)] at up
    rw [dictatorial_arc, max_eq_left (sub_nonpos.mpr le), ite_self] at down
    exact ⟨sub_nonneg.mpr (sub_nonpos.mp down), up⟩
  · intro h i r
    apply honest_iff.mpr
    intro s t _
    rw [dictatorial_arc]
    rcases le_total s.val t.val with le | le
    · rw [max_eq_right (sub_nonneg.mpr le)]
      exact (h i r s t le).2
    · rw [max_eq_left (sub_nonpos.mpr le), ite_self]
      exact sub_nonpos.mpr (sub_nonneg.mp (h i r t s le).1)

/-- For finitely many retailers with private demands in (0,1] losing one per unmet unit, if the
dictator gets its report and the others split the remaining supply equally, the direct step
between two own reports with other reports fixed minimizes total loss, costing the positive part
of the increase for the dictator and zero for everyone else. -/
theorem dictatorial_shortest (d i : I) (r : Profile I) (s t : D) :
    IsLeast (lengths (arc (slice values (dictatorial d) i r)) s t)
      (if i = d then max 0 (t.val - s.val) else 0) := by
  refine ⟨⟨.cons .nil (), by simp [dictatorial_arc]⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨free, paid⟩ := dictatorial_dsic d
  have nn := (honest_iff.mp (free i r)).bound p
  simp only [Pi.zero_apply, sub_self] at nn
  split
  · rename_i e
    subst i
    have diff := (honest_iff.mp (paid d r)).bound p
    simpa [refund] using max_le nn diff
  · exact nn

/-- For finitely many retailers with demands in (0,1], if a designated retailer gets its
report and the others split the remainder equally, the shortest distance from s to t based
on increases in unmet demand at fixed other reports is max(0,t − s) for the designated
retailer and zero for the others. -/
theorem dictatorial_dist (d i : I) (r : Profile I) (s t : D) :
    Network.dist (arc (slice values (dictatorial d) i r)) s t =
      if i = d then max 0 (t.val - s.val) else 0 :=
  (dictatorial_shortest d i r s t).csInf_eq

/-- With other reports fixed, a dictator receiving its reported private demand in (0,1] and losing
one per unmet unit has a shortest walk costing the increase from a lower demand to a higher one
and zero on the return (Example 10). -/
theorem dictator_round_trip (d : I) (r : Profile I) (s t : D) (h : s < t) :
    let w := arc (slice values (dictatorial d) d r)
    Network.dist w s t = t.val - s.val ∧ Network.dist w t s = 0 ∧
    0 < Network.dist w s t + Network.dist w t s := by
  have lt : s.val < t.val := h
  simp [dictatorial_dist, max_eq_right (sub_nonneg.mpr lt.le),
    max_eq_left (sub_nonpos.mpr lt.le), lt]

/-- For finitely many retailers with private demands in (0,1] minimizing unmet demand plus charge,
when the dictator gets its report and the others split the rest of one unit equally, truthful
charges at fixed other reports are unique up to a constant exactly for the retailers other than
the dictator (Example 10). -/
theorem dictatorial_revenue_iff (d i : I) (r : Profile I) :
    RevenueEquivalent (slice values (dictatorial d) i r) ↔ i ≠ d := by
  rw [revenue_types ⟨_, (dictatorial_dsic d).1 i r⟩]
  constructor
  · intro zero e
    subst i
    let s : D := ⟨1/2, by norm_num⟩
    have h : s < unitDemand := by show (1 : ℝ) / 2 < 1; norm_num
    exact (dictator_round_trip d r s unitDemand h).2.2.ne' (zero s unitDemand)
  · intro ne s t
    simp [dictatorial_dist, ne]

end
end Vohra.FullRationing
