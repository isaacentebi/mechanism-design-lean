module

public import Vohra.Polymatroid.Decomposition

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border Optimal
noncomputable section

variable {I T J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {p : J → ℝ} {y : J → Rule I T} {a : T → ℝ}

/-- The corrected priority rule splits only a strictly positive highest priority and withholds the
object when none is positive. -/
theorem priority_share (a : T → ℝ) (r : I → T) (i : I) :
    sale I (priority a) r i =
      if 0 < a (r i) ∧ ∀ j, a (r j) ≤ a (r i) then
        (1 : ℝ) / (univ.filter fun j => a (r j) = a (r i)).card else 0 := by
  let z := priority a ∘ r
  have win (j : I) : j ∈ winners z ↔ 0 < a (r j) ∧ ∀ k, a (r k) ≤ a (r j) := by
    rw [mem_winners]
    by_cases h : 0 < a (r j)
    · have eq : z j = a (r j) := ite_eq_left h
      rw [eq, and_iff_right h.le, and_iff_right h]
      apply forall_congr'
      intro k
      simp only [z, Function.comp_apply, priority]
      split <;> constructor <;> intro <;> linarith
    · simp [z, priority, h]
  change share z i = _
  rw [share, if_congr (win i) rfl rfl]
  split
  · rename_i hi
    have e : winners z = univ.filter fun j => a (r j) = a (r i) := by
      ext j
      simp only [win, mem_filter, mem_univ, true_and]
      exact ⟨fun h => le_antisymm (hi.2 j) (h.2 i), fun h => h.symm ▸ hi⟩
    rw [e]
  · rfl

/-- An ex ante lottery over allocation rules, evaluated as each agent's probability of a win. -/
def mix (p : J → ℝ) (y : J → Rule I T) : Rule I T :=
  fun r i => ∑ j, p j * y j r i

omit [DecidableEq I] in
/-- For finitely many bidders, a finite mixture of feasible one-object rules with nonnegative
weights summing to one remains feasible at every report profile. -/
theorem mix_feasible (nn : ∀ j, 0 ≤ p j) (one : ∑ j, p j = 1)
    (hy : ∀ j, Feasible (y j)) : Feasible (mix p y) := by
  refine ⟨fun r i => sum_nonneg fun j _ => mul_nonneg (nn j) ((hy j).1 r i), ?_⟩
  intro r
  unfold mix
  rw [sum_comm]
  exact (sum_le_sum fun j _ => by
    rw [← mul_sum]
    exact mul_le_of_le_one_right (nn j) ((hy j).2 r)).trans_eq one

omit [Fintype I] [DecidableEq I] in
/-- Any finite linear combination of allocation rules invariant under relabeling bidders is itself
invariant under relabeling bidders. -/
theorem mix_anonymous (p : J → ℝ) (hy : ∀ j, Anonymous (y j)) :
    Anonymous (mix p y) := by
  intro e
  funext r i
  exact sum_congr rfl fun j _ => congrArg (p j * ·) (congrFun (congrFun (hy j e) r) i)

variable [Fintype T] {F : Prior I T} {f : T → ℝ}

/-- Under a finite independent prior with positive type probabilities, each bidder’s interim
allocation for a finite linear combination of rules is the same linear combination of the individual
interim allocations. -/
theorem mix_interim (F : Prior I T) (p : J → ℝ) (y : J → Rule I T) (i : I) :
    F.interim (mix p y) i = ∑ j, p j • F.interim (y j) i := by
  funext t
  simp [Prior.interim, offers, mix, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro r _
  exact mul_left_comm _ _ _

variable [LinearOrder T]

omit [Fintype I] [Fintype T] in
/-- A finite nonnegative linear combination of rules that are nondecreasing in each bidder’s own
ordered report with rival reports fixed preserves that property. -/
theorem mix_monotone (nn : ∀ j, 0 ≤ p j) (hy : ∀ j, MonotoneRule (y j)) :
    MonotoneRule (mix p y) := by
  intro i r s t st
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j i r st) (nn j)

/-- For n ≥ 1 bidders maximizing expected private value minus payment with common strictly
increasing values and independent draws from one finite ordered distribution with positive type
probabilities, each extreme feasible nondecreasing common interim vector is realized anonymously by
sharing one object equally at the highest strictly positive chance, withholding if none qualify and
charging envelope prices that make honesty and participation at zero optimal at every profile. -/
theorem extreme_assignment [Nonempty I] (law : Common F f)
    (h : a ∈ (region (Fintype.card I) f).extremePoints ℝ)
    {v : T → ℝ} (hv : StrictMono v) :
    let x := sale I (priority a)
    let c := charges (fun _ => v) x
    Feasible x ∧ Anonymous x ∧ F.interim x = (fun _ => a) ∧
      Dominant (fun _ => v) x c ∧ ExPostIR (fun _ => v) x c := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have ha := (extreme_iff law i).mp h
  exact ⟨award_feasible _, anonymous_sale _, funext (ha.realize law),
    charges_dominant (fun _ => hv) (award_monotone fun _ => priority_mono ha.1.2),
    charges_IR (fun _ => hv) (award_feasible _)⟩

/-- For n ≥ 1 bidders drawing independently from one finite ordered type distribution with positive
probabilities, every feasible nondecreasing common interim vector for one object comes from a finite
anonymous lottery over extreme vectors that shares equally at the highest strictly positive chance,
withholds if none qualify and never lowers a bidder’s chance as their report rises with rivals’
reports fixed. -/
theorem assignment_lottery [Nonempty I] (law : Common F f)
    (h : a ∈ region (Fintype.card I) f) :
    ∃ (K : Type) (_ : Fintype K) (q : K → ℝ) (z : K → T → ℝ),
      (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1 ∧
      (∀ k, z k ∈ (region (Fintype.card I) f).extremePoints ℝ) ∧
      let x := mix q (fun k => sale I (priority (z k)))
      Feasible x ∧ Anonymous x ∧ MonotoneRule x ∧ F.interim x = fun _ => a := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨K, inst, q, z, nn, one, hz, eq⟩ := decompose law i h
  have quasi (k : K) := (extreme_iff law i).mp (hz k)
  refine ⟨K, inst, q, z, nn, one, hz, mix_feasible nn one (fun _ => award_feasible _),
    mix_anonymous _ (fun _ => anonymous_sale _), mix_monotone nn ?_, ?_⟩
  · exact fun k => award_monotone fun _ => priority_mono (quasi k).1.2
  · funext j
    rw [mix_interim, ← eq]
    exact sum_congr rfl fun k _ => congrArg (q k • ·) ((quasi k).realize law j)

end
end Vohra.Polymatroid
