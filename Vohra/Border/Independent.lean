module

public import Vohra.Border.Reduced

@[expose] public section

namespace Vohra.Border
open Finset Optimal LP.Transport
noncomputable section

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
  {F : Prior I T} {q : Target I T}

def outside (f : T → ℝ) (s : Finset T) := ∑ t ∈ sᶜ, f t

def mass (f a : T → ℝ) (s : Finset T) := ∑ t ∈ s, f t * a t

def IndependentCuts (F : Prior I T) (q : Target I T) :=
  ∀ s : I → Finset T, ∑ i, mass (F.mass i) (q i) (s i) ≤ 1 - ∏ i, outside (F.mass i) (s i)

/-- The supply available to a group is one minus the probability that
every bidder draws a type outside its own designated set. -/
theorem hit_probability (F : Prior I T) (k : Finset (I × T)) (s : I → Finset T)
    (e : ∀ i t, (i,t) ∈ k ↔ t ∈ s i) :
    ∑ r ∈ sources pair k, F.prob r = 1 - ∏ i, outside (F.mass i) (s i) := by
  let f := fun i t => if t ∈ s i then 0 else F.mass i t
  have term (r : I → T) :
      ∏ i, f i (r i) = if r ∈ sources pair k then 0 else F.prob r := by
    by_cases h : r ∈ sources pair k
    · rw [ite_eq_left h]
      obtain ⟨i, hi⟩ := sources_iff.mp h
      exact prod_eq_zero (mem_univ i) (ite_eq_left ((e i _).mp hi))
    · rw [ite_eq_right h]
      exact prod_congr rfl fun i _ =>
        ite_eq_right (fun v => h (sources_iff.mpr ⟨i, (e _ _).mpr v⟩))
  have row (i : I) : ∑ t, f i t = outside (F.mass i) (s i) := by
    unfold outside
    have eq : (s i)ᶜ = univ.filter (fun t => t ∉ s i) := by ext; simp
    rw [eq, sum_filter]
    simp [f]
  have change := Fintype.prod_sum f
  simp only [row, term] at change
  rw [change, ← F.prob_sum, ← sum_sub_distrib]
  unfold sources
  rw [sum_filter]
  apply sum_congr rfl
  intro r _
  by_cases h : ∃ i, pair r i ∈ k <;> simp [h]

omit [DecidableEq I] [DecidableEq T] in
theorem hit_mass (F : Prior I T) (q : Target I T) (k : Finset (I × T)) (s : I → Finset T)
    (e : ∀ i t, (i,t) ∈ k ↔ t ∈ s i) :
    ∑ z ∈ k, joint F q z = ∑ i, mass (F.mass i) (q i) (s i) := by
  classical
  have eq : k = univ.filter (fun z => z.2 ∈ s z.1) := by
    ext z
    simp [e]
  rw [eq, sum_filter, Fintype.sum_prod_type]
  simp [mass, joint]

/-- For finitely many bidders with independent, possibly different full-support laws on a common
finite type set, a one-object lottery with optional withholding can deliver nonnegative interim
chances exactly when, for any bidder-specific type sets, the promises within them weighted by type
probabilities total at most the chance that someone draws a type in their own set. -/
theorem independent_iff :
    Reduced F q ↔ (∀ i t, 0 ≤ q i t) ∧ IndependentCuts F q := by
  rw [reduced_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h s
    let k := univ.filter (fun z : I × T => z.2 ∈ s z.1)
    have e (i : I) (t : T) : (i,t) ∈ k ↔ t ∈ s i := by simp [k]
    rw [← hit_probability F k s e, ← hit_mass F q k s e]
    exact h k
  · intro h k
    let s (i : I) := univ.filter (fun t => (i,t) ∈ k)
    have e (i : I) (t : T) : (i,t) ∈ k ↔ t ∈ s i := by simp [s]
    rw [hit_probability F k s e, hit_mass F q k s e]
    exact h s

end
end Vohra.Border
