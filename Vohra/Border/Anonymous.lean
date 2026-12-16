module

public import Vohra.Border.Tails

@[expose] public section

/-! The common interim allocation in Border's theorem can always be
implemented anonymously. Averaging the actual rule is important because
the same interim chances need not imply anonymity at each profile. -/

namespace Vohra.Border
open Finset Optimal Function
noncomputable section

variable {I T : Type}

def relabel (e : Equiv.Perm I) (x : Rule I T) : Rule I T :=
  fun r i => x (r ∘ e) (e.symm i)

def Anonymous (x : Rule I T) := ∀ e : Equiv.Perm I, relabel e x = x

variable [Fintype I] [DecidableEq I]

def average (x : Rule I T) : Rule I T :=
  fun r i => (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ * ∑ e, relabel e x r i

/-- For finitely many bidders, averaging any allocation rule over all bidder permutations makes it
invariant under relabeling the bidders. -/
theorem average_anonymous (x : Rule I T) : Anonymous (average x) := by
  intro e
  funext r i
  unfold relabel average
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft e)
  intro k
  rfl

/-- For finitely many bidders, averaging a feasible one-object allocation over all bidder
permutations preserves nonnegativity and the unit supply limit at every profile. -/
theorem average_feasible {x : Rule I T} (h : Feasible x) : Feasible (average x) := by
  have pos : 0 < (Fintype.card (Equiv.Perm I) : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · exact fun r i => mul_nonneg (inv_nonneg.mpr pos.le)
      (sum_nonneg fun e _ => h.1 _ _)
  · intro r
    simp only [average, ← mul_sum]
    rw [sum_comm]
    apply (inv_mul_le_iff₀ pos).mpr
    have k (e : Equiv.Perm I) : ∑ i, relabel e x r i ≤ 1 := by
      unfold relabel
      rw [e.symm.sum_comp (x (r ∘ e))]
      exact h.2 _
    simpa using sum_le_sum (s := univ) (fun e _ => k e)

variable [Fintype T] {F : Prior I T} {f a : T → ℝ}

theorem relabel_interim (law : Common F f) (x : Rule I T) (e : Equiv.Perm I) (i : I) (t : T) :
    F.interim (relabel e x) i t = F.interim x (e.symm i) t := by
  apply Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl T))
  intro r
  change F.prob r * x (update r i t ∘ e) (e.symm i) =
    F.prob (r ∘ e) * x (update (r ∘ e) (e.symm i) t) (e.symm i)
  have he : update r i t ∘ e = update (r ∘ e) (e.symm i) t := by
    simpa using update_comp_eq_of_injective r e.injective (e.symm i) t
  rw [he]
  have same := show ∀ j, F.mass j = f from law
  have ep : F.prob (r ∘ e) = F.prob r := by
    simp only [Prior.prob, same, comp_apply]
    exact Equiv.prod_comp e (fun j => f (r j))
  rw [ep]

/-- When finitely many bidders draw independently from the same positive finite type distribution
and have identical interim allocations, averaging the rule over all bidder permutations preserves
those allocations. -/
theorem average_interim (law : Common F f) {x : Rule I T}
    (h : F.interim x = fun _ => a) : F.interim (average x) = fun _ => a := by
  funext i t
  have pos : 0 < (Fintype.card (Equiv.Perm I) : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ = (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ * ∑ e, F.interim (relabel e x) i t := by
      simp only [Prior.interim, offers, average, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      exact sum_congr rfl fun r _ => mul_left_comm _ _ _
    _ = _ := by
      simp only [relabel_interim law, h, sum_const, card_univ, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ pos.ne' _

/-- For n ≥ 1 bidders drawing independently from one finite type distribution with positive
probabilities, an anonymous lottery with one object and optional withholding can deliver common
nonnegative interim chances exactly when, for each type set, total promises across bidders weighted
by type probabilities never exceed the chance that the set appears (6.2.5). -/
theorem anonymous_border [Nonempty I] [DecidableEq T] (law : Common F f) :
    (∃ x, Feasible x ∧ Anonymous x ∧ F.interim x = fun _ => a) ↔
      (∀ t, 0 ≤ a t) ∧ Inequalities (Fintype.card I) f a := by
  rw [← border law]
  constructor
  · rintro ⟨x, h, _, e⟩
    exact ⟨x, h, e⟩
  · rintro ⟨x, h, e⟩
    exact ⟨_, average_feasible h, average_anonymous x, average_interim law e⟩

/-- With one bidder, one certain type and one object, a promised winning chance of −1 passes every
subset upper bound but no lottery can deliver it. -/
theorem negative_example :
    let F : Prior Unit Unit := ⟨fun _ _ => 1, fun _ _ => by norm_num, fun _ => by simp⟩
    let a : Unit → ℝ := fun _ => -1
    Inequalities 1 (fun _ => 1) a ∧ ¬Reduced F (fun _ => a) := by
  intro F a
  constructor
  · intro s
    by_cases h : () ∈ s
    · have eq : s = univ := by ext i; cases i; simp [h]
      have sc : sᶜ = ∅ := by rw [eq, compl_univ]
      unfold outside
      rw [sc, eq]
      norm_num [mass, a]
    · have eq : s = ∅ := by ext i; cases i; simp [h]
      simp [eq, outside, mass, a]
  · intro h
    have := h.nonneg () ()
    norm_num [a] at this

end
end Vohra.Border
