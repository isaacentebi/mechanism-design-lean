module

public import Vohra.Border.Anonymous

@[expose] public section

/-! Pages 110–114. A draw fixes the entire direct mechanism, including all
charges. Only the labels change when a permutation is drawn. -/

namespace Vohra.SymmetryLaw
open Finset Optimal
noncomputable section

/-- A finite lottery lists its positive probability draws, which may have repeated outcomes. -/
structure Lottery (X : Type) where
  Seed : Type
  [finite : Fintype Seed]
  mass : Seed → ℝ
  pos : ∀ s, 0 < mass s
  total : ∑ s, mass s = 1
  draw : Seed → X

attribute [instance] Lottery.finite

variable {X I T A : Type}

def Lottery.certain (x : X) : Lottery X where
  Seed := Unit
  mass := fun _ => 1
  pos := fun _ => zero_lt_one
  total := by simp
  draw := fun _ => x

def Lottery.expect (L : Lottery X) (g : X → ℝ) : ℝ :=
  ∑ s, L.mass s * g (L.draw s)

/-- A certain draw gives the specified outcome with probability one. -/
@[simp] theorem Lottery.expect_certain (x : X) (g : X → ℝ) :
    (Lottery.certain x).expect g = g x := by
  change (∑ _ : Unit, (1 : ℝ) * g x) = g x
  simp

/-- A deterministic rule assigns an allocation and a charge to each bidder at each profile. -/
abbrev Direct (I T A : Type) := (I → T) → I → A × ℝ

abbrev Mechanism (I T A : Type) := Lottery (Direct I T A)

def Symmetric (K : Set (I → A)) : Prop :=
  ∀ x ∈ K, ∀ e : Equiv.Perm I, x ∘ e ∈ K

def Feasible (K : Set (I → A)) (M : Mechanism I T A) : Prop :=
  ∀ s r, (fun i => (M.draw s r i).1) ∈ K

def permute (e : Equiv.Perm I) (m : Direct I T A) : Direct I T A :=
  fun r => m (r ∘ e) ∘ e.symm

/-- Anonymity means that the entire random rule has the same law after any relabeling. -/
def Anonymous (M : Mechanism I T A) : Prop :=
  ∀ (e : Equiv.Perm I) (g : Direct I T A → ℝ),
    M.expect (fun m => g (permute e m)) = M.expect g

/-- A test can measure any feature of one bidder's realized allocation and charge. -/
def score (M : Mechanism I T A) (g : A × ℝ → ℝ) : Rule I T :=
  fun r i => M.expect (fun m => g (m r i))

variable {M : Mechanism I T A}

/-- Permuting a profile in an anonymous mechanism permutes the joint law of all allocations and
charges in exactly the same way. -/
theorem Anonymous.profile (h : Anonymous M) (e : Equiv.Perm I) (r : I → T)
    (g : (I → A × ℝ) → ℝ) :
    M.expect (fun m => g (m (r ∘ e))) = M.expect (fun m => g (m r ∘ e)) := by
  simpa [permute, Function.comp_assoc] using h e (fun m => g (m r ∘ e))

/-- In an anonymous lottery, each bidder keeps the same expected score when names change. -/
theorem Anonymous.score_anonymous (h : Anonymous M) (g : A × ℝ → ℝ) :
    Border.Anonymous (score M g) := by
  intro e
  funext r i
  exact h e (fun m => g (m r i))

variable [DecidableEq I]

/-- At any fixed profile of an anonymous lottery, two bidders making the same report face the same
joint distribution of their own allocation and charge. -/
theorem Anonymous.ties (h : Anonymous M) {r : I → T} {i j : I} (eq : r i = r j)
    (g : A × ℝ → ℝ) : score M g r i = score M g r j := by
  have hr : r ∘ Equiv.swap i j = r := by
    rw [Equiv.comp_swap_eq_update, eq, Function.update_eq_self, ← eq, Function.update_eq_self]
  have hx := congrFun (congrFun (h.score_anonymous g (Equiv.swap i j)) r) j
  simpa [Border.relabel, hr] using hx

variable [Fintype I]

/-- Use one uniform permutation, independent of the original draw, for all bidders. -/
def symmetrize (M : Mechanism I T A) : Mechanism I T A where
  Seed := Equiv.Perm I × M.Seed
  mass := fun z => (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ * M.mass z.2
  pos := fun z => mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) (M.pos z.2)
  total := by
    have p : 0 < (Fintype.card (Equiv.Perm I) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, M.total, mul_one, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ p.ne'
  draw := fun z => permute z.1 (M.draw z.2)

/-- The expected result of any test on the new rule is the uniform average of its expected results
on the relabeled rules. -/
theorem expect_symmetrize (M : Mechanism I T A) (g : Direct I T A → ℝ) :
    (symmetrize M).expect g =
      (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ * ∑ e, M.expect (fun m => g (permute e m)) := by
  change (∑ z : Equiv.Perm I × M.Seed,
    (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ * M.mass z.2 * g (permute z.1 (M.draw z.2))) = _
  simp only [Lottery.expect, Fintype.sum_prod_type, mul_sum, mul_assoc]

/-- For finitely many bidders, a uniform shuffle of all bidder names makes any finite lottery over
whole rules anonymous. -/
theorem symmetrize_anonymous (M : Mechanism I T A) : Anonymous (symmetrize M) := by
  intro e g
  rw [expect_symmetrize, expect_symmetrize]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun _ => rfl

/-- When permuting bidders preserves feasible allocations, every draw of the shuffled mechanism
remains feasible at every report profile. -/
theorem symmetrize_feasible {K : Set (I → A)} (hk : Symmetric K) (hm : Feasible K M) :
    Feasible K (symmetrize M) := by
  rintro ⟨e, s⟩ r
  exact hk _ (hm s (r ∘ e)) e.symm

/-- For any test of a bidder's own allocation and charge, shuffling the whole rule averages the
original expected scores over bidder permutations. -/
theorem score_symmetrize (M : Mechanism I T A) (g : A × ℝ → ℝ) :
    score (symmetrize M) g = Border.average (score M g) := by
  funext r i
  exact expect_symmetrize M (fun m => g (m r i))

end
end Vohra.SymmetryLaw
