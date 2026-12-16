module

public import Vohra.LatticeMenu.Sharp

@[expose] public section

/-! The lottery law can vary with the report. The two shares and the bill
can all depend on the same realization, without any independence assumptions. -/

namespace Vohra.LatticeMenu
open IC Finset
noncomputable section

/-- A probability law over finitely many realizations for each reported type. -/
structure Law (S : Type) [Fintype S] where
  weight : T → S → ℝ
  nonneg : ∀ r s, 0 ≤ weight r s
  total : ∀ r, ∑ s, weight r s = 1

namespace Law
variable {S : Type} [Fintype S] (D : Law S)

/-- The expected share of one good lies in the unit interval. -/
def share (r : T) (x : S → unitInterval) : unitInterval :=
  ⟨∑ s, D.weight r s * (x s : ℝ),
    sum_nonneg (fun s _ => mul_nonneg (D.nonneg r s) (x s).property.1),
    (sum_le_sum (fun s _ => mul_le_of_le_one_right (D.nonneg r s) (x s).property.2)).trans_eq
      (D.total r)⟩

def mean (x : T → S → Bundle) : Rule :=
  fun r => (D.share r fun s => (x r s).1, D.share r fun s => (x r s).2)

def bill (P : T → S → ℝ) (r : T) : ℝ :=
  ∑ s, D.weight r s * P r s

def utility (v : T → Bundle → ℝ) (x : T → S → Bundle) (P : T → S → ℝ) (t r : T) : ℝ :=
  ∑ s, D.weight r s * (v t (x r s) - P r s)

/-- For the additive two-good types and any finite lottery for each report, expected utility equals
the value of the mean shares minus the expected charge even if the charge depends on the draw. -/
theorem utility_eq (x : T → S → Bundle) (P : T → S → ℝ) (t r : T) :
    D.utility value x P t r = value t (D.mean x r) - D.bill P r := by
  simp only [utility, value, mean, share, bill, mul_sub, sum_sub_distrib,
    mul_add, sum_add_distrib, mul_sum]
  simp only [mul_left_comm]

/-- Truthful, voluntary revenue from lotteries with the prescribed restrictions on mean bundles and
on realized bundles. -/
def revenues (v : T → Bundle → ℝ) (allowed realized : Rule → Prop) : Set ℝ :=
  {z | ∃ x P, allowed (D.mean x) ∧ (∀ s, realized (fun r => x r s)) ∧
    (∀ t r, D.utility v x P t r ≤ D.utility v x P t t) ∧ (∀ t, 0 ≤ D.utility v x P t t) ∧
    revenue (D.bill P) = z}

/-- For additive two-good values, any finite lottery with truthful reporting and participation in
expectation earns revenue achievable by a truthful voluntary sale of the same mean bundles. -/
theorem to_means (allowed realized : Rule → Prop) :
    D.revenues value allowed realized ⊆ LatticeMenu.revenues allowed := by
  rintro z ⟨x,P,hx,_,hp,hr,he⟩
  simp only [utility_eq] at hp hr
  exact ⟨D.mean x,D.bill P,hx,hp,hr,he⟩

/-- Any truthful voluntary menu meeting the restrictions on both mean and realized bundles earns the
same revenue under every finite lottery law by ignoring the draw. -/
theorem deterministic {v : T → Bundle → ℝ} {allowed realized : Rule → Prop} {q : Rule} {p : T → ℝ}
    (ha : allowed q) (hb : realized q) (hp : Honest (table v q) p)
    (hr : IR (table v q) p) : revenue p ∈ D.revenues v allowed realized := by
  have hm : D.mean (fun r _ => q r) = q := by
    funext r
    apply Prod.ext <;> apply Subtype.ext <;> simp [mean, share, ← sum_mul, D.total]
  have he : D.bill (fun r _ => p r) = p := by
    funext r
    simp [bill, ← sum_mul, D.total]
  refine ⟨fun r _ => q r,fun r _ => p r,hm.symm ▸ ha,fun _ => hb,?_,?_,by rw [he]⟩
  · simp only [utility, ← sum_mul, D.total, one_mul]
    exact hp
  · simp only [utility, ← sum_mul, D.total, one_mul]
    exact hr

/-- With equally likely additive values (3,2), (4,7) and (9,13), arbitrary finite lotteries and
contingent bills earn at most 8 under truth and voluntary participation in expectation, or 23/3 with
nondecreasing mean bundles, with both maxima attained whenever both displayed whole-good menus are
allowed. -/
theorem sharp_loss {realized : Rule → Prop} (hc : realized crossing) (hn : realized nested) :
    IsGreatest (D.revenues value (fun _ => True) realized) 8 ∧
    IsGreatest (D.revenues value Monotone realized) (23/3) := by
  obtain ⟨_,_,hp,hr,he⟩ := crossing_menu
  obtain ⟨_,hm,_,hp',hr',he'⟩ := nested_menu
  constructor
  · refine ⟨he ▸ D.deterministic (allowed := fun _ => True) trivial hc hp hr,?_⟩
    exact fun _ h => LatticeMenu.sharp_loss.2.2.1.2 (D.to_means _ _ h)
  · refine ⟨he' ▸ D.deterministic hm hn hp' hr',?_⟩
    intro z h
    obtain ⟨q,p,hq,ht,hi,rfl⟩ := D.to_means _ _ h
    exact (revenue_le_objective positive ht hi).trans
      (chain_upper (hq (show (0 : T) ≤ 1 by decide)).1)

end Law
end
end Vohra.LatticeMenu
