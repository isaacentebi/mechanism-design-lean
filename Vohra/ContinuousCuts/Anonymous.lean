module

public import Vohra.Continuous.Interim
public import Vohra.Border.Anonymous

@[expose] public section

/-! Section 6.2.7, p. 134.  Average the rule over bidder labels
without changing any bidder's common interim allocation. -/

namespace Vohra.Continuous.Cuts
open MeasureTheory Set Function
open Vohra.Optimal (Rule offers)
noncomputable section

variable {a b : ℝ} {I : Type} [Fintype I] {x : Rule I ℝ} {A : ℝ → ℝ}

private theorem relabel_feasible (hx : Feasible a b x) (e : Equiv.Perm I) :
    Feasible a b (Border.relabel e x) := by
  constructor
  · intro i
    have hm : Measurable (fun r : I → ℝ => r ∘ e) :=
      Measurable.of_eval fun j => measurable_pi_apply (e j)
    exact (hx.1 (e.symm i)).comp hm
  intro r hr
  obtain ⟨hn,hs⟩ := hx.2 (r ∘ e) (fun j => hr (e j))
  exact ⟨fun i => hn (e.symm i), (e.symm.sum_comp (x (r ∘ e))).le.trans hs⟩

variable [DecidableEq I]

/-- For finitely many bidders on the same closed type interval, averaging a measurable
feasible one-object allocation over all permutations preserves measurability and feasibility. -/
theorem average_feasible (hx : Feasible a b x) : Feasible a b (Border.average x) := by
  have pos : 0 < (Fintype.card (Equiv.Perm I) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro i
    exact measurable_const.mul
      (Finset.measurable_fun_sum _ fun e _ => (relabel_feasible hx e).1 i)
  intro r hr
  refine ⟨fun i => mul_nonneg (inv_nonneg.mpr pos.le)
    (Finset.sum_nonneg fun e _ => ((relabel_feasible hx e).2 r hr).1 i), ?_⟩
  simp only [Border.average, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  apply (inv_mul_le_iff₀ pos).mpr
  simpa using Finset.sum_le_sum (s := Finset.univ) fun e _ =>
    ((relabel_feasible hx e).2 r hr).2

/-- With finitely many independent bids from one density on a compact interval,
permuting bidder labels permutes the interim functions at every fixed report. -/
theorem relabel_interim (F : Law a b) (x : Rule I ℝ) (e : Equiv.Perm I) (i : I) (t : ℝ) :
    interim (fun _ => F) (Border.relabel e x) i t =
      interim (fun _ => F) x (e.symm i) t := by
  have he := measurePreserving_piCongrLeft (α := fun _ : I => ℝ) (fun _ => F.μ) e
  unfold interim
  rw [← he.symm.integral_comp' (fun r => offers x (e.symm i) r t)]
  apply integral_congr_ae
  filter_upwards with r
  change x (update r i t ∘ e) (e.symm i) = x (update (r ∘ e) (e.symm i) t) (e.symm i)
  have eq : update r i t ∘ e = update (r ∘ e) (e.symm i) t := by
    simpa using update_comp_eq_of_injective r e.injective (e.symm i) t
  rw [eq]

/-- For finitely many independent bids with a common density on a compact interval,
averaging a feasible measurable rule with common interim chances preserves them at every allowed report. -/
theorem average_interim (F : Law a b) (hx : Feasible a b x)
    (h : ∀ i, EqOn (interim (fun _ => F) x i) A (Icc a b)) (i : I) :
    EqOn (interim (fun _ => F) (Border.average x) i) A (Icc a b) := by
  intro t ht
  have hi (e : Equiv.Perm I) := (relabel_feasible hx e).offers_integrable (fun _ => F) i ht
  have same (e : Equiv.Perm I) : interim (fun _ => F) (Border.relabel e x) i t = A t :=
    (relabel_interim F x e i t).trans (h _ ht)
  calc
    _ = (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ *
        ∑ e, interim (fun _ => F) (Border.relabel e x) i t := by
      unfold offers at hi
      unfold interim offers Border.average
      rw [integral_const_mul, integral_finsetSum _ (fun e _ => hi e)]
    _ = A t := by
      simp only [same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _

/-- For finitely many independent bids drawn from one density on a compact interval, averaging a
measurable lottery awarding at most one item over all permutations of bidder names makes it
anonymous and preserves feasibility and every interim winning chance if those chances are
identical across bidders at every allowed report. -/
theorem anonymous (F : Law a b) (hx : Feasible a b x)
    (h : ∀ i, EqOn (interim (fun _ => F) x i) A (Icc a b)) :
    ∃ y : Rule I ℝ, Feasible a b y ∧ Border.Anonymous y ∧
      ∀ i, EqOn (interim (fun _ => F) y i) A (Icc a b) :=
  ⟨_, average_feasible hx, Border.average_anonymous x, average_interim F hx h⟩

end
end Vohra.Continuous.Cuts
