module

public import Vohra.Continuous.Plateau
public import Vohra.Continuous.Convergence

@[expose] public section

/-! Section 6.2.7, p. 134.  A selected optimum need not be the limit
of the grid optima, even when differences on null sets are ignored. -/

namespace Vohra.Continuous.Plateau
open MeasureTheory Set Grid Filter
open Vohra.Optimal (Rule)
open scoped Topology
noncomputable section

def F : Unit → Law 0 1 := fun _ => law

theorem pos : ∀ i, (F i).Positive := fun _ => positive

def offer (c : ℝ) : Rule Unit ℝ := fun r i => sale c (r i)

theorem offer_feasible (c : ℝ) : Feasible 0 1 (offer c) := by
  refine ⟨?_, fun r _ => ⟨fun i => (feasible c (r i)).1, ?_⟩⟩
  · intro i
    exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i))
      measurable_const measurable_const
  simpa [offer] using (feasible c (r ())).2

private theorem average {g : ℝ → ℝ} (hg : Integrable g law.μ) :
    (∫ r, g (r ()) ∂joint F) = ∫ t, g t ∂law.μ := by
  have hm := measurePreserving_eval (fun i => (F i).μ) ()
  have he := integral_map hm.measurable.aemeasurable (f := g) (by
    rw [hm.map_eq]
    exact hg.aestronglyMeasurable)
  rw [hm.map_eq] at he
  exact he.symm

theorem offer_mean {c : ℝ} (hc : c ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    expected F (offer c) = (1 / 4) / c := by
  simpa [expected, offer] using (average (sale_integrable c)).trans (mean hc)

theorem offer_surplus {c : ℝ} (hc : c ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    Continuous.surplus F (offer c) = 1 / 4 := by
  have hi : Integrable (fun t => law.virtual t * sale c t) law.μ := by
    rw [law.integrable_iff]
    simp only [← mul_assoc]
    exact mul_mono_integrable law.le ((law.integrable_iff _).mp (law.virtual_integrable positive))
      (truthful c).monotone
  simpa [Continuous.surplus, offer, F] using (average hi).trans (surplus hc)

theorem upper {x : Rule Unit ℝ} (hx : Feasible 0 1 x) : Continuous.surplus F x ≤ 1 / 4 := by
  have hc : (1 / 2 : ℝ) ∈ Icc (1 / 2) (3 / 4) := by norm_num
  rw [← offer_surplus hc]
  apply integral_mono_ae (surplus_integrable F pos hx)
    (surplus_integrable F pos (offer_feasible _))
  filter_upwards [ae_box F] with r hr
  have hx' := hx.2 r hr
  have hq : x r () ∈ Icc (0 : ℝ) 1 := ⟨hx'.1 (), by simpa using hx'.2⟩
  simpa [F, offer] using best hc (hr ()) hq

/-- For one buyer earning private value t times winning chance minus payment, with density 1
through ½, then 1/(4t²) through ¾ and 4/3 thereafter on [0,1], every posted price from ½ through
¾ is truthful, gives every type nonnegative payoff and earns the maximum of ¼ among measurable
truthful one-item lotteries with integrable charges and nonnegative payoffs. -/
theorem offer_optimal {c : ℝ} (hc : c ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    OptimalAuction F (offer c) (charges 0 (offer c)) ∧
    expected F (charges 0 (offer c)) = 1 / 4 := by
  have hx := offer_feasible c
  have hp := charges_integrable F hx
  have hd : Dominant 0 1 (offer c) (charges 0 (offer c)) := by
    apply charges_dominant
    intro i r _ t ht u hu htu
    simpa [Optimal.offers, offer] using (truthful c).monotone ht hu htu
  have h := (charges_revenue F pos hx hd).trans (offer_surplus hc)
  have hr := charges_IR hx
  refine ⟨⟨hx,hp,hd,hr,hd.bic F hx hp,hr.interim F hx hp,?_⟩,h⟩
  intro y z hy hz hIC hIR
  rw [h]
  exact (revenue_bound F pos hy hz hIC hIR).trans (upper hy)

def half (n : ℕ) : Rule Unit (Fin (n + 1)) := fun r i => sale (1 / 2) (low (r i))

private theorem half_feasible (n : ℕ) : Optimal.Feasible (half n) := by
  refine ⟨fun r i => (feasible _ _).1, fun r => ?_⟩
  simpa [half] using (feasible (1 / 2) (low (r ()))).2

private theorem half_mono (n : ℕ) : Optimal.MonotoneRule (half n) := by
  intro i r s t hst
  simp only [Optimal.offers, half, Function.update_self]
  exact (truthful _).monotone (low_mem s) (low_mem t) ((low_strict n).monotone hst)

private theorem half_lift {n : ℕ} (hm : ∃ k : Fin (n + 1), low k = 1 / 2) :
    lift (half n) =ᵐ[joint F] offer (1 / 2) := by
  obtain ⟨k,hk⟩ := hm
  filter_upwards [ae_box F] with r hr
  funext i
  have he : (1 / 2 : ℝ) ≤ low (index n (r i)) ↔ 1 / 2 ≤ r i := by
    refine ⟨fun h => h.trans (contains n (hr i)).1, fun h => ?_⟩
    rw [← hk]
    apply (low_strict n).monotone
    refine Fin.le_def.mpr (le_min ?_ (Nat.le_of_lt_succ k.isLt))
    apply Nat.le_floor
    exact (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp (hk.le.trans h)
  simp only [lift, half, offer, Function.comp_apply, sale, he]

private theorem half_values {n : ℕ} (hm : ∃ k : Fin (n + 1), low k = 1 / 2) :
    Continuous.surplus F (lift (half n)) = 1 / 4 ∧
    (prior F pos n).expected (half n) = 1 / 2 := by
  have hc : (1 / 2 : ℝ) ∈ Icc (1 / 2) (3 / 4) := by norm_num
  constructor
  · rw [← offer_surplus hc]
    apply integral_congr_ae
    filter_upwards [half_lift hm] with r hr
    rw [hr]
  rw [← lift_expected]
  have h : expected F (lift (half n)) = expected F (offer (1 / 2)) := by
    apply integral_congr_ae
    filter_upwards [half_lift hm] with r hr
    rw [hr]
  rw [h, offer_mean hc]
  norm_num

/-- For one buyer earning private value t times winning chance minus payment, with density 1
through ½, then 1/(4t²) through ¾ and 4/3 thereafter on [0,1], every truthful voluntary one-item
optimum with nondecreasing winning chances and normalized right-endpoint charges on an even
number of equal cells with exact probabilities differs from the optimal price of ¾ by at least ⅙
in mean absolute winning chance. -/
theorem grid_separation {n : ℕ} (hm : ∃ k : Fin (n + 1), low k = 1 / 2)
    {x : Rule Unit (Fin (n + 1))} (hx : Optimal.MonotoneRule x)
    (ho : Optimal.OptimalAuction (prior F pos n) (fun _ => high) x
      (Optimal.charges (fun _ => high) x)) :
    1 / 6 ≤ ∫ r, |lift x r () - offer (3 / 4) r ()| ∂joint F := by
  obtain ⟨hs,hq⟩ := half_values hm
  have hv : ∀ _i : Unit, StrictMono (@high n) := fun _ => high_strict n
  have hd := Optimal.charges_dominant (v := fun _ => high) hv (half_mono n)
  have hr := Optimal.charges_IR (v := fun _ => high) hv (half_feasible n)
  have hb := ho.2.2.2.2.2 _ _ (half_feasible n) (hd.bic _) (hr.interim _)
  rw [grid_revenue F pos (half_feasible n) (half_mono n), grid_revenue F pos ho.1 hx,
    hs, hq, ← lift_expected] at hb
  have hi := lift_feasible ho.1
  have hlow : (1 / 2 : ℝ) ≤ expected F (lift x) := by
    apply le_of_mul_le_mul_left _ (mesh_pos n)
    linarith [upper hi]
  have hu := offer_mean (c := 3 / 4) (by norm_num)
  simp [expected] at hlow hu
  have hdiff := (hi.integrable F ()).sub ((offer_feasible (3 / 4)).integrable F ())
  refine le_trans ?_ (integral_mono hdiff hdiff.abs fun _ => le_abs_self _)
  simp only [Pi.sub_apply]
  rw [integral_sub (hi.integrable F ()) ((offer_feasible (3 / 4)).integrable F ())]
  linarith

/-- For one buyer earning private value t times winning chance minus payment, with density 1
through ½, then 1/(4t²) through ¾ and 4/3 thereafter on [0,1], truthful voluntary one-item
optima with nondecreasing winning chances and normalized right-endpoint charges on successive
equal grids with exact cell probabilities earn revenue approaching ¼, yet their winning chances
fail to converge in mean absolute error to those at the optimal price of ¾. -/
theorem revenue_without_allocation
    {x : ∀ n, Rule Unit (Fin (n + 1))} (hm : ∀ n, Optimal.MonotoneRule (x n))
    (ho : ∀ n, Optimal.OptimalAuction (prior F pos n) (fun _ => high) (x n)
      (Optimal.charges (fun _ => high) (x n))) :
    Tendsto (fun n => (prior F pos n).expected (Optimal.charges (fun _ => high) (x n)))
      atTop (𝓝 (1 / 4)) ∧
    ¬ Tendsto (fun n => ∫ r, |lift (x n) r () - offer (3 / 4) r ()| ∂joint F) atTop (𝓝 0) := by
  constructor
  · have hr : ∀ i, MonotoneOn (F i).virtual (Icc 0 1) := fun _ => regular
    obtain ⟨ha,_,hd,_,_,_,hbest⟩ := myerson_regular F pos hr
    obtain ⟨⟨ht,hp,_,_,hIC,hIR,_⟩,he⟩ := offer_optimal (c := 3 / 4) (by norm_num)
    have hR : expected F (charges 0 (auction F)) = 1 / 4 :=
      le_antisymm ((charges_revenue F pos ha hd).le.trans (upper ha))
        (he.ge.trans (hbest _ _ ht hp hIC hIR))
    rw [← hR]
    exact optimal_revenue_tendsto F pos hr (fun n => ⟨_,_,ho n,rfl⟩)
  intro hlim
  obtain ⟨m,hm'⟩ := eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 6 by norm_num)))
  have hb : ∃ k : Fin (2 * m + 1 + 1), low k = 1 / 2 := by
    refine ⟨⟨m + 1, by omega⟩, ?_⟩
    simp only [low, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    field_simp
    ring
  exact (hm' (2 * m + 1) (by omega)).not_ge (grid_separation hb (hm _) (ho _))

end
end Vohra.Continuous.Plateau
