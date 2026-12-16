module

public import Vohra.CapacityMore.Priority
public import Vohra.Capacity.Auction
public import Vohra.Optimal.Ironing

@[expose] public section

/-! Page 158. When ironing the value dimension separately for each
capacity gives scores ordered across capacities too, the resulting
auction is optimal without imposing interim order on competitors. -/

namespace Vohra.Capacity.Columns
open Finset Function
open Optimal (Prior Rule Ironed Pooled offers)
noncomputable section

variable {I : Type} {r k : ℕ} [Fintype I] [DecidableEq I]
  {F : Prior I (Bid r k)} {w : I → Menu r k} {Q : ℝ} {x p : Rule I (Bid r k)}

def IronedValues (F : Prior I (Bid r k)) (w : I → Menu r k) :=
  ∀ i j, Ironed (column (F.mass i) j) (column (scores F i) j) (column (w i) j)

omit [Fintype I] [DecidableEq I] in
/-- For each finite full-support law on the grid, one-dimensional ironing gives nondecreasing scores within every capacity. -/
theorem exists_ironed (F : Prior I (Bid r k)) : ∃ w, IronedValues F w := by
  choose v hv using fun i j => Optimal.ironing_exists (f := column (F.mass i) j)
    (fun t => F.pos i (t,j)) (column (scores F i) j)
  exact ⟨fun i t => v i t.2 t.1,hv⟩

def allocate (Q : ℝ) (w : I → Menu r k) : Rule I (Bid r k) :=
  fun b => Priority.serve Q (fun i => w i (b i)) (fun i => level (b i).2)

omit [DecidableEq I] in
theorem feasible (hq : 0 ≤ Q) (w : I → Menu r k) : Feasible Q (allocate Q w) :=
  fun b => Priority.feasible hq _ (fun i => (level_pos (b i).2).le)

theorem monotone (Q : ℝ) (hw : ∀ i, Monotone (w i)) (i : I) (b : I → Bid r k) :
    Monotone (offers (allocate Q w) i b) := by
  intro s t e
  unfold offers allocate
  apply Priority.monotone
  · simpa only [update_self] using hw i e
  · simpa only [update_self] using level_strict.monotone e.2
  intro j hj
  simp [update_of_ne hj]

theorem pooled (F : Prior I (Bid r k)) (Q : ℝ) (w : I → Menu r k) (i : I)
    (j : Fin (k + 1)) :
    Pooled (column (w i) j) (column (F.interim (allocate Q w) i) j) := by
  intro s t he
  unfold column Optimal.Prior.interim
  apply sum_congr rfl
  intro b _
  unfold offers allocate
  congr 2
  · funext a
    by_cases h : a = i
    · simpa only [h, update_self, column] using he
    simp [update_of_ne h]
  · funext a
    by_cases h : a = i <;> simp [h,update_of_ne]

/-- With positive type weights, separate ironing by capacity bounds the conditional virtual surplus of any feasible Bayesian truthful allocation. -/
theorem upper (h : IronedValues F w) (hx : Feasible Q x) (ht : BIC F x p) :
    F.weighted (scores F) x ≤ F.weighted w x := by
  rw [F.weighted_eq, F.weighted_eq]
  apply sum_le_sum
  intro i _
  have ha := (interim_bounds F hx i).1
  have hm := (horizontal_implementable ha).mp ⟨_,((truthful_iff ha).mp (ht i)).1⟩
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  exact sum_le_sum fun j _ => (h i j).bound _ (hm j)

/-- Under independent full-support laws, equal quantities for reports of equal capacity and ironed score preserve expected conditional virtual surplus. -/
theorem exact_at_rule (Q : ℝ) (h : IronedValues F w) :
    F.weighted w (allocate Q w) = F.weighted (scores F) (allocate Q w) := by
  rw [F.weighted_eq, F.weighted_eq]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  exact sum_congr rfl fun j _ => (h i j).exact_on_pools _ (pooled F Q w i j)

def Optimum (F : Prior I (Bid r k)) (Q : ℝ) (x p : Rule I (Bid r k)) :=
  Feasible Q x ∧
  (∀ i b, Truthful (offers x i b) (offers p i b) ∧ Voluntary (offers x i b) (offers p i b)) ∧
  BIC F x p ∧ InterimIR F x p ∧
  ∀ y z, Feasible Q y → BIC F y z → InterimIR F y z → F.expected z ≤ F.expected p

/-- For finitely many independent bidders with full support on finite grids of private integer
unit values and capacities starting at 1, risk-neutral quasilinear payoffs up to capacity and no
overstating capacity, if virtual values ironed separately at each capacity never fall as capacity
rises, allocating nonnegative divisible supply by descending nonnegative ironed scores with
envelope charges and ties settled by higher capacity then equal shares is dominant-strategy
truthful, ex-post voluntary and revenue-maximizing among feasible Bayesian truthful rules with
interim participation at zero. -/
theorem optimal (hq : 0 ≤ Q) (h : IronedValues F w)
    (hc : ∀ i v, Monotone (fun j => w i (v,j))) :
    Optimum F Q (allocate Q w) (charges (allocate Q w)) := by
  have hw (i : I) : Monotone (w i) := by
    rintro ⟨v,j⟩ ⟨v',j'⟩ e
    exact ((h i j).mono (show v ≤ v' from e.1)).trans (hc i v' e.2)
  have hf := feasible hq w
  have im (i : I) : Monotone (F.interim (allocate Q w) i) :=
    fun _ _ e => sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (monotone Q hw i b e) (F.prob_pos _).le
  have it (i : I) := tariff_implements (interim_bounds F hf i).1 (interim_bounds F hf i).2 (im i)
  refine ⟨hf,?_,?_,?_,?_⟩
  · intro i b
    rw [offers_charges]
    have ex := tariff_implements (offer_bounds hf i b).1 (offer_bounds hf i b).2 (monotone Q hw i b)
    exact ⟨ex.1,ex.2.1⟩
  · intro i
    rw [interim_charges]
    exact (it i).1
  · intro i
    rw [interim_charges]
    exact (it i).2.1
  intro y z hy ht hr
  have hb := expected_bound (F := F) (p := z) hy (fun i _ _ => ht i _ _ le_rfl)
    (fun i => first_participation (interim_bounds F hy i).1 (hr i))
  rw [expected_identity, ← exact_at_rule Q h]
  refine (hb.trans (upper h hy ht)).trans ?_
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (Priority.optimal hq (fun i => w i (b i)) _ (hy b).1 (hy b).2) (F.prob_pos _).le

omit [Fintype I] [DecidableEq I] in
private theorem scale {g u z : Fin (r + 1) → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : Ironed g u z) : Ironed (fun t => g t * a) u z := by
  have eq (s q : Fin (r + 1) → ℝ) :
      ∑ t, g t * a * s t * q t = a * ∑ t, g t * s t * q t := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  refine ⟨h.mono, fun q hq => ?_, fun q hq => ?_⟩
  · rw [eq,eq]
    exact mul_le_mul_of_nonneg_left (h.bound q hq) ha
  rw [eq,eq,h.exact_on_pools q hq]

/-- For finitely many independent bidders whose private unit values and capacities are independent
with full support on finite integer grids starting at 1, risk-neutral quasilinear payoffs up to
capacity and no overstating capacity, ironing values alone suffices to allocate nonnegative
divisible supply by descending nonnegative scores with envelope charges and ties settled by higher
capacity then equal shares in a dominant-strategy truthful, ex-post voluntary auction maximizing
revenue among feasible Bayesian truthful rules with interim participation at zero. -/
theorem independent (hq : 0 ≤ Q) {g : I → Fin (r + 1) → ℝ} {d : I → Fin (k + 1) → ℝ}
    (hd : ∀ i j, 0 < d i j) (h : ∀ i v j, F.mass i (v,j) = g i v * d i j) :
    ∃ w, IronedValues F w ∧ Optimum F Q (allocate Q w) (charges (allocate Q w)) := by
  let u := fun i v => level v - Optimal.tailMass (g i) v / g i v
  have hg (i : I) (v) : 0 < g i v := by
    have e := F.pos i (v,0)
    rw [h] at e
    exact pos_of_mul_pos_left e (hd i 0).le
  choose z hz using fun i => Optimal.ironing_exists (hg i) (u i)
  let w : I → Menu r k := fun i t => z i t.1
  have hw : IronedValues F w := by
    intro i j
    have eq : column (scores F i) j = u i := by
      funext v
      simp only [scores, score, column, h, Optimal.tailMass, ← sum_mul,
        mul_div_mul_right _ _ (hd i j).ne', u]
    rw [eq, show column (F.mass i) j = fun v => g i v * d i j from funext (fun v => h i v j)]
    exact scale (hd i j).le (hz i)
  exact ⟨w,hw,optimal hq hw (fun _ _ _ _ _ => le_rfl)⟩

end
end Vohra.Capacity.Columns
