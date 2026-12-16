module

public import Vohra.Border.Blocks

@[expose] public section

/-! Section 6.3. A budget can make the usual maximal charges infeasible
for a fixed allocation. We can replace the allocation by a smaller one
whose envelope charges reproduce the positive part of the old payments. -/

namespace Vohra.Budget
open Finset Optimal Border IC
noncomputable section

variable {T : Type} [Fintype T] [LinearOrder T]

def cumul (d : T → ℝ) (i : T) := ∑ j with j ≤ i, d j

def bill (v q : T → ℝ) := ∑ j, v j * rise q j

theorem cumul_rise (q : T → ℝ) : cumul (rise q) = q :=
  funext fun i => drop_total (T := Tᵒᵈ) q i

theorem rise_cumul (d : T → ℝ) : rise (cumul d) = d := by
  funext i
  let k : T := nextType (T := Tᵒᵈ) i
  change cumul d i - (if k < i then cumul d k else 0) = d i
  have e : (univ.filter fun j => j ≤ i) = insert i (univ.filter fun j => j < i) := by
    ext j
    simp [le_iff_eq_or_lt]
  rw [cumul, e, sum_insert (by simp)]
  split
  · rename_i h
    have e' : (univ.filter fun j => j < i) = univ.filter fun j => j ≤ k := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun l => next_le (T := Tᵒᵈ) l, fun l => l.trans_lt h⟩
    rw [e', cumul, add_sub_cancel_right]
  · rename_i h
    have e' : (univ.filter fun j => j < i) = ∅ := by
      exact eq_empty_of_forall_notMem fun j hj => h (lt_next (T := Tᵒᵈ) (mem_filter.mp hj).2)
    simp [e']

theorem cumul_mono {d : T → ℝ} (hd : ∀ i, 0 ≤ d i) : Monotone (cumul d) := by
  intro i j ij
  exact sum_le_sum_of_subset_of_nonneg
    (fun k hk => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.trans ij⟩)
    (fun k _ _ => hd k)

theorem rise_nn {q : T → ℝ} (nn : ∀ t, 0 ≤ q t) (mono : Monotone q) (i : T) :
    0 ≤ rise q i := drop_nonneg (T := Tᵒᵈ) nn (fun _ _ h => mono h) i

theorem rise_price (v q : T → ℝ) (i : T) : rise (price v q) i = v i * rise q i := by
  let k : T := nextType (T := Tᵒᵈ) i
  change price v q i - (if k < i then price v q k else 0) =
    v i * (q i - if k < i then q k else 0)
  by_cases h : k < i
  · have e : nextType k = i := le_antisymm (next_le h)
      (le_of_not_gt fun l => (lt_next h).not_ge (next_le (T := Tᵒᵈ) l))
    have step := charge_step (linear v) q k
    rw [e] at step
    simpa only [price, linear, ite_eq_left h, mul_sub] using step
  · have e : (univ.filter fun j => j < i) = ∅ := by
      exact eq_empty_of_forall_notMem fun j hj => h (lt_next (T := Tᵒᵈ) (mem_filter.mp hj).2)
    rw [ite_eq_right h, ite_eq_right h, price_eq, e, sum_empty]
    simp

/-- On a finite ordered type set, the normalized charge is the running sum of each type’s value
times its change in allocation, starting from an allocation of zero. -/
theorem price_cumul (v q : T → ℝ) :
    price v q = cumul (fun j => v j * rise q j) := by
  rw [← funext (rise_price v q), cumul_rise]

theorem bill_eq (v q : T → ℝ) {m : T} (top : ∀ i, i ≤ m) : bill v q = price v q m := by
  rw [price_cumul]
  simp [cumul, bill, top]

variable {v q p : T → ℝ} {b : ℝ}

omit [Fintype T] in
theorem payments_mono (pos : ∀ t, 0 < v t) (mono : Monotone q)
    (ic : Honest (table (linear v) q) p) : Monotone p := by
  intro s t h
  have l := ic s t
  unfold table linear at l
  linarith [mul_le_mul_of_nonneg_left (mono h) (pos s).le]

omit [Fintype T] in
/-- With positive strictly increasing private values and truthful quasilinear payments bounded by a common budget, a binding type and every higher type pay the same and receive the same quantity. -/
theorem binding_pool (pos : ∀ t, 0 < v t) (hv : StrictMono v)
    (ic : Honest (table (linear v) q) p) (cap : ∀ t, p t ≤ b)
    {s : T} (bind : p s = b) {t : T} (le : s ≤ t) : p t = b ∧ q t = q s := by
  have mono := ic.monotone (linear_dd hv)
  have he := le_antisymm (cap t) (bind.symm.trans_le (payments_mono pos mono ic le))
  have h := ic s t
  unfold table linear at h
  exact ⟨he, le_antisymm ((mul_le_mul_iff_right₀ (pos s)).mp (by linarith)) (mono le)⟩

/-- For a nonempty finite list of strictly increasing positive values and nondecreasing quantities,
all normalized charges fit the budget exactly when the highest type’s charge does. -/
theorem bill_iff [Nonempty T] (pos : ∀ t, 0 < v t) (hv : StrictMono v)
    (mono : Monotone q) : bill v q ≤ b ↔ ∀ t, price v q t ≤ b := by
  obtain ⟨m, _, hm⟩ := exists_max_image (univ : Finset T) id univ_nonempty
  have top : ∀ i, i ≤ m := fun i => hm i (mem_univ _)
  rw [bill_eq v q top]
  exact ⟨fun h t => (payments_mono pos mono (price_IC hv mono) (top t)).trans h, fun h => h m⟩

/-- For finitely many strictly increasing positive values and nonnegative quantities, if truth
maximizes value times quantity minus payment with nonnegative payoff and every payment fits a
nonnegative budget, a nonnegative nondecreasing schedule no larger at any type has normalized
charges equal to the original payments with subsidies replaced by zero. -/
theorem normalize (pos : ∀ t, 0 < v t) (hv : StrictMono v) (hb : 0 ≤ b)
    (nn : ∀ t, 0 ≤ q t) (ic : Honest (table (linear v) q) p)
    (ir : IR (table (linear v) q) p) (cap : ∀ t, p t ≤ b) :
    ∃ a : T → ℝ, (∀ t, 0 ≤ a t) ∧ Monotone a ∧ (∀ t, a t ≤ q t) ∧
      (∀ t, price v a t = max (p t) 0) ∧ (∀ t, price v a t ≤ b) := by
  let z t := max (p t) 0
  let d t := rise z t / v t
  have mono := ic.monotone (linear_dd hv)
  have mp := payments_mono pos mono ic
  have dn (t : T) : 0 ≤ d t :=
    div_nonneg (rise_nn (fun i => le_max_right (p i) 0) (mp.max monotone_const) t) (pos t).le
  have dd (i : T) : d i ≤ rise q i := by
    apply (div_le_iff₀ (pos i)).mpr
    let k : T := nextType (T := Tᵒᵈ) i
    change z i - (if k < i then z k else 0) ≤ (q i - if k < i then q k else 0) * v i
    have nz : 0 ≤ rise q i * v i := mul_nonneg (rise_nn nn mono i) (pos i).le
    change 0 ≤ (q i - if k < i then q k else 0) * v i at nz
    by_cases h : k < i
    · have h' := ic i k
      unfold table linear at h'
      rw [ite_eq_left h, ite_eq_left h]
      rw [ite_eq_left h] at nz
      unfold z
      exact sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left (p k) 0])
        (add_nonneg nz (le_max_right _ _)))
    · have h' := ir i
      unfold table linear at h'
      rw [ite_eq_right h, ite_eq_right h, sub_zero, sub_zero]
      exact max_le (by linarith) (mul_nonneg (nn i) (pos i).le)
  have eq : price v (cumul d) = z := by
    rw [price_cumul, rise_cumul]
    exact (congrArg cumul (funext fun i => mul_div_cancel₀ (rise z i) (pos i).ne')).trans
      (cumul_rise z)
  refine ⟨cumul d, fun t => sum_nonneg fun j _ => dn j, cumul_mono dn, ?_,
    fun i => congrFun eq i, fun t => (congrFun eq t).trans_le (max_le (cap t) hb)⟩
  intro t
  exact (sum_le_sum (s := univ.filter fun j => j ≤ t) fun j _ => dd j).trans_eq
    (congrFun (cumul_rise q) t)

end
end Vohra.Budget
