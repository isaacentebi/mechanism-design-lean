module

public import Vohra.Ascending.Convergence
public import Vohra.Ascending.Relaxation
public import Mathlib.Topology.Order.Lattice

@[expose] public section

/-! The projected CAP3 subgradient iteration. Normalize the empty-bundle
coordinate to zero and truncate negative prices at zero, so that each
round solves exactly the relaxation of page 101. -/

namespace Vohra.Ascending.Projected
open Finset Filter Topology Lagrange Relaxation Efficiency.Packages
noncomputable section

abbrev Vector (I B : Type) := I × B → ℝ

variable {I A B : Type}

def table (p : Vector I B) (i : I) (x : B) := p (i,x)

@[simp] theorem flat_table (q : Vector I B) : flat (table q) = q := rfl
@[simp] theorem table_flat (q : I → B → ℝ) : table (flat q) = q := rfl

def domain (e : B) : Set (Vector I B) := {q | Normal e (table q)}

def update [DecidableEq B] (e : B) (p g : Vector I B) (δ : ℝ) (ix : I × B) : ℝ :=
  if ix.2 = e then 0 else projected p g δ ix

theorem update_valid [DecidableEq B] (e : B) (p g : Vector I B) (δ : ℝ) :
    update e p g δ ∈ domain e := by
  refine ⟨?_, fun i => by simp [update, table]⟩
  intro i x
  unfold table update
  split
  · exact le_rfl
  · exact le_max_right _ _

variable [Fintype I] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
  {m : A → I → B} {e : B} {v : I → B → ℝ}

def cost (m : A → I → B) (v : I → B → ℝ) (p : Vector I B) := bound m v (table p)

theorem continuous_cost (m : A → I → B) (v : I → B → ℝ) : Continuous (cost m v) := by
  have buyer (i : I) : Continuous (fun q : Vector I B => surplus v (table q) i) :=
    Continuous.finset_sup'_apply (f := fun x (q : Vector I B) => v i x - q (i,x)) univ_nonempty
      (fun x _ => continuous_const.sub (continuous_apply _))
  have seller : Continuous (fun q : Vector I B => revenue m (table q)) :=
    Continuous.finset_sup'_apply (f := fun a (q : Vector I B) => ∑ i, q (i, m a i)) univ_nonempty
      (fun a _ => continuous_finsetSum _ (fun _ _ => continuous_apply _))
  exact seller.add (continuous_finsetSum _ (fun i _ => buyer i))

theorem full_cost (m : A → I → B) (v : I → B → ℝ) : cost m v (flat v) = value m v univ := by
  have zero (i : I) : surplus v v i = 0 := by
    obtain ⟨x, d⟩ := demand_exists v v i
    exact (Eq.symm d).trans (sub_self _)
  simp [cost, bound, revenue, zero]

theorem best (m : A → I → B) (hv : Normal e v) (q : Vector I B) (hq : q ∈ domain e) :
    cost m v (flat v) ≤ cost m v q := by
  rw [full_cost]
  exact weak m hv hq

variable [DecidableEq B] {δ : ℕ → ℝ} {p : ℕ → Vector I B} {a : ℕ → A} {b : ℕ → I → B}

structure Process (m : A → I → B) (e : B) (v : I → B → ℝ) (δ : ℕ → ℝ)
    (p : ℕ → Vector I B) (a : ℕ → A) (b : ℕ → I → B) : Prop where
  start : p 0 = 0
  response : ∀ t, Bundle.Round m v (table (p t)) (a t) (b t)
  next : ∀ t, p (t+1) = update e (p t) (imbalance m (a t) (b t)) (δ t)

/-- On a nonempty finite assignment and bundle space the projected
price rule admits a path from zero for every given sequence of increments. -/
theorem exists_process (m : A → I → B) (e : B) (v : I → B → ℝ) (δ : ℕ → ℝ) :
    ∃ p a b, Process m e v δ p a b := by
  choose sell bid good using (fun q => Bundle.round_exists m v (table q))
  let p : ℕ → Vector I B := Nat.rec 0 fun t q =>
    update e q (imbalance m (sell q) (bid q)) (δ t)
  exact ⟨p, fun t => sell (p t), fun t => bid (p t), rfl, fun t => good _, fun _ => rfl⟩

theorem Process.valid (h : Process m e v δ p a b) (t : ℕ) : p t ∈ domain e := by
  cases t with
  | zero => rw [h.start]; exact normal_zero e
  | succ t => rw [h.next]; exact update_valid _ _ _ _

theorem Process.descent (h : Process m e v δ p a b) (steps : Steps δ) :
    Descent (domain e) (cost m v) p (fun n => imbalance m (a n) (b n)) δ (Fintype.card (I × B)) := by
  refine ⟨steps, h.valid, ?_, ?_, ?_⟩
  · intro n
    have le (ix : I × B) (_ : ix ∈ univ) : (imbalance m (a n) (b n) ix)^2 ≤ 1 := by
      unfold imbalance
      split_ifs <;> norm_num
    simpa [square] using sum_le_sum le
  · intro n q _
    exact Relaxation.subgradient (h.response n) (table q)
  · intro n q hq
    rw [h.next]
    apply sum_le_sum
    rintro ⟨i,x⟩ _
    unfold update
    change Normal e (table q) at hq
    by_cases empty : x = e
    · subst x
      have zero : q (i,e) = 0 := hq.empty i
      rw [ite_eq_left rfl, zero, sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [ite_eq_right empty]
      exact clip_sq _ (hq.nonneg i x)

omit [Fintype A] [Nonempty A] [Fintype I] [Fintype B] [Nonempty B] [DecidableEq B] in
private theorem bounded_steps (steps : Steps δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, δ t ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (steps.vanishes.eventually_lt_const zero_lt_one)
  have nn := sum_nonneg (s := range N) (fun t _ => (steps.positive t).le)
  refine ⟨1 + ∑ t ∈ range N, δ t, by linarith, fun t => ?_⟩
  rcases le_or_gt N t with le | lt
  · linarith [hN t le]
  · have cmp := single_le_sum (f := δ) (fun j _ => (steps.positive j).le) (mem_range.mpr lt)
    linarith

/-- In a finite market with nonnegative values and zero value for nothing, projected prices
starting at zero and updated from optimal supply and demand with positive steps tending to
zero whose sum diverges stay in one compact set of nonnegative quotes with the empty bundle
free. -/
theorem Process.box (h : Process m e v δ p a b) (hv : Normal e v) (steps : Steps δ) :
    ∃ K, IsCompact K ∧ K ⊆ domain e ∧ ∀ t, p t ∈ K := by
  obtain ⟨C, nn, cap⟩ := bounded_steps steps
  let upper : Vector I B := fun ix => if ix.2 = e then 0 else v ix.1 ix.2 + C
  have nonneg : 0 ≤ upper := by
    rintro ⟨i,x⟩
    change 0 ≤ if x = e then (0 : ℝ) else v i x + C
    split
    · exact le_rfl
    · exact add_nonneg (hv.nonneg i x) nn
  refine ⟨Set.Icc 0 upper, isCompact_Icc, ?_, ?_⟩
  · intro q hq
    exact ⟨fun i x => hq.1 (i,x), fun i => le_antisymm
      ((hq.2 (i,e)).trans_eq (by simp [upper])) (hq.1 (i,e))⟩
  · intro t
    have norm : Normal e (table (p t)) := h.valid t
    refine ⟨fun ix => norm.nonneg ix.1 ix.2, ?_⟩
    clear norm
    induction t with
    | zero => rwa [h.start]
    | succ t ih =>
      rw [h.next]
      rintro ⟨i,x⟩
      by_cases empty : x = e
      · simp [update, upper, empty]
      simp only [update, upper, empty, ite_false, projected]
      refine max_le ?_ (add_nonneg (hv.nonneg i x) nn)
      have old : p t (i,x) ≤ v i x + C := by simpa [upper, empty] using ih (i,x)
      have pos := steps.positive t
      by_cases asked : b t i = x
      · have d : v i (b t i) - p t (i,b t i) = surplus v (table (p t)) i :=
          (h.response t).buyers i
        rw [asked] at d
        have le := surplus_nonneg hv (show Normal e (table (p t)) from h.valid t) i
        simp only [shift, imbalance, asked, ite_true]
        split <;> linarith [cap t]
      · simp only [shift, imbalance, asked, ite_false]
        split <;> linarith

/-- On any finite normalized nonnegative bundle market, the projected
subgradient adjustments from zero converge in dual value to efficient
welfare for vanishing positive increments of divergent sum. -/
theorem values (hv : Normal e v) (steps : Steps δ) (h : Process m e v δ p a b) :
    Tendsto (fun n => bound m v (table (p n))) atTop (𝓝 (value m v univ)) := by
  obtain ⟨K, compact, sub, inside⟩ := h.box hv steps
  rw [← full_cost m v]
  exact (h.descent steps).values (show flat v ∈ domain e from hv) (best m hv)
    (continuous_cost m v) compact sub inside

/-- With square-summable steps as well, the prices themselves converge
to one normalized optimal DP3 vector, regardless of demand and supply ties. -/
theorem prices (hv : Normal e v) (steps : Steps δ) (h : Process m e v δ p a b)
    {s : ℝ} (sq : Tendsto (fun n => ∑ j ∈ range n, (δ j)^2) atTop (𝓝 s)) :
    ∃ q, Normal e (table q) ∧ Tendsto p atTop (𝓝 q) ∧
      Optimal m v (surplus v (table q)) (revenue m (table q)) (table q) := by
  obtain ⟨K, compact, sub, inside⟩ := h.box hv steps
  obtain ⟨q, hq, eq, lim⟩ := (h.descent steps).multipliers (show flat v ∈ domain e from hv)
    (best m hv) (continuous_cost m v) compact sub inside sq
  exact ⟨q, hq, lim, (optimal_iff hv.nonneg).mpr ⟨dual m hv hq, eq.trans (full_cost m v)⟩⟩

end
end Vohra.Ascending.Projected
