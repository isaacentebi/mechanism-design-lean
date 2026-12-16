module

public import Vohra.Budget.Cutoffs

@[expose] public section

/-! An interim Border equality has force at every profile because all
profiles have positive probability. In particular it implies actual
efficient assignment whenever the highest report is in the middle. -/

namespace Vohra.Budget
open Finset Optimal Border Function
noncomputable section

variable {T I : Type} [Fintype I] [DecidableEq I] [Fintype T] [LinearOrder T]
  {F : Prior I T} {f q : T → ℝ} {x : Rule I T}

omit [LinearOrder T] in
theorem never_wins (hx : Feasible x) (inter : F.interim x = fun _ => q) (r : I → T) (i : I)
    (zero : q (r i) = 0) : x r i = 0 := by
  have cmp : F.prob r * offers x i r (r i) ≤ F.interim x i (r i) :=
    single_le_sum (f := fun s => F.prob s * offers x i s (r i))
      (fun s _ => mul_nonneg (F.prob_pos s).le (hx.1 _ _)) (mem_univ r)
  rw [inter] at cmp
  simp only [zero, offers, update_eq_self] at cmp
  exact le_antisymm (nonpos_of_mul_nonpos_right cmp (F.prob_pos r)) (hx.1 r i)

omit [Fintype T] [LinearOrder T] [Fintype I] in
theorem tied (anon : Anonymous x) (r : I → T) {i j : I} (e : r i = r j) :
    x r i = x r j := by
  have fixed : r ∘ Equiv.swap i j = r := by
    funext l
    by_cases h : l = i
    · simp [h, e]
    by_cases k : l = j
    · simp [k, e]
    simp [Equiv.swap_apply_of_ne_of_ne h k]
  have h := congrFun (congrFun (anon (Equiv.swap i j)) r) i
  simpa [relabel, fixed] using h.symm

/-- Under i.i.d. full support, every feasible one-object lottery with a common interim rule filling a tail must put all probability on that tail at every profile with a report there. -/
theorem Tight.profile (law : Common F f) (hx : Feasible x) (inter : F.interim x = fun _ => q)
    {t : T} (h : Tight (Fintype.card I) f q t) (r : I → T) (hit : ∃ i, t ≤ r i) :
    ∑ i with t ≤ r i, x r i = 1 := by
  let k := univ.filter (fun z : I × T => z.2 ∈ tail t)
  let w (_ : I) (j : T) : ℝ := if t ≤ j then 1 else 0
  have mem (i : I) (j : T) : (i, j) ∈ k ↔ j ∈ tail t := by simp [k]
  have same : ∀ i, F.mass i = f := law
  have left : F.weighted w x = (Fintype.card I : ℝ) * mass f q (tail t) := by
    rw [F.weighted_eq, inter]
    simp [w, same, mass, tail, mul_ite, ite_mul, sum_filter]
  have right : ∑ s ∈ LP.Transport.sources pair k, F.prob s =
      1 - (outside f (tail t))^Fintype.card I := by
    rw [hit_probability F k (fun _ => tail t) mem]
    simp [same]
  have eq : F.weighted w x = ∑ s ∈ LP.Transport.sources pair k, F.prob s :=
    (left.trans h).trans right.symm
  let Z (s : I → T) := ∑ i with t ≤ s i, x s i
  have one (s : I → T) : Z s ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hx.1 s i)).trans (hx.2 s)
  have val (s : I → T) : ∑ i, w i (s i) * x s i = Z s := by
    simp [Z, w, ite_mul, sum_filter]
  have upper (s : I → T) (_ : s ∈ univ) :
      F.prob s * Z s ≤ if ∃ i, t ≤ s i then F.prob s else 0 := by
    split
    · exact mul_le_of_le_one_right (F.prob_pos _).le (one _)
    · rename_i h
      push Not at h
      simp [Z, sum_filter, fun i => not_le.mpr (h i)]
  unfold Prior.weighted LP.Transport.sources at eq
  simp only [val, sum_filter, pair, show ∀ z, z ∈ k ↔ t ≤ z.2 from fun z => by simp [k]] at eq
  have e := (sum_eq_sum_iff_of_le upper).mp eq r (mem_univ r)
  rw [ite_eq_left hit] at e
  exact (mul_left_cancel₀ (F.prob_pos r).ne') (e.trans (mul_one _).symm)

def EfficientAt (x : Rule I T) (r : I → T) (t : T) :=
  (∑ i with r i = t, x r i = 1) ∧ (∀ i, r i ≠ t → x r i = 0) ∧
  (∀ i, r i = t → x r i = 1 / ((univ.filter fun j => r j = t).card : ℝ))

/-- With independent draws from a common finite full-support law, a feasible anonymous lottery
whose common interim rule fills an upper tail splits the whole item equally among the highest
bidders whenever their report is the lowest type in that tail. -/
theorem Tight.efficient_at (law : Common F f) (hx : Feasible x) (anon : Anonymous x)
    (inter : F.interim x = fun _ => q) {t : T} (h : Tight (Fintype.card I) f q t)
    (r : I → T) (high : ∀ i, r i ≤ t) (hit : ∃ i, r i = t) : EfficientAt x r t := by
  let W := univ.filter (fun i => r i = t)
  have he : (univ.filter fun i => t ≤ r i) = W := by
    ext i
    simp only [W, mem_filter, mem_univ, true_and]
    exact ⟨le_antisymm (high i), fun e => e.ge⟩
  have eq : ∑ i ∈ W, x r i = 1 := by
    rw [← he]
    exact h.profile law hx inter r (hit.imp fun _ e => e.ge)
  refine ⟨eq, ?_, ?_⟩
  · intro i ne
    have e : i ∉ W := by simpa [W]
    have cmp : ∑ j ∈ insert i W, x r j ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hx.1 _ _)).trans (hx.2 r)
    rw [sum_insert e, eq] at cmp
    exact le_antisymm (by linarith) (hx.1 _ _)
  · intro i hi
    have n : (W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (card_pos.mpr ⟨i, by simp [W, hi]⟩).ne'
    have same : ∑ j ∈ W, x r j = ∑ _ ∈ W, x r i := sum_congr rfl fun j hj =>
      tied anon r ((mem_filter.mp hj).2.trans hi.symm)
    rw [eq, sum_const, nsmul_eq_mul] at same
    exact (eq_div_iff n).mpr ((mul_comm _ _).trans same.symm)

def value {m : ℕ} (i : Fin m) : ℝ := (i.val : ℝ) + 1

theorem values_strict {m : ℕ} : StrictMono (value (m := m)) := by
  intro i j ij
  exact add_lt_add_left (Nat.cast_lt.mpr ij) 1

theorem values_positive {m : ℕ} (i : Fin m) : 0 < value i := by
  unfold value
  positivity

theorem values_step {m : ℕ} : UnitSteps (value (m := m)) := by
  intro i hi
  let j : Fin m := ⟨i.val + 1, by omega⟩
  have le : nextType i ≤ j := next_le (show i < j from Nat.lt_succ_self _)
  have e : (nextType i).val = i.val + 1 := by change (nextType i).val ≤ i.val + 1 at le; omega
  simp [value, e]

/-- For n ≥ 1 independent draws of values 1 through m with common positive nonincreasing masses and
nonincreasing ratios of mass strictly above each type to its own mass, an anonymous one-item optimum
under Bayesian truthfulness, nonnegative interim payoffs and a common nonnegative hard budget
excludes negative corrected scores and splits the item equally among the highest bids if their score
is positive and their type precedes the first maximizer of the adjusted upper-tail average. -/
theorem vohra_6_3_1 {m : ℕ} [NeZero m] [Nonempty I] {F : Prior I (Fin m)} {f : Fin m → ℝ}
    (law : Common F f) (dec : Antitone f) (hazard : Antitone (fun t => tailMass f t / f t))
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ q η r k s x, Solves (Fintype.card I) f value b q ∧
      Cutoffs (Fintype.card I) f value b η r k s q ∧
      Anonymous x ∧ F.interim x = (fun _ => q) ∧ Maximizes F value b x (collect I value q) ∧
      F.expected (collect I value q) = Fintype.card I * payoff f (virtual f value) q ∧
      (∀ a i, a i < r → x a i = 0) ∧
      ∀ a t, t < k → 0 < corrected f value η t → (∀ i, a i ≤ t) → (∃ i, a i = t) →
        EfficientAt x a t := by
  have reg := hazard_regular law.positive values_strict values_step hazard
  obtain ⟨q, η, r, k, s, x, opt, c, anon, inter, best, earned⟩ :=
    budget_auction law values_strict values_positive values_step hb dec reg
  refine ⟨q, η, r, k, s, x, opt, c, anon, inter, best, earned, ?_, ?_⟩
  · exact fun a i lt => never_wins best.1.feasible inter a i (c.excluded _ lt)
  · intro a t lt p high hit
    have strict := corrected_strict law.positive dec c.cert.nonneg reg
    have tight := c.cert.fills law.positive values_step strict lt.le
      (by rw [score, ite_eq_left lt]; exact p)
    exact tight.efficient_at law best.1.feasible anon inter a high hit

end
end Vohra.Budget
