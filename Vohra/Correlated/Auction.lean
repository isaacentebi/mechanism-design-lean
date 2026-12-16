module

public import Vohra.Correlated.Extraction

@[expose] public section

/-! §6.2.6. A common prior with positive marginals defines two conditional
laws. Both bidders' allocations and charges take their own report first.
The seller can withhold the object for value zero. -/

namespace Vohra.Correlated
open Finset
noncomputable section

variable {T S : Type}

def Feasible (x : T → S → ℝ) (y : S → T → ℝ) : Prop :=
  ∀ t s, 0 ≤ x t s ∧ 0 ≤ y s t ∧ x t s + y s t ≤ 1

def best (a b : ℝ) := max 0 (max a b)

def award (a b : ℝ) : ℝ := if a < 0 then 0 else if b < a then 1 else if a = b then 1/2 else 0

private theorem award_lt {a b : ℝ} (h : a < b) :
    award a b = 0 ∧ 0 ≤ award b a ∧ award b a ≤ 1 ∧ b * award b a = best a b := by
  by_cases hb : b < 0
  · simp [award, best, hb, h.trans hb, max_eq_right h.le, max_eq_left hb.le]
  simp [award, best, h, h.not_gt, h.ne, hb, max_eq_right h.le,
    max_eq_right (not_lt.mp hb)]

/-- For any two real values, awarding the object to the highest nonnegative value with equal tie
breaking gives nonnegative shares totaling at most one and achieves the largest of zero and the two
values. -/
theorem award_spec (a b : ℝ) :
    (0 ≤ award a b ∧ 0 ≤ award b a ∧ award a b + award b a ≤ 1) ∧
      a * award a b + b * award b a = best a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · obtain ⟨eq,nn,le,e⟩ := award_lt h
    simp [eq,nn,le,e]
  · by_cases ha : a < 0
    · simp [award, best, ha, max_eq_left ha.le]
    · norm_num [award, best, ha, max_eq_right (not_lt.mp ha)]
      ring
  · obtain ⟨eq,nn,le,e⟩ := award_lt h
    have swap : best b a = best a b := by unfold best; rw [max_comm b]
    simp [eq,nn,le,e,swap]

structure Joint (T S : Type) [Fintype T] [Fintype S] where
  mass : T → S → ℝ
  nonneg : ∀ t s, 0 ≤ mass t s
  total : ∑ t, ∑ s, mass t s = 1
  rows : ∀ t, 0 < ∑ s, mass t s
  cols : ∀ s, 0 < ∑ t, mass t s

namespace Joint
variable [Fintype T] [Fintype S] (m : Joint T S)

def swap : Joint S T where
  mass s t := m.mass t s
  nonneg s t := m.nonneg t s
  total := by rw [sum_comm]; exact m.total
  rows := m.cols
  cols := m.rows

theorem swap_eq (m : Joint T T) (symm : ∀ t u, m.mass t u = m.mass u t) :
    m.swap = m := by
  cases m with
  | mk mass nonneg total rows cols =>
    have eq : (fun s t => mass t s) = mass := funext fun s => funext fun t => symm t s
    simp only [swap, eq]

def marginal (t : T) := ∑ s, m.mass t s

def belief : Beliefs T S where
  prob t s := m.mass t s / m.marginal t
  nonneg t s := div_nonneg (m.nonneg t s) (m.rows t).le
  total t := by rw [← sum_div]; exact div_self (m.rows t).ne'

def average (z : T → S → ℝ) := ∑ t, ∑ s, m.mass t s * z t s

def revenue (p : T → S → ℝ) (q : S → T → ℝ) := m.average p + m.swap.average q

def welfare (v : T → ℝ) (w : S → ℝ) (x : T → S → ℝ) (y : S → T → ℝ) :=
  m.revenue (fun t s => v t * x t s) (fun s t => w s * y s t)

def benchmark (v : T → ℝ) (w : S → ℝ) := m.average (fun t s => best (v t) (w s))

def Efficient (v : T → ℝ) (w : S → ℝ) (x : T → S → ℝ) (y : S → T → ℝ) : Prop :=
  ∀ t s, 0 < m.mass t s → v t * x t s + w s * y s t = best (v t) (w s)

structure Admissible (v : T → ℝ) (w : S → ℝ) (x : T → S → ℝ) (y : S → T → ℝ)
    (p : T → S → ℝ) (q : S → T → ℝ) : Prop where
  feasible : Feasible x y
  firstIC : m.belief.BIC (linear v x) p
  firstIR : m.belief.IR (linear v x) p
  secondIC : m.swap.belief.BIC (linear w y) q
  secondIR : m.swap.belief.IR (linear w y) q

theorem revenue_eq (p : T → S → ℝ) (q : S → T → ℝ) :
    m.revenue p q = m.average (fun t s => p t s + q s t) := by
  simp only [revenue, average, swap, mul_add, sum_add_distrib]
  rw [sum_comm (f := fun s t => m.mass t s * q s t)]

/-- For a finite joint distribution with positive marginal probabilities, the mean of any function
of both types equals the average of its conditional means given the first type, weighted by that
type’s probabilities. -/
theorem average_eq (z : T → S → ℝ) :
    m.average z = ∑ t, m.marginal t * m.belief.mean t (z t) := by
  refine sum_congr rfl fun t _ => ?_
  rw [Beliefs.mean, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  change _ = m.marginal t * (m.mass t s / m.marginal t * z t s)
  rw [← mul_assoc, mul_comm (m.marginal t), div_mul_cancel₀ _ (show m.marginal t ≠ 0 from (m.rows t).ne')]

variable {m} {v : T → ℝ} {w : S → ℝ} {x p : T → S → ℝ} {y q : S → T → ℝ}

private theorem one_bound (h : m.belief.IR (linear v x) p) :
    m.average p ≤ m.average (fun t s => v t * x t s) ∧
      (m.average p = m.average (fun t s => v t * x t s) ↔
        m.belief.ZeroRent (linear v x) p) := by
  have le (t : T) (_ : t ∈ univ) :
      m.marginal t * m.belief.mean t (p t) ≤
        m.marginal t * m.belief.mean t (linear v x t t) := by
    apply mul_le_mul_of_nonneg_left _ (m.rows t).le
    exact sub_nonneg.mp ((h t).trans_eq (m.belief.payoff_eq _ _ t t))
  rw [average_eq, average_eq]
  refine ⟨sum_le_sum le, ?_⟩
  change (∑ t, m.marginal t * m.belief.mean t (p t)) =
      (∑ t, m.marginal t * m.belief.mean t (linear v x t t)) ↔ _
  rw [sum_eq_sum_iff_of_le le]
  constructor
  · intro eq t
    rw [Beliefs.payoff_eq, sub_eq_zero]
    exact (mul_left_cancel₀ (m.rows t).ne' (eq t (mem_univ t))).symm
  · intro eq t _
    apply congrArg (m.marginal t * ·)
    exact (sub_eq_zero.mp ((m.belief.payoff_eq _ _ t t).symm.trans (eq t))).symm

/-- Under a finite common prior with positive marginals, interim participation for both risk-neutral bidders bounds revenue by the rule's welfare, with equality exactly at zero conditional rent for both. -/
theorem revenue_bound (h : m.belief.IR (linear v x) p)
    (k : m.swap.belief.IR (linear w y) q) :
    m.revenue p q ≤ m.welfare v w x y ∧
    (m.revenue p q = m.welfare v w x y ↔
      m.belief.ZeroRent (linear v x) p ∧ m.swap.belief.ZeroRent (linear w y) q) := by
  obtain ⟨a,ae⟩ := one_bound h
  obtain ⟨b,be⟩ := one_bound k
  refine ⟨add_le_add a b, ?_⟩
  rw [← ae, ← be]
  unfold welfare revenue
  constructor
  · intro eq
    constructor <;> linarith
  · rintro ⟨r,s⟩
    rw [r,s]

private theorem at_profile {a b c d : ℝ} (h : 0 ≤ c ∧ 0 ≤ d ∧ c + d ≤ 1) :
    a * c + b * d ≤ best a b := by
  have ha : a ≤ best a b := (le_max_left a b).trans (le_max_right _ _)
  have hb : b ≤ best a b := (le_max_right a b).trans (le_max_right _ _)
  calc
    _ ≤ best a b * c + best a b * d :=
      add_le_add (mul_le_mul_of_nonneg_right ha h.1) (mul_le_mul_of_nonneg_right hb h.2.1)
    _ = best a b * (c+d) := (mul_add _ _ _).symm
    _ ≤ best a b := mul_le_of_le_one_right (le_max_left _ _) h.2.2

/-- With one object, a zero seller value and a finite prior, welfare reaches the full-information bound precisely when every positive-probability profile allocates efficiently. -/
theorem welfare_bound (m : Joint T S) (v : T → ℝ) (w : S → ℝ) (h : Feasible x y) :
    m.welfare v w x y ≤ m.benchmark v w ∧
      (m.welfare v w x y = m.benchmark v w ↔ m.Efficient v w x y) := by
  let a := fun t s => v t * x t s + w s * y s t
  let b := fun t s => best (v t) (w s)
  have le (t : T) (s : S) (_ : s ∈ univ) : m.mass t s * a t s ≤ m.mass t s * b t s :=
    mul_le_mul_of_nonneg_left (at_profile (h t s)) (m.nonneg t s)
  have rows' (t : T) (_ : t ∈ univ) := sum_le_sum (le t)
  unfold welfare benchmark
  rw [revenue_eq]
  change m.average a ≤ m.average b ∧ (m.average a = m.average b ↔ _)
  refine ⟨sum_le_sum rows', ?_⟩
  unfold average
  rw [sum_eq_sum_iff_of_le rows']
  constructor
  · intro eq t s hs
    exact mul_left_cancel₀ hs.ne'
      ((sum_eq_sum_iff_of_le (le t)).mp (eq t (mem_univ t)) s (mem_univ s))
  · intro eq t _
    refine sum_congr rfl fun s _ => ?_
    rcases (m.nonneg t s).eq_or_lt with hz | pos
    · rw [← hz, zero_mul, zero_mul]
    · exact congrArg (m.mass t s * ·) (eq t s pos)

theorem Admissible.bound (h : m.Admissible v w x y p q) :
    m.revenue p q ≤ m.benchmark v w :=
  (revenue_bound h.firstIR h.secondIR).1.trans (m.welfare_bound v w h.feasible).1

/-- For two bidders maximizing expected private value minus payment under a finite common prior with
positive type marginals, if neither bidder has a belief that is a mixture of their other types’
beliefs, every feasible one-object lottery with optional withholding admits unrestricted contingent
charges making honesty optimal at zero interim payoff and earning its expected welfare. -/
theorem fixed_rule (hf : m.belief.Cone) (hg : m.swap.belief.Cone)
    (v : T → ℝ) (w : S → ℝ) (h : Feasible x y) :
    ∃ p q, m.Admissible v w x y p q ∧ m.belief.ZeroRent (linear v x) p ∧
      m.swap.belief.ZeroRent (linear w y) q ∧ m.revenue p q = m.welfare v w x y := by
  obtain ⟨p,hp,_⟩ := hf.strict (linear v x)
  obtain ⟨q,hq,_⟩ := hg.strict (linear w y)
  exact ⟨p,q,⟨h,hp.bic,hp.ir,hq.bic,hq.ir⟩,hp.zero,hq.zero,
    (revenue_bound hp.ir hq.ir).2.mpr ⟨hp.zero,hq.zero⟩⟩

/-- For two bidders maximizing expected private value minus payment under a finite common prior with
positive type marginals and no type’s beliefs a mixture of the other types’ beliefs for either
bidder, awarding one object to the highest nonnegative value with fair ties and withholding at zero
value if neither qualifies admits unrestricted contingent charges achieving full-information revenue
with Bayesian honesty and interim participation at zero. -/
theorem attain (hf : m.belief.Cone) (hg : m.swap.belief.Cone)
    (v : T → ℝ) (w : S → ℝ) :
    let a := fun t s => award (v t) (w s)
    let b := fun s t => award (w s) (v t)
    ∃ p q, m.Admissible v w a b p q ∧ m.revenue p q = m.benchmark v w := by
  intro a b
  have h : Feasible a b := fun t s => (award_spec _ _).1
  obtain ⟨p,q,ok,_,_,eq⟩ := fixed_rule hf hg v w h
  exact ⟨p,q,ok,eq.trans ((m.welfare_bound v w h).2.mpr (fun _ _ _ => (award_spec _ _).2))⟩

/-- For two bidders maximizing expected private value minus payment under a finite common prior with
positive type marginals, if neither bidder has a belief that is a mixture of their other types’
beliefs, a Bayesian truthful one-object lottery with unrestricted contingent charges, interim
participation at zero and withholding worth zero maximizes revenue exactly when every type earns
zero interim payoff and every positive-probability profile allocates efficiently. -/
theorem optimal_iff (hf : m.belief.Cone) (hg : m.swap.belief.Cone)
    (h : m.Admissible v w x y p q) :
    (∀ a b c d, m.Admissible v w a b c d → m.revenue c d ≤ m.revenue p q) ↔
      (m.belief.ZeroRent (linear v x) p ∧ m.swap.belief.ZeroRent (linear w y) q) ∧
        m.Efficient v w x y := by
  obtain ⟨a,ae⟩ := revenue_bound h.firstIR h.secondIR
  obtain ⟨b,be⟩ := m.welfare_bound v w h.feasible
  rw [← ae, ← be]
  constructor
  · intro opt
    obtain ⟨c,d,ok,eq⟩ := attain hf hg v w
    have k := opt _ _ _ _ ok
    constructor <;> linarith
  · rintro ⟨r,s⟩ _ _ _ _ ok
    rw [r,s]
    exact ok.bound

end Joint
end
end Vohra.Correlated
