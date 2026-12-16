module

public import Vohra.Correlated.Geometry
public import Vohra.IC.Bayesian

@[expose] public section

/-! Pages 131–132. Both the value of a lie and its charge are averaged using
the true type's conditional law. The first index of a charge is the report. -/

namespace Vohra.Correlated
open Finset
noncomputable section

variable {T S : Type}

/-- Private value for a chance x of receiving the good. -/
def linear (v : T → ℝ) (x : T → S → ℝ) (t r : T) (s : S) := v t * x r s

namespace Beliefs

variable [Fintype S] (f : Beliefs T S) (V : T → T → S → ℝ) (p : T → S → ℝ)

def payoff (t r : T) := f.mean t (fun s => V t r s - p r s)

def BIC : Prop := ∀ t r, f.payoff V p t r ≤ f.payoff V p t t

def IR : Prop := ∀ t, 0 ≤ f.payoff V p t t

def ZeroRent : Prop := ∀ t, f.payoff V p t t = 0

structure Extracts : Prop where
  bic : f.BIC V p
  ir : f.IR V p
  zero : f.ZeroRent V p

theorem payoff_eq (t r : T) :
    f.payoff V p t r = f.mean t (V t r) - f.mean t (p r) := by
  simp only [payoff, mean, mul_sub, sum_sub_distrib]

/-- With a common law for all own types, conditional incentive compatibility reduces to the independent interim test. -/
theorem independent_iff (μ : S → ℝ) (h : ∀ t, f.prob t = μ) :
    f.BIC V p ↔ IC.Honest (IC.interim μ V) (IC.expectedPay μ p) := by
  rw [← IC.bayesian_interim]
  simp only [BIC, payoff, mean, h, IC.Bayesian]

/-- With finite opponent states and quasilinear payoffs, truthful voluntary extraction means the expected charge for each report equals its own type's gross value and covers every type's gross value from that report. -/
theorem extracts_iff :
    f.Extracts V p ↔ ∀ r, f.mean r (p r) = f.mean r (V r r) ∧
      ∀ t, f.mean t (V t r) ≤ f.mean t (p r) := by
  constructor
  · intro h r
    refine ⟨?_, fun t => ?_⟩
    · exact (sub_eq_zero.mp ((f.payoff_eq V p r r).symm.trans (h.zero r))).symm
    · rw [← sub_nonpos, ← payoff_eq]
      exact (h.bic t r).trans_eq (h.zero t)
  intro h
  have eq : f.ZeroRent V p := fun t => by rw [payoff_eq, (h t).1, sub_self]
  refine ⟨fun t r => ?_, fun t => (eq t).ge, eq⟩
  rw [eq t, payoff_eq]
  exact sub_nonpos.mpr ((h r).2 t)

variable [Fintype T]

/-- For finite types and states with arbitrary gross values depending on type, report and state,
each type averaging value minus payment under its own conditional probabilities for every report,
unrestricted contingent charges can make honesty optimal at zero expected payoff exactly when no
mixture of other types reproduces a type’s beliefs and values its report more on average (Equation
6.12). -/
theorem extraction_iff :
    (∃ p, f.Extracts V p) ↔
      ∀ r w, f.Mixes r w → ∑ t, w t * f.mean t (V t r) ≤ f.mean r (V r r) := by
  constructor
  · rintro ⟨p,h⟩ r
    exact (f.support_iff r (fun t => f.mean t (V t r))).mp
      ⟨p r, (f.extracts_iff V p).mp h r⟩
  intro h
  have one (r : T) := (f.support_iff r (fun t => f.mean t (V t r))).mpr (h r)
  choose p hp using one
  exact ⟨p, (f.extracts_iff V p).mpr hp⟩

variable {f}

/-- If finitely many types have conditional probabilities over finite states and no type’s beliefs
are a mixture of the others, any real gross values by type, report and state admit unrestricted
contingent charges making expected value minus payment under each true type’s beliefs zero for
honesty and at most −1 for every lie. -/
theorem Cone.strict (hc : f.Cone) (V : T → T → S → ℝ) :
    ∃ p, f.Extracts V p ∧ ∀ t r, t ≠ r → f.payoff V p t r ≤ -1 := by
  classical
  let b := fun r t => f.mean t (V t r) + if t = r then 0 else 1
  have one (r : T) := (f.support_iff r (b r)).mpr (fun w h => (hc r w h).elim)
  choose p eq le using one
  have eq' (t : T) : f.mean t (p t) = f.mean t (V t t) := by simpa [b] using eq t
  have gap (t r : T) (ne : t ≠ r) : f.payoff V p t r ≤ -1 := by
    rw [payoff_eq]
    have h := le r t
    simp [b, ne] at h
    linarith
  refine ⟨p, (f.extracts_iff V p).mpr (fun r => ⟨eq' r, fun t => ?_⟩), gap⟩
  by_cases e : t = r
  · subst t
    exact (eq' r).ge
  rw [← sub_nonpos, ← payoff_eq]
  exact (gap t r e).trans (by norm_num)

/-- For finite types and states, every real gross value table permits full Bayesian extraction by unrestricted contingent charges exactly when no belief is a mixture of the other beliefs. -/
theorem cone_iff_universal (f : Beliefs T S) :
    f.Cone ↔ ∀ V, ∃ p, f.Extracts V p := by
  classical
  constructor
  · intro hc V
    obtain ⟨p,h,_⟩ := hc.strict V
    exact ⟨p,h⟩
  intro h
  let V : T → T → S → ℝ := fun t r _ => if t = r then 0 else 1
  obtain ⟨p,hp⟩ := h V
  apply (cone_iff_lotteries f).mpr
  intro t
  obtain ⟨eq,le⟩ := (f.extracts_iff V p).mp hp t
  refine ⟨p t, by simpa [V,mean] using eq, fun u ne => ?_⟩
  simpa [V,mean,ne,f.total] using le u

/-- For fixed scalar private values and finite conditional laws, every allocation of probabilities admits full Bayesian extraction by real charges exactly when every reproducing mixture satisfies the value bound separately in each opponent state. -/
theorem all_allocations_iff (f : Beliefs T S) (v : T → ℝ) :
    (∀ x : T → S → ℝ, (∀ r s, 0 ≤ x r s ∧ x r s ≤ 1) →
      ∃ p, f.Extracts (linear v x) p) ↔
    ∀ r w, f.Mixes r w → ∀ s,
      (∑ t, w t * (f.prob t s * v t)) ≤ f.prob r s * v r := by
  classical
  constructor
  · intro h r w hw s
    let x := fun (_ : T) (a : S) => if a = s then (1 : ℝ) else 0
    have ok : ∀ r a, 0 ≤ x r a ∧ x r a ≤ 1 := by
      intro r a
      unfold x
      split <;> norm_num
    have k := (f.extraction_iff _).mp (h x ok) r w hw
    simpa [linear, mean, x, mul_ite] using k
  intro h x hx
  apply (f.extraction_iff _).mpr
  intro r w hw
  have k := sum_le_sum (s := univ) (fun s _ =>
    mul_le_mul_of_nonneg_right (h r w hw s) (hx r s).1)
  rw [← LP.regroup] at k
  simpa only [mean, linear, mul_assoc] using k

end Beliefs
end
end Vohra.Correlated
