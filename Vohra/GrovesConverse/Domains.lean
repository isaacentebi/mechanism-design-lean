module

public import Vohra.GrovesConverse.Charges
public import Vohra.IC.Connected
public import Vohra.IC.Chords

@[expose] public section

/-! Page 80. The relevant convexity is that of each bidder's
valuation vectors at fixed opponents. Taking midpoints up to a
common additive constant already suffices. -/

namespace Vohra.GrovesConverse
open Efficiency Function IC
noncomputable section

variable {T A I : Type} {v : T → A → ℝ} {g : T → A} {p q : T → ℝ}

def Midpoints (v : T → A → ℝ) :=
  ∀ s t, ∃ m c, ∀ a, 2 * v m a = v s a + v t a + c

private theorem bisect (hm : Midpoints v) (hp : Honest (table v g) p)
    (hq : Honest (table v g) q) (s t : T) (n : ℕ) :
    2^n * (p t - q t - (p s - q s)) ≤
      v t (g t) - v t (g s) - (v s (g t) - v s (g s)) := by
  induction n generalizing s t with
  | zero =>
    simp only [Honest,table] at hp hq
    norm_num
    linarith [hp t s,hq s t]
  | succ n ih =>
    obtain ⟨m,c,h⟩ := hm s t
    rw [pow_succ]
    linarith [ih s m,ih m t,h (g s),h (g m),h (g t)]

/-- For any quasilinear private-value rule, if the possible valuation
vectors contain every pairwise midpoint up to an additive constant,
any two truthful price schedules differ by a constant. -/
theorem midpoint_revenue (hm : Midpoints v) : RevenueEquivalent (table v g) := by
  intro p q hp hq
  have bound (s t : T) : p t - q t ≤ p s - q s := by
    by_contra! h
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt
      ((v t (g t) - v t (g s) - (v s (g t) - v s (g s))) /
        (p t - q t - (p s - q s))) (by norm_num : (1:ℝ) < 2)
    exact (bisect hm hp hq s t n).not_gt ((div_lt_iff₀ (sub_pos.mpr h)).mp hn)
  rcases isEmpty_or_nonempty T with ht | hne
  · exact ⟨0,fun s => isEmptyElim s⟩
  let t := Classical.choice hne
  exact ⟨p t-q t,fun s => by linarith [bound s t,bound t s]⟩

/-- A convex range of real valuation vectors contains the average
of any two realizable vectors, even without adding a constant. -/
theorem convex_midpoints (hc : Convex ℝ (Set.range v)) : Midpoints v := by
  intro s t
  obtain ⟨m,hm⟩ := hc (Set.mem_range_self s) (Set.mem_range_self t)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  refine ⟨m,0,fun a => ?_⟩
  have h := congrFun hm a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  linarith

/-- On a connected type space with continuous private values for
each of finitely many reached outcomes, truthful prices for a fixed
rule differ by a constant even if infinitely many other outcomes exist. -/
theorem connected [TopologicalSpace T] [ConnectedSpace T] (hf : (Set.range g).Finite)
    (hv : ∀ a ∈ Set.range g, Continuous (fun t => v t a)) :
    RevenueEquivalent (table v g) := by
  let _ := hf.fintype
  let V (t : T) (a : Set.range g) := v t a.val
  exact connected_revenue (v := V) (g := Set.rangeFactorization g)
    Set.rangeFactorization_surjective (fun a => hv a.val a.property)

variable [DecidableEq I] {V : I → T → A → ℝ} {G : (I → T) → A}
    {B : I → (I → T) → ℝ}

/-- If each bidder has a convex set of real private valuation vectors,
any two dominant-strategy truthful charges for the same quasilinear
rule differ for each bidder by a term depending only on the others. -/
theorem convex_unique (hc : ∀ i, Convex ℝ (Set.range (V i))) :
    UniqueDifferences V G :=
  fun i _ => midpoint_revenue (convex_midpoints (hc i))

/-- For an efficient allocation to finitely many quasilinear private-value
agents with convex valuation ranges and unrestricted real transfers,
honesty is weakly dominant exactly when the charges are Groves payments. -/
theorem convex_iff [Fintype I] (hg : Efficient V G)
    (hc : ∀ i, Convex ℝ (Set.range (V i))) :
    DSIC V G B ↔ IsGroves V G B :=
  dsic_iff hg (convex_unique hc)

/-- With finitely many quasilinear agents on a connected type space and
continuous private values, an efficient rule offering each agent only
finitely many outcomes at fixed opposing reports makes honesty weakly
dominant exactly for Groves payments. -/
theorem connected_iff [Fintype I] [TopologicalSpace T] [ConnectedSpace T]
    (hg : Efficient V G)
    (hf : ∀ i r, (Set.range (fun t => G (update r i t))).Finite)
    (hv : ∀ i a, Continuous (fun t => V i t a)) :
    DSIC V G B ↔ IsGroves V G B :=
  dsic_iff hg fun i r => connected (hf i r) (fun a _ => hv i a)

end
end Vohra.GrovesConverse
