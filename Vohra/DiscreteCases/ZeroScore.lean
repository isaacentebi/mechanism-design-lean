module

public import Vohra.DiscreteCases.TwoBidders
public import Vohra.Polymatroid.Vertices

@[expose] public section

/-! Pages 124 and 129. With equiprobable values the low type has virtual
value zero. A low tie can therefore leave some or all of the object unsold
without reducing expected revenue. -/

namespace Vohra.DiscreteCases
open Finset Optimal Optimal.Reserve Border Polymatroid
noncomputable section

def half (_ : Bool) : ℝ := 1/2

def fair : Prior Bool Bool where
  mass _ := half
  pos _ _ := by norm_num [half]
  total _ := by norm_num [Fintype.sum_bool, half]

theorem common : Common fair half := fun _ => rfl

/-- Equiprobable values 1 and 2 have virtual values 0 and 2. -/
theorem fair_scores : scores fair value = fun _ => vector 0 2 := by
  funext i t
  simp only [scores, virtual, tailMass, sum_filter, Fintype.sum_bool]
  cases t <;> norm_num [value, fair, half, vector, next_low, show ¬true < false by decide]

/-- With two independent equiprobable values 1 and 2, each bidder's low
interim chance and payment are half its chance d in a low tie, and its high
interim chance and payment are 3/4 and (3-d)/2. -/
theorem fair_interim (d : ℝ) (i : Bool) :
    fair.interim (lottery d) i = vector (d/2) (3/4) ∧
    fair.interim (bill d) i = vector (d/2) ((3-d)/2) := by
  constructor <;> funext t <;> cases t <;>
    norm_num [lottery, bill, interim_rule, fair, half, vector] <;> ring

/-- With two independent equiprobable values 1 and 2, the expected
envelope revenue is 3/2 regardless of the low-tie chance. -/
theorem fair_revenue (d : ℝ) : fair.expected (bill d) = 3/2 := by
  simp only [Prior.expected_eq, fun i => (fair_interim d i).2]
  norm_num [Fintype.sum_bool, fair, half, vector]
  ring

/-- For two bidders maximizing expected value minus payment with independent equiprobable private
values 1 and 2, giving each any common chance in [0,1/2] in a low tie and otherwise awarding one
object to high reports with fair ties and envelope charges is truthful and voluntary at every
profile and earns the Bayesian truthful maximum 3/2 with interim participation at zero. -/
theorem fair_optimal {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1/2) :
    OptimalAuction fair value (lottery d) (bill d) ∧ fair.expected (bill d) = 3/2 := by
  obtain ⟨hf, hi, hr⟩ := truthful hd hu
  have best := optimal_full fair_scores le_rfl (by norm_num)
  refine ⟨⟨hf, hi, hr, hi.bic fair, hr.interim fair, ?_⟩, fair_revenue d⟩
  intro y z hy hz hzr
  exact (best.2.2.2.2.2 y z hy hz hzr).trans_eq
    ((fair_revenue _).trans (fair_revenue _).symm)

/-- When two risk-neutral bidders independently value one object at 1 or 2 with equal chances and
receive value minus payment, withholding in low ties or sharing them equally while favoring high
reports with fair ties and charging envelope prices gives different interim chances and the same
revenue maximum of 3/2 among Bayesian truthful auctions with interim participation at zero. -/
theorem nonunique :
    OptimalAuction fair value (lottery 0) (bill 0) ∧
    OptimalAuction fair value (lottery (1/2)) (bill (1/2)) ∧
    fair.expected (bill 0) = 3/2 ∧ fair.expected (bill (1/2)) = 3/2 ∧
    ∀ i, fair.interim (lottery 0) i = vector 0 (3/4) ∧
      fair.interim (lottery (1/2)) i = vector (1/4) (3/4) ∧
      fair.interim (lottery 0) i ≠ fair.interim (lottery (1/2)) i := by
  obtain ⟨left, p⟩ := fair_optimal le_rfl (by norm_num)
  obtain ⟨right, q⟩ := fair_optimal (by norm_num) le_rfl
  refine ⟨left, right, p, q, fun i => ?_⟩
  rw [(fair_interim _ i).1, (fair_interim _ i).1]
  norm_num
  intro h
  have := congrFun h false
  norm_num [vector] at this

private theorem low_tail : tail false = univ := by decide
private theorem high_tail : tail true = {true} := by decide
private theorem low_outside : outside half (tail false) = 0 := by
  rw [outside, low_tail, compl_univ, sum_empty]
private theorem other_type : ({true} : Finset Bool)ᶜ = {false} := by decide

/-- With two equiprobable types and two bidders, Border's two upper tails
bound the high chance by 3/4 and the sum of both chances by 1. -/
theorem tails (q : Bool → ℝ) :
    TailBounds 2 half q ↔ q true ≤ 3/4 ∧ q false + q true ≤ 1 := by
  simp only [TailBounds, Bool.forall_bool, low_outside]
  norm_num [low_tail, high_tail, mass, outside,
    other_type, half, Fintype.sum_bool]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

theorem fair_payoff (q : Bool → ℝ) : payoff half (vector 0 2) q = q true := by
  norm_num [payoff, half, vector, Fintype.sum_bool]

theorem fair_region {q : Bool → ℝ} (h : 0 ≤ q false) (k : q false ≤ 1/4)
    (u : q true = 3/4) : q ∈ region 2 half := by
  refine ⟨⟨?_, (tails q).mpr ⟨u.le, by linarith⟩⟩, ?_⟩
  · intro t
    cases t <;> linarith
  · intro t s hts
    cases t <;> cases s <;> simp [show ¬true ≤ false by decide] at *
    linarith

/-- For one object and two bidders with independent equiprobable values 1 and 2, common nonnegative
nondecreasing interim chances satisfying both upper-tail bounds maximize expected virtual surplus
exactly when the high chance is 3/4 and the low chance lies between 0 and 1/4 inclusive (OPT6). -/
theorem opt6_iff (q : Bool → ℝ) :
    (q ∈ region 2 half ∧ ∀ x ∈ region 2 half,
      payoff half (vector 0 2) x ≤ payoff half (vector 0 2) q) ↔
      0 ≤ q false ∧ q false ≤ 1/4 ∧ q true = 3/4 := by
  simp only [fair_payoff]
  constructor
  · rintro ⟨hq, best⟩
    obtain ⟨h, k⟩ := (tails _).mp hq.1.2
    have lb : 3/4 ≤ q true := best (vector 0 (3/4)) (fair_region le_rfl (by norm_num [vector]) rfl)
    exact ⟨hq.1.1 _, by linarith, h.antisymm lb⟩
  · rintro ⟨h, k, u⟩
    refine ⟨fair_region h k u, ?_⟩
    intro x hx
    exact ((tails x).mp hx.1.2).1.trans_eq u.symm

/-- For two risk-neutral bidders with independent equiprobable private values 1 and 2 and payoffs
equal to value minus payment, a common pair of interim chances occurs in a dominant-strategy
truthful, ex-post voluntary one-object lottery maximizing revenue among Bayesian truthful auctions
with unrestricted charges, optional withholding and interim participation at zero exactly when the
low chance is in [0,1/4] and the high chance is 3/4. -/
theorem optimal_interim_iff (q : Bool → ℝ) :
    (∃ x p, OptimalAuction fair value x p ∧ (∀ i, fair.interim x i = q)) ↔
      0 ≤ q false ∧ q false ≤ 1/4 ∧ q true = 3/4 := by
  constructor
  · rintro ⟨x, p, best, same⟩
    have mono : Monotone q := by
      rw [← same false]
      exact (bic_monotone increasing).mp ⟨p, best.2.2.2.1⟩ false
    have ok := (border_tails common mono).mp ⟨x, best.1, funext same⟩
    obtain ⟨h, k⟩ := (tails q).mp (by simpa using ok.2)
    obtain ⟨alt, rev⟩ := fair_optimal le_rfl (by norm_num)
    have lb := best.2.2.2.2.2 _ _ alt.1 alt.2.2.2.1 alt.2.2.2.2.1
    rw [rev] at lb
    have ub := revenue_bound best.2.2.2.1 best.2.2.2.2.1
    rw [Prior.weighted_eq, fair_scores] at ub
    simp only [same] at ub
    norm_num [fair, half, Fintype.sum_bool, vector] at ub
    change fair.expected p ≤ 2 * q true at ub
    exact ⟨ok.1 _, by linarith, by linarith⟩
  · rintro ⟨h, k, u⟩
    refine ⟨_, _, (fair_optimal (d := 2*q false) (by linarith) (by linarith)).1, ?_⟩
    intro i
    rw [(fair_interim _ i).1]
    funext t
    cases t <;> simp [vector, u]

/-- For two equiprobable values 1 and 2 and two bidders, the tail starting
at the zero virtual value is slack at one optimum and tight at another. -/
theorem zero_tail (i : Bool) :
    scores fair value i false = 0 ∧
    2 * mass half (fair.interim (lottery 0) i) (tail false) <
      1 - outside half (tail false)^2 ∧
    2 * mass half (fair.interim (lottery (1/2)) i) (tail false) =
      1 - outside half (tail false)^2 := by
  rw [fair_scores, (fair_interim _ i).1, (fair_interim _ i).1]
  rw [low_outside]
  norm_num [mass, low_tail, Fintype.sum_bool, vector, half]

/-- For one object and two bidders with independent equiprobable values 1 and 2, using the extreme
interim chances (0, 3/4) as priorities and splitting top ties equally produces chances (1/4, 3/4) if
zero priorities qualify and recovers (0, 3/4) if they do not. -/
theorem priority_zero (i : Bool) :
    Quasi 2 half (vector 0 (3/4)) ∧
    chances fair (vector 0 (3/4)) i = vector (1/4) (3/4) ∧
    chances fair (vector 0 (3/4)) i ≠ vector 0 (3/4) ∧
    chances fair (priority (vector 0 (3/4))) i = vector 0 (3/4) := by
  have q : Quasi 2 half (vector 0 (3/4)) := by
    refine ⟨fair_region le_rfl (by norm_num [vector]) rfl, ?_⟩
    intro r hr
    cases r
    · exact (lt_irrefl (0:ℝ) hr.1).elim
    · norm_num [high_tail, mass, outside, other_type, vector, half]
  have same : chances fair (vector 0 (3/4)) i = vector (1/4) (3/4) := by
    rw [chances, sale, award_vector le_rfl (by norm_num), (fair_interim _ i).1]
    norm_num
  refine ⟨q, same, ?_, Quasi.realize common (by simpa using q) i⟩
  rw [same]
  intro h
  have := congrFun h false
  norm_num [vector] at this

end
end Vohra.DiscreteCases
