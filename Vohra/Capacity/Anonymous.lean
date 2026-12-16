module

public import Vohra.Capacity.Auction
public import Vohra.Border.Anonymous

@[expose] public section

/-! Section 6.5.2. With the common law of the book, both the quantities
and payments commute with relabeling bidders. This permits calculation
of the objective from any one bidder's interim menu. -/

namespace Vohra.Capacity
open Optimal Function Border Finset
noncomputable section

variable {I : Type} {r k : ℕ} [Fintype I] [DecidableEq I]
  {Q : ℝ} {x : Rule I (Bid r k)} {F : Prior I (Bid r k)} {f : Menu r k}

omit [DecidableEq I] in
theorem allocation_anonymous (Q : ℝ) (w : Menu r k) :
    Anonymous (allocate (I := I) Q (fun _ => w)) := by
  intro e
  funext b i
  unfold relabel
  rw [anonymous, Equiv.apply_symm_apply]

omit [Fintype I] in
theorem charges_anonymous (h : Anonymous x) : Anonymous (charges x) := by
  intro e
  funext b i
  have he : offers x (e.symm i) (b ∘ e) = offers x i b := by
    funext t
    have hu : update b i t ∘ e = update (b ∘ e) (e.symm i) t := by
      simpa using update_comp_eq_of_injective b e.injective (e.symm i) t
    unfold offers
    rw [← hu]
    exact congrFun (congrFun (h e) (update b i t)) i
  simp only [relabel, charges, he, comp_apply, Equiv.apply_symm_apply]

theorem same_interim (law : Common F f) (h : Anonymous x) (i j : I) :
    F.interim x i = F.interim x j := by
  funext t
  simpa only [h (Equiv.swap i j), Equiv.symm_swap, Equiv.swap_apply_left] using
    relabel_interim law x (Equiv.swap i j) i t

/-- Under i.i.d. full-support type draws, expected total receipts from anonymous payments equal the number of bidders times the expected payment of any one bidder. -/
theorem expected_common (law : Common F f) (h : Anonymous x) (i : I) :
    F.expected x = Fintype.card I * ∑ t, f t * F.interim x i t := by
  rw [F.expected_eq, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_congr rfl
  intro j _
  rw [law j, same_interim law h j i]

/-- For finitely many independent bidders with a common full-support law on finite grids of
private integer unit values and capacities starting at 1, risk-neutral quasilinear payoffs up to
capacity and no overstating capacity, if conditional virtual values never fall in either
coordinate, allocating nonnegative divisible supply by descending nonnegative scores with envelope
charges and ties settled by higher value, higher capacity then equal shares is anonymous,
dominant-strategy truthful, ex-post voluntary and revenue-maximizing even against feasible rules
facing only adjacent downward checks on both coordinates and interim participation at zero for
type (1, 1) (6.5.11). -/
theorem iid_optimal (law : Common F f) (hq : 0 ≤ Q) (h : Monotone (score f)) :
    let a := allocate (I := I) Q (fun _ => score f)
    Anonymous a ∧ Anonymous (charges a) ∧ Optimum F Q a (charges a) ∧
      ∀ i, F.expected (charges a) =
        Fintype.card I * ∑ t, f t * score f t * F.interim a i t := by
  intro a
  have ha : Anonymous a := allocation_anonymous _ _
  have eq : scores F = fun _ => score f := funext fun i => congrArg score (law i)
  have ho := optimal F hq (by rw [eq]; exact fun _ => h)
  rw [eq] at ho
  refine ⟨ha,charges_anonymous ha,ho,fun i => ?_⟩
  have hf (t) : 0 < f t := by rw [← law i]; exact F.pos _ _
  rw [expected_common law (charges_anonymous ha) i, interim_charges, revenue_identity hf]

end
end Vohra.Capacity
