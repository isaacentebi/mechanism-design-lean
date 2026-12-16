module

public import Vohra.Correlated.Auction

@[expose] public section

/-! Page 130. The two laws below have the same fair low and high marginals.
A positive mismatch charge replaces the unspecified punishment. -/

namespace Vohra.Correlated
open Finset
noncomputable section

/-- With two types and finite opponent states the cone condition means exactly that the two conditional distributions differ. -/
theorem Beliefs.binary_iff {S : Type} [Fintype S] (f : Beliefs Bool S) :
    f.Cone ↔ f.prob false ≠ f.prob true := by
  constructor
  · intro hc eq
    exact Beliefs.duplicate (by decide : false ≠ true) eq hc
  intro ne t w hw
  have mass := hw.mass
  have row := hw.2.2
  have zero := hw.2.1
  apply ne
  funext s
  specialize row s
  cases t <;> simp [zero] at mass row <;> simp [mass] at row
  · exact row.symm
  · exact row

/-- Statewise truthfulness and participation imply the corresponding interim conditions for any finite conditional laws. -/
theorem Beliefs.of_ex_post {T S : Type} [Fintype S] (f : Beliefs T S)
    {V : T → T → S → ℝ} {p : T → S → ℝ}
    (ic : ∀ s, IC.Honest (fun t r => V t r s) (fun r => p r s))
    (ir : ∀ s, IC.IR (fun t r => V t r s) (fun r => p r s)) :
    f.BIC V p ∧ f.IR V p := by
  exact ⟨fun t r => sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ic s t r) (f.nonneg t s),
    fun t => sum_nonneg fun s _ => mul_nonneg (f.nonneg t s) (ir s t)⟩

namespace Binary

def value (L H : ℝ) (t : Bool) := if t then H else L

def perfect : Joint Bool Bool where
  mass t s := if t = s then 1/2 else 0
  nonneg t s := by split <;> norm_num
  total := by norm_num [Fintype.sum_bool]
  rows t := by cases t <;> norm_num [Fintype.sum_bool]
  cols t := by cases t <;> norm_num [Fintype.sum_bool]

def iid : Joint Bool Bool where
  mass _ _ := 1/4
  nonneg _ _ := by norm_num
  total := by norm_num [Fintype.sum_bool]
  rows _ := by norm_num [Fintype.sum_bool]
  cols _ := by norm_num [Fintype.sum_bool]

theorem perfect_swap : perfect.swap = perfect :=
  perfect.swap_eq (by intro t s; simp [perfect,eq_comm])

theorem iid_swap : iid.swap = iid := rfl

/-- In both the perfectly correlated and independent fair binary examples, each type of the first
bidder has marginal probability 1/2. -/
theorem fair (t : Bool) : perfect.marginal t = 1/2 ∧ iid.marginal t = 1/2 := by
  cases t <;> norm_num [Joint.marginal,perfect,iid,Fintype.sum_bool]

theorem perfect_mean (t : Bool) (p : Bool → ℝ) : perfect.belief.mean t p = p t := by
  cases t <;> norm_num [Beliefs.mean,Joint.belief,Joint.marginal,perfect,Fintype.sum_bool]

theorem iid_mean (t : Bool) (p : Bool → ℝ) : iid.belief.mean t p = (p false + p true)/2 := by
  norm_num [Beliefs.mean,Joint.belief,Joint.marginal,iid,Fintype.sum_bool]
  ring

/-- For fair binary marginals perfect correlation satisfies the cone condition and independent draws violate it. -/
theorem geometry : perfect.belief.Cone ∧ ¬ iid.belief.Cone := by
  rw [Beliefs.binary_iff, Beliefs.binary_iff]
  refine ⟨fun h => ?_, by simp [iid,Joint.belief,Joint.marginal]⟩
  have bad := congrFun h false
  norm_num [perfect,Joint.belief,Joint.marginal,Fintype.sum_bool] at bad

def IsMaximum (m : Joint Bool Bool) (L H R : ℝ) : Prop :=
  (∃ x y p q, m.Admissible (value L H) (value L H) x y p q ∧ m.revenue p q = R) ∧
  ∀ x y p q, m.Admissible (value L H) (value L H) x y p q → m.revenue p q ≤ R

def matchShare (t s : Bool) : ℝ := if t = s then 1/2 else 0

def matchCharge (L H fee : ℝ) (t s : Bool) :=
  if t = s then value L H t / 2 else fee

theorem perfect_benchmark (L H : ℝ) :
    perfect.benchmark (value L H) (value L H) = (max 0 H + max 0 L)/2 := by
  simp [Joint.benchmark,Joint.average,perfect,value,best]
  ring

/-- With perfectly correlated fair binary values, equal chances on agreement, the winner paying the report and a positive charge on disagreement give both bidders zero truthful rent and a strict loss on every lie. -/
theorem matching (L H : ℝ) {fee : ℝ} (pos : 0 < fee) :
    let p := matchCharge L H fee
    perfect.Admissible (value L H) (value L H) matchShare matchShare p p ∧
      perfect.belief.ZeroRent (linear (value L H) matchShare) p ∧
      (∀ t r, t ≠ r → perfect.belief.payoff (linear (value L H) matchShare) p t r = -fee) ∧
      perfect.revenue p p = (H+L)/2 := by
  intro p
  let V := linear (value L H) matchShare
  have zero : perfect.belief.ZeroRent V p := by
    intro t
    rw [Beliefs.payoff,perfect_mean]
    simp [V, p, linear, matchShare, matchCharge]
    ring
  have lie (t r : Bool) (ne : t ≠ r) : perfect.belief.payoff V p t r = -fee := by
    rw [Beliefs.payoff,perfect_mean]
    simp [V,p,linear,matchShare,matchCharge,ne.symm]
  have bic : perfect.belief.BIC V p := by
    intro t r
    by_cases ne : t = r
    · subst r; exact le_rfl
    rw [zero t, lie t r ne]
    exact neg_nonpos.mpr pos.le
  have ir : perfect.belief.IR V p := fun t => (zero t).ge
  have ok : Feasible matchShare matchShare := by
    intro t s
    cases t <;> cases s <;> norm_num [matchShare]
  refine ⟨⟨ok,bic,ir,by rw [perfect_swap]; exact bic,by rw [perfect_swap]; exact ir⟩,
    zero,lie,?_⟩
  rw [Joint.revenue_eq]
  simp [p,Joint.average,perfect,matchCharge,value]
  ring

/-- When two bidders have perfectly correlated private values equally likely to be L or H with 0 ≤ L
< H and maximize expected value minus payment, the maximum revenue from one object with optional
withholding, unrestricted contingent charges, Bayesian truth and interim participation at zero is (L
+ H)/2. -/
theorem perfect_max {L H : ℝ} (low : 0 ≤ L) (high : L < H) :
    IsMaximum perfect L H ((H+L)/2) := by
  obtain ⟨ok,_,_,eq⟩ := matching L H (show (0:ℝ) < 1 by norm_num)
  refine ⟨⟨_,_,_,_,ok,eq⟩,fun _ _ _ _ h => ?_⟩
  exact h.bound.trans_eq (by rw [perfect_benchmark, max_eq_right low, max_eq_right (low.trans high.le)])

-- In a low tie d = 1/2 means sale and d = 0 means withholding.
def share (d : ℝ) (t s : Bool) : ℝ :=
  if s then (if t then 1/2 else 0) else (if t then 1 else d)

def charge (L H d : ℝ) (t s : Bool) : ℝ :=
  if s then (if t then H/2 else 0) else (if t then H - (H-L)*d else L*d)

variable {L H d : ℝ}

/-- For binary private values and any low-tie share from zero to one half, these one-object charges make honesty and participation optimal at each opponent report. -/
theorem policy (high : L < H) (nn : 0 ≤ d) (le : d ≤ 1/2) :
    let V := linear (value L H) (share d)
    let p := charge L H d
    Feasible (share d) (share d) ∧
      (∀ s, IC.Honest (fun t r => V t r s) (fun r => p r s)) ∧
      (∀ s, IC.IR (fun t r => V t r s) (fun r => p r s)) := by
  intro V p
  have k := mul_nonneg (sub_nonneg.mpr high.le) nn
  have j := mul_nonneg (sub_nonneg.mpr high.le) (show 0 ≤ 1-d by linarith)
  refine ⟨?_,?_,?_⟩
  · intro t s
    cases t <;> cases s <;> norm_num [share,nn]
    linarith
  · intro s t r
    cases s <;> cases t <;> cases r <;>
      norm_num [V,p,linear,value,share,charge] <;> linarith
  · intro s t
    cases s <;> cases t <;> norm_num [V,p,linear,value,share,charge] <;> linarith

/-- When two bidders independently draw L or H with equal probability and L < H, the specified
charges and low-tie shares 0 ≤ d ≤ 1/2 give a feasible, Bayesian truthful and interim voluntary sale
earning (3H + 2d(2L − H))/4 in expectation. -/
theorem iid_policy (high : L < H) (nn : 0 ≤ d) (le : d ≤ 1/2) :
    let p := charge L H d
    iid.Admissible (value L H) (value L H) (share d) (share d) p p ∧
    iid.revenue p p = (3*H + (2*L-H)*(2*d))/4 := by
  intro p
  obtain ⟨ok,ic,ir⟩ := policy high nn le
  obtain ⟨bic,iir⟩ := iid.belief.of_ex_post (V := linear (value L H) (share d))
    (p := charge L H d) ic ir
  refine ⟨⟨ok,bic,iir,bic,iir⟩,?_⟩
  rw [Joint.revenue_eq]
  simp [Joint.average,iid,p,charge]
  ring

private theorem virtual_bound {x p : Bool → Bool → ℝ}
    (ic : iid.belief.BIC (linear (value L H) x) p)
    (ir : iid.belief.IR (linear (value L H) x) p) :
    iid.average p ≤ iid.average (fun t s => value (2*L-H) H t * x t s) := by
  have a := ic true false
  have b := ir false
  simp only [Beliefs.payoff,iid_mean,linear,value,Bool.false_eq_true,↓reduceIte] at a b
  simp [Joint.average,iid,value]
  linarith

/-- For two independent fair binary values with 0 ≤ L < H, every feasible Bayesian truthful interim-voluntary sale earns at most three quarters of H plus a quarter of the positive part of 2L minus H. -/
theorem iid_bound (low : 0 ≤ L) (high : L < H) {x y p q : Bool → Bool → ℝ}
    (h : iid.Admissible (value L H) (value L H) x y p q) :
    iid.revenue p q ≤ (3*H + max 0 (2*L-H))/4 := by
  let v := value (2*L-H) H
  have bound : iid.revenue p q ≤ iid.welfare v v x y :=
    add_le_add (virtual_bound h.firstIC h.firstIR) (virtual_bound h.secondIC h.secondIR)
  apply (bound.trans (iid.welfare_bound v v h.feasible).1).trans_eq
  have hh : 0 ≤ H := low.trans high.le
  have k : 2*L-H ≤ H := by linarith
  simp [Joint.benchmark,Joint.average,best,v,value,iid,
    max_eq_right hh,max_eq_left k,max_eq_right k]
  ring

/-- With two fair binary bidders and mandatory sale, Bayesian truth and interim participation bound independent revenue by the common mean even when the low virtual value is negative. -/
theorem mandatory_bound (high : L < H) {x y p q : Bool → Bool → ℝ}
    (h : iid.Admissible (value L H) (value L H) x y p q)
    (sold : ∀ t s, x t s + y s t = 1) : iid.revenue p q ≤ (H+L)/2 := by
  let v := value (2*L-H) H
  have bound : iid.revenue p q ≤ iid.welfare v v x y :=
    add_le_add (virtual_bound h.firstIC h.firstIR) (virtual_bound h.secondIC h.secondIR)
  have each (t s : Bool) : v t * x t s + v s * y s t ≤ max (v t) (v s) := by
    obtain ⟨a,b,_⟩ := h.feasible t s
    apply (add_le_add (mul_le_mul_of_nonneg_right (le_max_left (v t) (v s)) a)
      (mul_le_mul_of_nonneg_right (le_max_right (v t) (v s)) b)).trans_eq
    rw [← mul_add,sold,mul_one]
  apply bound.trans
  rw [Joint.welfare,Joint.revenue_eq]
  have e : iid.average (fun t s => max (v t) (v s)) = (H+L)/2 := by
    have k : 2*L-H ≤ H := by linarith
    simp [Joint.average,iid,v,value,max_eq_left k,max_eq_right k]
    ring
  exact (sum_le_sum fun t _ => sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (each t s) (iid.nonneg t s)).trans_eq e

/-- For two bidders maximizing expected private value minus payment with equiprobable values L and H
satisfying 0 ≤ L < H, compulsory sale of one object to the highest report with fair ties attains the
same maximum (L + H)/2 under independence and perfect correlation among mandatory sales with
unrestricted contingent charges, Bayesian truth and interim participation at zero. -/
theorem mandatory (low : 0 ≤ L) (high : L < H) :
    let a := share (1/2)
    (∀ t s, a t s + a s t = 1) ∧
    ∀ m ∈ ({perfect, iid} : Set (Joint Bool Bool)),
      (∃ p q, m.Admissible (value L H) (value L H) a a p q ∧ m.revenue p q = (H+L)/2) ∧
      ∀ x y p q, m.Admissible (value L H) (value L H) x y p q →
        (∀ t s, x t s + y s t = 1) → m.revenue p q ≤ (H+L)/2 := by
  intro a
  refine ⟨?_,?_⟩
  · intro t s
    cases t <;> cases s <;> norm_num [a,share]
  intro m hm
  rcases hm with rfl | hm
  · have ok : Feasible a a := (policy high (by norm_num : (0:ℝ) ≤ 1/2) le_rfl).1
    obtain ⟨p,q,h,_,_,eq⟩ := Joint.fixed_rule geometry.1 (by rw [perfect_swap]; exact geometry.1)
      (value L H) (value L H) ok
    refine ⟨⟨p,q,h,eq.trans ?_⟩,fun _ _ _ _ g _ => (perfect_max low high).2 _ _ _ _ g⟩
    rw [Joint.welfare,Joint.revenue_eq]
    simp [Joint.average,perfect,value,a,share]
    ring
  · change m = iid at hm
    subst m
    obtain ⟨ok,eq⟩ := iid_policy high (show (0:ℝ) ≤ 1/2 by norm_num) le_rfl
    exact ⟨⟨_,_,ok,eq.trans (by ring)⟩, fun _ _ _ _ => mandatory_bound high⟩

/-- For two bidders maximizing expected private value minus payment with independent equiprobable
values 0 ≤ L < H, a one-object sale with fair highest ties and withholding only in low ties when H >
2L attains the revenue maximum (3H + max(0, 2L − H))/4 under Bayesian truth, unrestricted contingent
charges and interim participation at zero. -/
theorem iid_max (low : 0 ≤ L) (high : L < H) :
    IsMaximum iid L H ((3*H + max 0 (2*L-H))/4) := by
  refine ⟨?_, fun _ _ _ _ h => iid_bound low high h⟩
  by_cases k : 0 ≤ 2*L-H
  · obtain ⟨ok,eq⟩ := iid_policy high (show (0:ℝ) ≤ 1/2 by norm_num) le_rfl
    exact ⟨_,_,_,_,ok,eq.trans (by rw [max_eq_right k]; ring)⟩
  · obtain ⟨ok,eq⟩ := iid_policy high le_rfl (show (0:ℝ) ≤ 1/2 by norm_num)
    exact ⟨_,_,_,_,ok,eq.trans (by rw [max_eq_left (le_of_not_ge k)]; ring)⟩

/-- For two bidders each equally likely to value one object at L or H with 0 ≤ L < H and maximizing
expected value minus payment, the Bayesian truthful revenue maximum with unrestricted contingent
charges, optional withholding and interim participation at zero is (L + H)/2 under perfect
correlation and also under independence unless H > 2L, when independence earns 3H/4. -/
theorem comparison (low : 0 ≤ L) (high : L < H) :
    IsMaximum perfect L H ((H+L)/2) ∧ IsMaximum iid L H ((3*H + max 0 (2*L-H))/4) ∧
      (H+L)/2 ≤ (3*H + max 0 (2*L-H))/4 ∧
      ((H+L)/2 < (3*H + max 0 (2*L-H))/4 ↔ 2*L < H) := by
  refine ⟨perfect_max low high, iid_max low high, ?_, ?_⟩
  · linarith [le_max_right (0:ℝ) (2*L-H)]
  · rcases le_total 0 (2*L-H) with h | h
    · rw [max_eq_right h]
      constructor <;> intro k <;> linarith
    · rw [max_eq_left h]
      constructor <;> intro k <;> linarith

/-- With fair values 1 and 2 both maxima are 3/2, while with fair values 1 and 3 independence earns 9/4 against 2 under perfect correlation. -/
theorem numbers :
    IsMaximum perfect 1 2 (3/2) ∧ IsMaximum iid 1 2 (3/2) ∧
      IsMaximum perfect 1 3 2 ∧ IsMaximum iid 1 3 (9/4) := by
  have h := comparison (L := 1) (H := 2) (by norm_num) (by norm_num)
  have k := comparison (L := 1) (H := 3) (by norm_num) (by norm_num)
  norm_num [max_def] at h k
  exact ⟨h.1,h.2,k.1,k.2⟩

end Binary
end
end Vohra.Correlated
