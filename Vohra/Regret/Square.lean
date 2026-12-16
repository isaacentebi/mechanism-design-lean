module

public import Vohra.TypeExamples.Cycles

@[expose] public section

/-! Example 5, p. 50. For a report (x,y) the two award probabilities
are (x+2y)/3 and y/3. The domain here is the entire unit square.
In coordinates u = x+y−1 and v = x−y the square is a diamond. A
quadratic price makes the gain linear in both difference coordinates,
so an upper bound comes from the boundary of that diamond. -/

namespace Vohra.Regret.Square
open Examples.TwoGoods IC IC.Geometry
attribute [local instance] Network.complete
noncomputable section

abbrev Bid := ↥square

def values : Table Bid ℝ := restricted square value allocation

/-- All reporting gains are measured against the same real charges. -/
def Bound (e : ℝ) (p : Bid → ℝ) := ∀ t r, gain values p t r ≤ e

/-- The charge for a report (x,y) with s = x+y is ((s−1/2)²+y(s+2))/9 − 1/18. -/
def charge (t : Bid) :=
  let s := t.val.1 + t.val.2
  ((s - 1/2)^2 + t.val.2 * (s + 2)) / 9 - 1/18

/-- In Example 5 on the whole square, the quadratic charge gives a buyer
with additive values (x,y) and s = x+y truthful payoff ((s−1/2)²+x(s+2))/9. -/
theorem truthful_payoff (t : Bid) :
    values t t - charge t = ((t.val.1 + t.val.2 - 1/2)^2 +
      t.val.1 * (t.val.1 + t.val.2 + 2)) / 9 := by
  simp only [values,restricted,value,allocation,charge]
  ring

/-- For every additive type in the unit square in Example 5, the quadratic
charge leaves nonnegative truthful expected utility when the outside option is zero. -/
theorem charge_ir : IR values charge := by
  intro t
  rw [truthful_payoff]
  have hx := t.property.1.1
  have hy := t.property.2.1
  positivity

private def total (t : Bid) := t.val.1 + t.val.2 - 1
private def diff (t : Bid) := t.val.1 - t.val.2

private theorem diamond (t : Bid) : |diff t| ≤ 1 - |total t| := by
  have hx := t.property.1
  have hy := t.property.2
  simp only [total,diff,Set.mem_Icc] at *
  rw [abs_le]
  rcases le_total 0 (t.val.1 + t.val.2 - 1) with h|h
  · rw [abs_of_nonneg h]
    constructor <;> linarith
  rw [abs_of_nonpos h]
  constructor <;> linarith

private theorem gain_formula (t r : Bid) :
    18 * gain values charge t r = diff t * (3 * total r - total t) +
      diff r * (total r - 3 * total t) - 3 * (total r - total t)^2 := by
  simp only [values,restricted,value,allocation,charge,gain,total,diff]
  ring

private def envelope (u x : ℝ) :=
  (1 - |u|) * |3*x-u| + (1 - |x|) * |x-3*u| - 3 * (x-u)^2

-- Equality is possible only when the two centered totals are among six pairs.
private def contact (u x : ℝ) :=
  (u = 0 ∧ x = 1/2) ∨ (u = 1/2 ∧ x = 1/2) ∨ (u = 1/2 ∧ x = 0) ∨
  (u = 0 ∧ x = -1/2) ∨ (u = -1/2 ∧ x = -1/2) ∨ (u = -1/2 ∧ x = 0)

private theorem nonnegative_half {u x : ℝ} (hu : 0 ≤ u) (h : u ≤ x) :
    envelope u x ≤ 1 ∧ (1 ≤ envelope u x → contact u x) := by
  rw [envelope,abs_of_nonneg hu,abs_of_nonneg (hu.trans h),
    abs_of_nonneg (show 0 ≤ 3*x-u by linarith)]
  rcases le_total 0 (x - 3*u) with he|he
  · rw [abs_of_nonneg he]
    have hs := sq_nonneg (2*(x-u)-1)
    have hm := mul_nonneg hu (sub_nonneg.mpr h)
    refine ⟨by linarith,fun hi => Or.inl ?_⟩
    have hz : 2*(x-u)-1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hm' : u*(x-u) = 0 := by linarith
    rcases mul_eq_zero.mp hm' with h0|h0
    · exact ⟨h0,by linarith⟩
    linarith
  rw [abs_of_nonpos he]
  have hs := sq_nonneg (2*u-1)
  have ht := sq_nonneg (2*x-1)
  refine ⟨by linarith,fun hi => Or.inr (Or.inl ?_)⟩
  have hu' : 2*u-1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hx' : 2*x-1 = 0 := sq_eq_zero_iff.mp (by linarith)
  constructor <;> linarith

private theorem ordered {u x : ℝ} (h : u ≤ x) :
    envelope u x ≤ 1 ∧ (1 ≤ envelope u x → contact u x) := by
  rcases le_total 0 u with hu|hu
  · exact nonnegative_half hu h
  rcases le_total 0 x with hx|hx
  · rw [envelope,abs_of_nonpos hu,abs_of_nonneg hx,
      abs_of_nonneg (show 0 ≤ 3*x-u by linarith),
      abs_of_nonneg (show 0 ≤ x-3*u by linarith)]
    have hs := sq_nonneg (2*(x-u)-1)
    have hm := mul_nonpos_of_nonpos_of_nonneg hu hx
    refine ⟨by linarith,fun hi => ?_⟩
    have hz : 2*(x-u)-1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hm' : u*x = 0 := by linarith
    rcases mul_eq_zero.mp hm' with h0|h0
    · exact Or.inl ⟨h0,by linarith⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith,h0⟩))))
  have he : envelope u x = envelope (-x) (-u) := by
    rw [envelope,envelope,abs_neg,abs_neg,
      show 3 * -u - -x = x - 3*u by ring,show -u - 3 * -x = 3*x - u by ring]
    ring
  rw [he]
  obtain ⟨hb,heq⟩ := nonnegative_half (neg_nonneg.mpr hx) (neg_le_neg h)
  refine ⟨hb,fun hi => ?_⟩
  have hc := heq hi
  simp only [contact,neg_zero,neg_eq_iff_eq_neg,neg_div,neg_neg] at hc ⊢
  tauto

private theorem envelope_bound (u x : ℝ) :
    envelope u x ≤ 1 ∧ (1 ≤ envelope u x → contact u x) := by
  rcases le_total u x with h|h
  · exact ordered h
  have he : envelope u x = envelope x u := by
    rw [envelope,envelope,abs_sub_comm (3*x) u,abs_sub_comm x (3*u)]
    ring
  rw [he]
  obtain ⟨hb,heq⟩ := ordered h
  refine ⟨hb,fun hi => ?_⟩
  have hc := heq hi
  unfold contact at hc ⊢
  tauto

private theorem gain_le_envelope (t r : Bid) :
    18 * gain values charge t r ≤ envelope (total t) (total r) := by
  have term (t : Bid) (a : ℝ) : diff t * a ≤ (1 - |total t|) * |a| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (diamond t) (abs_nonneg _)
  rw [gain_formula]
  exact sub_le_sub (add_le_add (term t _) (term r _)) le_rfl

/-- For any true type and report in the full unit square, the quadratic charge
for Example 5 bounds the gain in expected additive value less charge by 1/18. -/
theorem charge_bound : Bound (1/18) charge := by
  intro t r
  have h := (gain_le_envelope t r).trans (envelope_bound _ _).1
  linarith

-- Each arrow in the list of lies goes from a true type to its report.
def a : Bid := ⟨(1,0),by norm_num [square]⟩
def b : Bid := ⟨(1,1/2),by norm_num [square]⟩
def c : Bid := ⟨(1/2,1),by norm_num [square]⟩
def d : Bid := ⟨(0,1),by norm_num [square]⟩
def e : Bid := ⟨(0,1/2),by norm_num [square]⟩
def f : Bid := ⟨(1/2,0),by norm_num [square]⟩

def lies : List (Bid × Bid) := [(a,b),(b,c),(c,d),(d,e),(e,f),(f,a)]

/-- In the book's type graph, arcs run from the report to the true type. -/
def hexagon : Network.Route a a :=
  let af : Network.Route a f := .cons .nil ()
  let ae : Network.Route a e := .cons af ()
  let ad : Network.Route a d := .cons ae ()
  let ac : Network.Route a c := .cons ad ()
  let ab : Network.Route a b := .cons ac ()
  .cons ab ()

/-- For the additive two-good allocation in Example 5 on the full square,
the six boundary types form a simple cycle of total cost −1/3. -/
theorem hexagon_cost :
    hexagon.length = 6 ∧ hexagon.vertices.dropLast.Nodup ∧
      Network.cost (arc values) hexagon = -1/3 := by
  refine ⟨rfl,?_,?_⟩
  · change [a,f,e,d,c,b].Nodup
    norm_num [a,b,c,d,e,f,Subtype.ext_iff]
  norm_num [hexagon,arc,values,restricted,value,allocation,a,b,c,d,e,f]

/-- At every real charge vector for Example 5 on the whole square,
the six listed lies gain a total of 1/3 in expected value minus charge. -/
theorem six_total (p : Bid → ℝ) :
    (lies.map (fun m => gain values p m.1 m.2)).sum = 1/3 := by
  have he : (lies.map (fun m => gain values p m.1 m.2)).sum =
      Network.cost (fun s t => gain values p t s) hexagon := by
    simp only [hexagon,lies,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Network.cost_cons,Network.cost_nil]
    ring
  rw [he,cycle_gain,hexagon_cost.2.2]
  norm_num

private theorem target_sum : (lies.map (fun _ => (1/18 : ℝ))).sum = 1/3 := by
  norm_num [lies]

/-- Whatever real charges are chosen for the additive buyer in Example 5 on
the full square, one of the six listed lies gains at least 1/18. -/
theorem forced (p : Bid → ℝ) :
    ∃ m ∈ lies, 1/18 ≤ gain values p m.1 m.2 := by
  by_contra! h
  have he := List.sum_lt_sum_of_ne_nil (show lies ≠ [] by simp [lies])
    (fun m => gain values p m.1 m.2) (fun _ => 1/18) h
  rw [six_total,target_sum] at he
  exact lt_irrefl _ he

/-- At any real charges bounding all reporting gains by 1/18 in Example 5
on the full square, every one of the six listed lies gains exactly 1/18. -/
theorem binding {p : Bid → ℝ} (h : Bound (1/18) p) :
    ∀ m ∈ lies, gain values p m.1 m.2 = 1/18 := by
  intro m hm
  by_contra ne
  have he := List.sum_lt_sum (fun m : Bid × Bid => gain values p m.1 m.2)
    (fun _ => 1/18) (fun m _ => h m.1 m.2) ⟨m,hm,lt_of_le_of_ne (h _ _) ne⟩
  rw [six_total,target_sum] at he
  exact lt_irrefl _ he

/-- With the quadratic charge on the full square in Example 5, a misreport
gains exactly 1/18 if and only if it is one of the six listed lies. -/
theorem worst_iff (t r : Bid) :
    gain values charge t r = 1/18 ↔ (t,r) ∈ lies := by
  refine ⟨fun h => ?_,fun hm => binding charge_bound _ hm⟩
  have he := gain_le_envelope t r
  rw [h] at he
  have hc := (envelope_bound (total t) (total r)).2 (by linarith)
  have hf := gain_formula t r
  rw [h] at hf
  have hd := diamond t
  have hs := diamond r
  clear h he
  simp only [lies,List.mem_cons,List.mem_nil_iff,or_false]
  rcases hc with ⟨ht,hr⟩ | ⟨ht,hr⟩ | ⟨ht,hr⟩ | ⟨ht,hr⟩ | ⟨ht,hr⟩ | ⟨ht,hr⟩
  case' inl => left
  case' inr.inl => right; left
  case' inr.inr.inl => right; right; left
  case' inr.inr.inr.inl => right; right; right; left
  case' inr.inr.inr.inr.inl => right; right; right; right; left
  case' inr.inr.inr.inr.inr => right; right; right; right; right
  all_goals
    rw [ht,hr] at hf
    rw [ht] at hd
    rw [hr] at hs
    norm_num [abs_le] at hd hs
    apply Prod.ext <;> apply Subtype.ext <;> apply Prod.ext <;>
      simp only [total,diff,a,b,c,d,e,f] at * <;> linarith

/-- In Example 5 on the full square, exactly the six listed lies gain
1/18 at every real charge schedule that keeps every gain at most 1/18. -/
theorem binding_iff (t r : Bid) :
    (∀ p, Bound (1/18) p → gain values p t r = 1/18) ↔ (t,r) ∈ lies :=
  ⟨fun h => (worst_iff _ _).mp (h charge charge_bound),fun hm _ hp => binding hp _ hm⟩

private def position (t : Bid) : ℕ :=
  if t = a then 0 else if t = b then 1 else if t = c then 2 else
  if t = d then 3 else if t = e then 4 else 5

private theorem step {s t : Bid} (h : gain values charge t s = 1/18) :
    (position t + 1) % 6 = position s % 6 := by
  have hm := (worst_iff _ _).mp h
  simp only [lies,List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with he|he|he|he|he|he <;> cases he <;>
    norm_num [position,a,b,c,d,e,f,Subtype.ext_iff]

private theorem walk_bound {s t : Bid} (w : Network.Route s t) :
    Network.cost (fun u v => gain values charge v u) w ≤ (w.length : ℝ) / 18 ∧
    (Network.cost (fun u v => gain values charge v u) w = (w.length : ℝ) / 18 →
      (position t + w.length) % 6 = position s % 6) := by
  induction w with
  | nil => simp
  | @cons v z w edge ih =>
    rw [Network.cost_cons,Quiver.Path.length_cons,Nat.cast_succ]
    have hb := charge_bound z v
    refine ⟨by linarith [ih.1],fun h => ?_⟩
    have he := ih.2 (by linarith [ih.1])
    have hw := step (t := z) (s := v) (by linarith [ih.1])
    omega

/-- In the type graph for Example 5 on the whole square, every closed walk
of k moves costs at least −k/18 and equality requires k divisible by six. -/
theorem cycle_bound {t : Bid} (w : Network.Route t t) :
    -(w.length : ℝ) / 18 ≤ Network.cost (arc values) w ∧
    (Network.cost (arc values) w = -(w.length : ℝ) / 18 → 6 ∣ w.length) := by
  have hw := walk_bound w
  rw [cycle_gain] at hw
  refine ⟨by linarith [hw.1],fun h => ?_⟩
  have he := hw.2 (by linarith)
  omega

/-- With additive values on the entire unit square and the two-good lottery
of Example 5, the smallest worst reporting gain over all real charges is
1/18, both with and without voluntary participation at zero. -/
theorem sharp :
    IsLeast {r : ℝ | ∃ p, Bound r p} (1/18) ∧
    IsLeast {r : ℝ | ∃ p, Bound r p ∧ IR values p} (1/18) := by
  have h {r : ℝ} {p : Bid → ℝ} (hp : Bound r p) : 1/18 ≤ r := by
    obtain ⟨m,_,hm⟩ := forced p
    exact hm.trans (hp m.1 m.2)
  exact ⟨⟨⟨charge,charge_bound⟩,by rintro _ ⟨p,hp⟩; exact h hp⟩,
    ⟨⟨charge,charge_bound,charge_ir⟩,by rintro _ ⟨p,hp,_⟩; exact h hp⟩⟩

/-- In Example 5 on the whole square, any real charges that attain the
1/18 bound and give nonnegative truthful payoffs must pay the buyer at
least 1/18 at report (1/2,0). -/
theorem subsidy_forced {p : Bid → ℝ} (h : Bound (1/18) p) (hr : IR values p) :
    p f ≤ -1/18 := by
  have he := binding h (e,f) (by simp [lies])
  change (values e f - p f) - (values e e - p e) = 1/18 at he
  have ef : values e f = 0 := by norm_num [values,restricted,value,allocation,e,f]
  linarith [hr e]

/-- Among real charges for Example 5 on the whole square with worst gain
at most 1/18 and nonnegative truthful payoffs, the largest attainable
lower bound on every charge is −1/18. -/
theorem subsidy_sharp :
    IsGreatest {b : ℝ | ∃ p, Bound (1/18) p ∧ IR values p ∧ ∀ t, b ≤ p t} (-1/18) := by
  refine ⟨⟨charge,charge_bound,charge_ir,?_⟩,?_⟩
  · intro t
    have hx := t.property.1.1
    have hy := t.property.2.1
    simp only [charge,neg_div,le_sub_iff_add_le,neg_add_cancel]
    positivity
  rintro _ ⟨p,hp,hir,hb⟩
  exact (hb f).trans (subsidy_forced hp hir)

end
end Vohra.Regret.Square
