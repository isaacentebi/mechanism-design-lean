module

public import Vohra.Efficiency.Pivot

@[expose] public section

/-! Section 5.4. The finite assignment type and the price dual are those of
§5.2. The distinguished bundle e is receiving nothing. All ties are kept. -/

namespace Vohra.Ascending
open Finset Efficiency.Packages
noncomputable section

def Whole (x : ℝ) : Prop := ∃ k : ℤ, x = k

namespace Whole
variable {x y : ℝ}

theorem zero : Whole 0 := ⟨0, by simp⟩
theorem one : Whole 1 := ⟨1, by simp⟩

theorem add (a : Whole x) (b : Whole y) : Whole (x + y) := by
  obtain ⟨k, rfl⟩ := a
  obtain ⟨l, rfl⟩ := b
  exact ⟨k+l, by simp⟩

theorem sub (a : Whole x) (b : Whole y) : Whole (x - y) := by
  obtain ⟨k, rfl⟩ := a
  obtain ⟨l, rfl⟩ := b
  exact ⟨k-l, by simp⟩

theorem gap (a : Whole x) (b : Whole y) (lt : x < y) : x + 1 ≤ y := by
  obtain ⟨k, rfl⟩ := a
  obtain ⟨l, rfl⟩ := b
  exact_mod_cast Int.add_one_le_of_lt (Int.cast_lt.mp lt)

theorem sum {I : Type} (s : Finset I) {f : I → ℝ} (h : ∀ i, Whole (f i)) :
    Whole (∑ i ∈ s, f i) := by
  unfold Whole at h
  choose z hz using h
  exact ⟨∑ i ∈ s, z i, by simp [hz]⟩

end Whole

variable {I A B : Type} {e : B} {m : A → I → B} {v p q : I → B → ℝ}

structure Normal (e : B) (v : I → B → ℝ) : Prop where
  nonneg : ∀ i b, 0 ≤ v i b
  empty : ∀ i, v i e = 0

theorem normal_zero (e : B) : Normal e (0 : I → B → ℝ) :=
  ⟨fun _ _ => le_rfl, fun _ => rfl⟩

def Integral (v : I → B → ℝ) := ∀ i b, Whole (v i b)

/-- Discarding any buyers' bundles leaves a feasible assignment. -/
def Discardable [DecidableEq I] (m : A → I → B) (e : B) : Prop :=
  ∀ (a : A) (s : Finset I), ∃ z, ∀ i, m z i = if i ∈ s then m a i else e

structure Market [DecidableEq I] (m : A → I → B) (e : B) (v : I → B → ℝ) : Prop where
  values : Normal e v
  integer : Integral v
  discard : Discardable m e

section Buyer
variable [Fintype B] [Nonempty B] {i : I} {b : B}

def surplus (v p : I → B → ℝ) (i : I) :=
  univ.sup' univ_nonempty fun b => v i b - p i b

def Demands (v p : I → B → ℝ) (i : I) (b : B) :=
  v i b - p i b = surplus v p i

def demand (v p : I → B → ℝ) (i : I) := univ.filter (fun b => v i b - p i b = surplus v p i)

@[simp] theorem mem_demand : b ∈ demand v p i ↔ Demands v p i b := by
  simp [demand, Demands]

theorem net_le (v p : I → B → ℝ) (i : I) (b : B) : v i b - p i b ≤ surplus v p i :=
  le_sup' (fun b => v i b - p i b) (mem_univ b)

theorem demand_exists (v p : I → B → ℝ) (i : I) : ∃ b, Demands v p i b := by
  obtain ⟨b, _, h⟩ := exists_mem_eq_sup' (s := (univ : Finset B)) univ_nonempty
    (fun b => v i b - p i b)
  exact ⟨b, h.symm⟩

theorem demands_iff : Demands v p i b ↔ ∀ d, v i d - p i d ≤ v i b - p i b := by
  constructor
  · intro h d
    exact (net_le v p i d).trans_eq (Eq.symm h)
  · intro h
    exact le_antisymm (net_le _ _ _ _) (sup'_le _ _ (fun d _ => h d))

theorem surplus_nonneg (hv : Normal e v) (hp : Normal e p) (i : I) : 0 ≤ surplus v p i := by
  simpa [hv.empty, hp.empty] using net_le v p i e

theorem surplus_anti (v : I → B → ℝ) (pq : p ≤ q) (i : I) : surplus v q i ≤ surplus v p i := by
  obtain ⟨b, d⟩ := demand_exists v q i
  exact (Eq.symm d).trans_le ((sub_le_sub_left (pq i b) _).trans (net_le _ _ _ _))

theorem Integral.surplus (hv : Integral v) (hp : Integral p) (i : I) :
    Whole (Ascending.surplus v p i) := by
  obtain ⟨b, h⟩ := demand_exists v p i
  exact (show v i b - p i b = _ from h) ▸ (hv i b).sub (hp i b)

def active [Fintype I] (v p : I → B → ℝ) := univ.filter (fun i => 0 < surplus v p i)

@[simp] theorem mem_active [Fintype I] : i ∈ active v p ↔ 0 < surplus v p i := by
  simp [active]

theorem active_nonempty [Fintype I] (hv : Normal e v) (hp : Normal e p)
    (hi : i ∈ active v p) : ¬Demands v p i e := by
  intro d
  exact (mem_active.mp hi).ne (by simpa [Demands, hv.empty, hp.empty] using d)

theorem inactive_empty [Fintype I] (hv : Normal e v) (hp : Normal e p)
    (hi : i ∉ active v p) : Demands v p i e := by
  have eq := le_antisymm (surplus_nonneg hv hp i) (not_lt.mp (mt mem_active.mpr hi))
  simpa [Demands, hv.empty, hp.empty] using eq

def Fresh (v p : I → B → ℝ) := ∀ i b, 0 < p i b → Demands v p i b

/-- At nonnegative prices where only demanded bundles cost money, each
price is exactly the positive part of value minus the bidder's surplus. -/
theorem Fresh.prices (h : Fresh v p) (hp : Normal e p) : p = price v (surplus v p) := by
  funext i b
  unfold price
  rcases (hp.nonneg i b).eq_or_lt with z | pos
  · rw [← z, max_eq_right (by linarith [net_le v p i b] : v i b - surplus v p i ≤ 0)]
  · have eq : v i b - p i b = surplus v p i := h i b pos
    rw [← eq, sub_sub_cancel, max_eq_left pos.le]

end Buyer

section Seller
variable [Fintype I]

def sales (m : A → I → B) (p : I → B → ℝ) (a : A) := ∑ i, p i (m a i)

theorem Integral.sales (hp : Integral p) (m : A → I → B) (a : A) :
    Whole (Ascending.sales m p a) := Whole.sum _ (fun _ => hp _ _)

variable [Fintype A] [Nonempty A] {a : A}

def revenue (m : A → I → B) (p : I → B → ℝ) := value m p univ
def Supplies (m : A → I → B) (p : I → B → ℝ) (a : A) := sales m p a = revenue m p

theorem sales_le (m : A → I → B) (p : I → B → ℝ) (a : A) :
    sales m p a ≤ revenue m p := assignment_le _ _ _ _

theorem supply_exists (m : A → I → B) (p : I → B → ℝ) : ∃ a, Supplies m p a := by
  obtain ⟨a, h⟩ := attains m p univ
  exact ⟨a, h.symm⟩

theorem supplies_iff : Supplies m p a ↔ ∀ z, sales m p z ≤ sales m p a := by
  constructor
  · exact fun h z => (sales_le _ _ _).trans_eq (Eq.symm h)
  · intro h
    obtain ⟨z, e'⟩ := supply_exists m p
    exact le_antisymm (sales_le _ _ _) ((Eq.symm e').trans_le (h z))

omit [Fintype I] in
theorem Integral.value (hv : Integral v) (m : A → I → B) (s : Finset I) :
    Whole (Efficiency.Packages.value m v s) := by
  obtain ⟨a, h⟩ := attains m v s
  rw [h]
  exact Whole.sum _ fun _ => hv _ _

theorem Integral.marginal [DecidableEq I] (hv : Integral v) (m : A → I → B) (i : I) :
    Whole (Efficiency.Packages.marginal m v i) := (hv.value m _).sub (hv.value m _)

variable [Fintype B] [Nonempty B]

def bound (m : A → I → B) (v p : I → B → ℝ) := revenue m p + ∑ i, surplus v p i

def Clears (m : A → I → B) (v p : I → B → ℝ) (a : A) : Prop :=
  Supplies m p a ∧ ∀ i, Demands v p i (m a i)

/-- Choosing each agent's best surplus and the seller's highest revenue
gives a feasible DP3 solution at every nonnegative normalized price list. -/
theorem dual (m : A → I → B) (hv : Normal e v) (hp : Normal e p) :
    Dual m v (surplus v p) (revenue m p) p :=
  ⟨surplus_nonneg hv hp, value_nonneg _ _ hp.nonneg _, hp.nonneg,
    fun i b => by linarith [net_le v p i b], sales_le _ _⟩

/-- For finitely many buyers and bundles, a finite nonempty set of assignments and nonnegative
real values and personalized prices with the empty bundle free and worth zero, maximum receipts
plus the sum of buyers’ best values minus prices is at least the maximum total value. -/
theorem weak (m : A → I → B) (hv : Normal e v) (hp : Normal e p) :
    value m v univ ≤ bound m v p := (dual m hv hp).coalition univ

theorem Clears.tight (h : Clears m v p a) :
    bound m v p = ∑ i, v i (m a i) := by
  have eq (i : I) : surplus v p i = v i (m a i) - p i (m a i) := Eq.symm (h.2 i)
  unfold bound
  rw [← show sales m p a = revenue m p from h.1]
  simp [eq, sales, sum_sub_distrib]

/-- At normalized nonnegative prices, a seller optimum giving every buyer
a demanded bundle is efficient and the DP3 optimum equals its welfare. -/
theorem Clears.optimal (hv : Normal e v) (hp : Normal e p) (h : Clears m v p a) :
    value m v univ = ∑ i, v i (m a i) ∧ Optimal m v (surplus v p) (revenue m p) p := by
  have eq := le_antisymm (assignment_le m v univ a) ((weak m hv hp).trans_eq h.tight)
  exact ⟨eq.symm, (optimal_iff hv.nonneg).mpr ⟨dual _ hv hp, h.tight.trans eq⟩⟩

/-- For finitely many buyers and bundles, a finite nonempty set of assignments and nonnegative
real values and personalized prices with the empty bundle free and worth zero, maximum receipts
plus buyers’ best net payoffs equal maximum welfare exactly when some assignment maximizing
receipts gives every buyer a bundle tied for best value minus price. -/
theorem clears_iff (hv : Normal e v) (hp : Normal e p) :
    (∃ a, Clears m v p a) ↔ bound m v p = value m v univ := by
  constructor
  · rintro ⟨a, h⟩
    exact h.tight.trans (h.optimal hv hp).1.symm
  · intro h
    obtain ⟨a, ha⟩ := attains m v univ
    obtain ⟨buyers, seller⟩ := support hv.nonneg
      ((optimal_iff hv.nonneg).mpr ⟨dual m hv hp, h⟩) ha
    exact ⟨a, seller, fun i => (buyers i).1⟩

end Seller
end
end Vohra.Ascending
