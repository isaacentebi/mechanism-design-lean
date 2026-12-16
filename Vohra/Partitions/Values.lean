module

public import Vohra.Partitions.Program

@[expose] public section

/-! Section 5.2. Both relaxed welfare maxima and the minimum anonymous
price bound are attained, including for empty markets. -/

namespace Vohra.Partitions
open Finset Items Efficiency.Packages
noncomputable section

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {v : I → Val G} {y : I × Finset G → ℝ} {z : Partition G → ℝ}
  {u : I → ℝ} {r : ℝ} {p : Val G}

def Z₁ (v : I → Val G) := sSup {w | ∃ y, Fractional y ∧ LP.dot (worth v) y = w}

def Z₂ (v : I → Val G) := sSup {w | ∃ y z, Feasible y z ∧ LP.dot (worth v) y = w}

def IntegerOptimum (v : I → Val G) :=
  ∃ y z, Feasible y z ∧ Binary y ∧ Binary z ∧
    ∀ y' z', Feasible y' z' → LP.dot (worth v) y' ≤ LP.dot (worth v) y

/-- For finite buyers and goods and any real values, maximum fractional
CAP1 welfare equals the minimum feasible item-price dual cost. -/
theorem cap1_max_min (v : I → Val G) :
    IsGreatest {w | ∃ y, Fractional y ∧ LP.dot (worth v) y = w} (Z₁ v) ∧
    IsLeast {w | ∃ a, LP.Dual useRow (worth v) a ∧ LP.dot (fun _ => 1) a = w} (Z₁ v) := by
  let a : I ⊕ G → ℝ := Sum.elim (fun i => max 0 (indirect (v i) 0)) 0
  have d : LP.Dual useRow (worth v) a := by
    rw [Items.dual_iff]
    refine ⟨?_, fun i => le_max_right _ _⟩
    rintro (i|x)
    · exact le_max_left _ _
    · exact le_rfl
  have ok : ∃ y : I × Finset G → ℝ, LP.Primal useRow (fun _ => 1) y :=
    ⟨0, le_rfl, fun _ => by simp⟩
  obtain ⟨y,a,hy,ha,e⟩ := LP.strong ok ⟨_,d⟩
  have best : IsGreatest {w | ∃ y, Fractional y ∧ LP.dot (worth v) y = w}
      (LP.dot (worth v) y) := by
    refine ⟨⟨y, fractional_iff.mp hy, rfl⟩, ?_⟩
    rintro _ ⟨y',h,rfl⟩
    exact (LP.weak (fractional_iff.mpr h) ha).trans_eq e.symm
  rw [Z₁, best.csSup_eq]
  refine ⟨best, ⟨a,ha,e.symm⟩, ?_⟩
  rintro _ ⟨a',ha',rfl⟩
  exact LP.weak hy ha'

/-- For finite buyers and goods with real bundle values, some nonnegative allocation
respecting the unit limits on buyers and goods attains the fractional CAP1 welfare supremum. -/
theorem cap1_max (v : I → Val G) :
    IsGreatest {w | ∃ y, Fractional y ∧ LP.dot (worth v) y = w} (Z₁ v) :=
  (cap1_max_min v).1

/-- For finite buyers and goods and any real values, fractional CAP2
attains exactly the minimum sum of buyer surpluses and seller revenue
allowed by the anonymous bundle-price inequalities. -/
theorem cap2_max_min (v : I → Val G) :
    IsGreatest {w | ∃ y z, Feasible y z ∧ LP.dot (worth v) y = w} (Z₂ v) ∧
    IsLeast {w | ∃ u r p, Dual v u r p ∧ (∑ i, u i) + r = w} (Z₂ v) := by
  obtain ⟨y,z,u,r,p,h,d,e⟩ := strong v
  have best : IsGreatest {w | ∃ y z, Feasible y z ∧ LP.dot (worth v) y = w}
      (LP.dot (worth v) y) := by
    refine ⟨⟨y,z,h,rfl⟩, ?_⟩
    rintro _ ⟨y',z',h',rfl⟩
    exact (weak h' d).trans_eq e.symm
  rw [Z₂, best.csSup_eq]
  refine ⟨best, ⟨u,r,p,d,e.symm⟩, ?_⟩
  rintro _ ⟨u',r',p',d',rfl⟩
  exact weak h d'

/-- For finite buyers and goods with real bundle values, each nonnegative allocation
respecting the unit limits on buyers and goods has welfare at most the fractional CAP1
optimum. -/
theorem le_Z₁ (v : I → Val G) (h : Fractional y) : LP.dot (worth v) y ≤ Z₁ v :=
  (cap1_max v).2 ⟨_,h,rfl⟩

/-- For finite buyers and goods with real bundle values, the welfare of any feasible
allocation backed by partition weights in CAP2 is at most the fractional CAP2 optimum. -/
theorem le_Z₂ (v : I → Val G) (h : Feasible y z) : LP.dot (worth v) y ≤ Z₂ v :=
  (cap2_max_min v).1.2 ⟨_,_,h,rfl⟩

/-- In a finite market with real bundle values, the sum of the buyer surplus bounds and seller
revenue bound of any feasible CAP2 dual is at least the fractional CAP2 optimum. -/
theorem Dual.bound (d : Dual v u r p) : Z₂ v ≤ (∑ i, u i) + r :=
  (cap2_max_min v).2.2 ⟨_,_,_,d,rfl⟩

/-- For finite buyers and goods the CAP2 relaxation never exceeds
the CAP1 relaxation, for any real bundle values. -/
theorem dominance (v : I → Val G) : Z₂ v ≤ Z₁ v := by
  obtain ⟨y,z,h,e⟩ := (cap2_max_min v).1.1
  exact e.symm.trans_le (le_Z₁ v h.cap1)

/-- For finite buyers and goods with zero value for the empty bundle, the best whole
assignment has welfare at most the fractional CAP2 optimum. -/
theorem value_le (empty : ∀ i, v i ∅ = 0) : value held v univ ≤ Z₂ v := by
  obtain ⟨y,z,h,_,_,e⟩ := (cap2_integer empty).1
  exact e.symm.trans_le (le_Z₂ v h)

/-- For finite buyers and goods with zero value for nothing, CAP2
has a zero-one optimum exactly when its relaxation gives no welfare gain. -/
theorem integer_iff (empty : ∀ i, v i ∅ = 0) :
    IntegerOptimum v ↔ value held v univ = Z₂ v := by
  constructor
  · rintro ⟨y,z,h,bit,_,best⟩
    obtain ⟨y',z',h',e⟩ := (cap2_max_min v).1.1
    exact le_antisymm (value_le empty)
      (e.symm.trans_le ((best y' z' h').trans (integer_le empty h.cap1 bit)))
  · intro eq
    obtain ⟨y,z,h,a,b,e⟩ := (cap2_integer empty).1
    exact ⟨_,_,h,a,b,fun _ _ h' => (le_Z₂ v h').trans_eq (e.trans eq).symm⟩

/-- For finite buyers and goods with zero value for nothing, supporting
item prices exist exactly when the CAP1 relaxation gives no welfare gain. -/
theorem item_iff (empty : ∀ i, v i ∅ = 0) :
    (∃ p, Clears v univ p) ↔ value held v univ = Z₁ v := by
  rw [cap1_iff empty]
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := (cap1_max v).1
    exact le_antisymm ((value_le empty).trans (dominance v)) (e.symm.trans_le (h y hy))
  · exact fun e _ h => (le_Z₁ v h).trans_eq e.symm

/-- For finitely many buyers and goods with real bundle values and zero value for nothing, if
demand by value minus price satisfies gross substitutes, both fractional programs with at most
one bundle per buyer, whether supply is limited by partitions in CAP2 or by individual goods in
CAP1, attain the best whole-assignment welfare with unsold goods allowed. -/
theorem substitutes (empty : ∀ i, v i ∅ = 0) (gs : ∀ i, Substitutes (v i)) :
    value held v univ = Z₂ v ∧ Z₂ v = Z₁ v := by
  obtain ⟨p,hp,e⟩ := exact_prices (s := univ) (fun i _ => gs i)
  have eq := (item_iff empty).mp ⟨p,hp,e⟩
  exact ⟨le_antisymm (value_le empty) ((dominance v).trans_eq eq.symm),
    le_antisymm (dominance v) (eq.symm.trans_le (value_le empty))⟩

end
end Vohra.Partitions
