module

public import Vohra.Partitions.Prices

@[expose] public section

/-! Section 5.2, pp. 83–85. Three buyers each value any two of three
goods at one. CAP1 can sell half of every pair. A partition can supply
at most one block with at least two goods. -/

namespace Vohra.Partitions
open Finset Items Efficiency.Packages
noncomputable section

/-- The assumptions about bundle values on p. 82. -/
structure Standard {I G : Type} (v : I → Val G) : Prop where
  empty : ∀ i, v i ∅ = 0
  mono : ∀ i, Monotone (v i)
  nonneg : ∀ i b, 0 ≤ v i b
  integral : ∀ i b, ∃ n : ℕ, v i b = n

namespace Triangle

def price (b : Finset (Fin 3)) : ℝ := if 2 ≤ b.card then 1 else 0
def v (_ : Fin 3) : Val (Fin 3) := price

/-- If three buyers value bundles of at least two of three goods at one and smaller bundles at
zero, their values are nonnegative integers, vanish on the empty bundle and never decrease
when goods are added. -/
theorem standard : Standard v := by
  refine ⟨by simp [v, price], ?_, ?_, ?_⟩
  · intro i s t h
    have le := card_le_card h
    unfold v price
    split_ifs <;> first | omega | norm_num
  · intro i b
    unfold v price
    split <;> norm_num
  · intro i b
    unfold v price
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩

def half (k : Fin 3 × Finset (Fin 3)) : ℝ :=
  if k.2 = univ.erase k.1 then 1/2 else 0

/-- With three buyers and three goods, assigning each buyer half of the pair excluding the
good with their index respects all CAP1 buyer and item limits. -/
theorem cap1_feasible : Fractional half := by
  refine ⟨fun k => ?_, fun i => ?_, fun x => ?_⟩
  · change 0 ≤ half k
    unfold half
    split <;> norm_num
  · norm_num [half]
  · have row (i : Fin 3) :
        (∑ b : Finset (Fin 3), if x ∈ b then half (i,b) else 0) =
          if i ≠ x then 1/2 else 0 := by
      rw [sum_eq_single_of_mem (univ.erase i) (mem_univ _)]
      · simp [half, ne_comm]
      · intro b _ ne
        simp [half,ne]
    simp only [row]
    rw [← sum_filter]
    have filt : univ.filter (fun i => i ≠ x) = univ.erase x := by ext; simp
    norm_num [filt]

/-- When three buyers each value bundles of at least two of three goods at one and smaller
bundles at zero, selling each buyer half of the pair excluding their index yields welfare
three halves. -/
theorem half_welfare : LP.dot (worth v) half = 3/2 := by
  norm_num [LP.dot, Fintype.sum_prod_type, half, worth, v, price, mul_ite]

private theorem upper : Z₁ v ≤ 3/2 := by
  let a : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim 0 (fun _ => 1/2)
  have d : LP.Dual useRow (worth v) a := by
    rw [Items.dual_iff]
    refine ⟨?_, fun i => ?_⟩
    · rintro (i|x) <;> norm_num [a]
    · apply sup'_le
      intro b _
      change v i b - (∑ _x ∈ b, (1:ℝ)/2) ≤ 0
      rw [sum_const, nsmul_eq_mul]
      unfold v price
      split
      · rename_i h
        have : (2 : ℝ) ≤ b.card := by exact_mod_cast h
        linarith
      · have : (0 : ℝ) ≤ b.card := Nat.cast_nonneg _
        linarith
  obtain ⟨y,h,e⟩ := (cap1_max v).1
  refine e.symm.trans_le ((LP.weak (fractional_iff.mpr h) d).trans ?_)
  norm_num [LP.dot, Fintype.sum_sum_type, a]

/-- If three buyers value bundles of at least two of three goods at one and smaller bundles at
zero, charging those values gives a feasible CAP2 dual with zero buyer surpluses and seller
revenue bound one. -/
theorem bundle_dual : Partitions.Dual v 0 1 price := by
  refine ⟨le_rfl, zero_le_one, fun b => standard.nonneg 0 b,
    by simp [v], fun σ => ?_⟩
  unfold price
  rw [sum_boole]
  have atMost : (σ.val.filter fun b => 2 ≤ b.card).card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb c hc
    obtain ⟨hb,big⟩ := mem_filter.mp hb
    obtain ⟨hc,large⟩ := mem_filter.mp hc
    by_contra ne
    have bound := card_le_univ (b ∪ c)
    rw [card_union_of_disjoint (Partitions.disjoint hb hc ne), Fintype.card_fin] at bound
    omega
  exact_mod_cast atMost

def sale : Assignment (Fin 3) (Fin 3) := fun _ => some 0

/-- When three buyers value bundles of at least two of three goods at one and smaller bundles
at zero, giving all three goods to the first buyer yields welfare one. -/
theorem sale_welfare : (∑ i, v i (held sale i)) = 1 := by
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · norm_num [held,sale,v,price]
  · intro i _ ne
    simp [held,sale,ne.symm,v,price]

/-- If three buyers each value any two or more of three goods at one and smaller bundles at
zero, whole assignments and fractional sales backed by partitions both reach welfare one, while
fractional sales limited only to one bundle per buyer and one unit per good reach three halves. -/
theorem gap : Standard v ∧ value held v univ = 1 ∧ Z₂ v = 1 ∧ Z₁ v = 3/2 ∧ Z₂ v < Z₁ v := by
  have large := sale_welfare.symm.trans_le (assignment_le held v univ sale)
  have small : Z₂ v ≤ 1 := by simpa using bundle_dual.bound
  have le := value_le standard.empty
  have whole := le_antisymm (le.trans small) large
  have z₂ := le_antisymm small (large.trans le)
  have z₁ := le_antisymm upper (half_welfare.symm.trans_le (le_Z₁ v cap1_feasible))
  exact ⟨standard,whole,z₂,z₁,by rw [z₂,z₁]; norm_num⟩

/-- If three buyers each value any two or more of three goods at one and smaller bundles at zero
and maximize value minus price, charging those values to everyone supports giving all goods to
one buyer at maximum partition receipts, but no nonnegative item prices clear the market with
unsold goods free. -/
theorem prices : Supports v sale price ∧ ¬∃ p, Clears v univ p := by
  refine ⟨(bundle_dual.support (by simp [price]) (by simp [sale_welfare])).1, ?_⟩
  rw [item_iff standard.empty, gap.2.1, gap.2.2.2.1]
  norm_num

end Triangle
end
end Vohra.Partitions
