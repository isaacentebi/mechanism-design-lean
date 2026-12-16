module

public import Vohra.Regret.Square
public import Vohra.Regret.Basic

@[expose] public section

/-! The six types attaining the worst average gain in Example 5 on p. 50.
Rows and columns follow the cycle from true type to report. -/

namespace Vohra.Regret.Square
open Examples.TwoGoods IC IC.Geometry Checker

def coordinates : Fin 6 → ℚ × ℚ :=
  ![(1,0), (1,1/2), (1/2,1), (0,1), (0,1/2), (1/2,0)]

def label (i : Fin 6) : String := s!"({(coordinates i).1},{(coordinates i).2})"

def six : Input 6 := fun i j =>
  (coordinates i).1 * (((coordinates j).1 + 2 * (coordinates j).2) / 3) +
  (coordinates i).2 * ((coordinates j).2 / 3)

noncomputable def bid : Fin 6 → Bid := ![a,b,c,d,e,f]

/-- In Example 5, the six rational reports in table order are the six
boundary types of the full square in the order of the listed lies. -/
theorem bid_coordinates (i : Fin 6) :
    (bid i).val = (↑(coordinates i).1, ↑(coordinates i).2) := by
  fin_cases i <;> norm_num [bid,coordinates,a,b,c,d,e,f]

/-- Each of the 36 rational entries gives the expected additive value of
the corresponding Example 5 lottery for its true type on the full square. -/
theorem six_table (i j : Fin 6) :
    realTable six i j = values (bid i) (bid j) := by
  simp [realTable,six,values,restricted,value,allocation,bid_coordinates]

/-- Restricting real charges from the full square in Example 5 to the six
listed reports preserves any uniform upper bound on gains from lying. -/
theorem restrict_bound {z : ℝ} {p : Bid → ℝ} (h : Bound z p) :
    Regret.Bound six z (p ∘ bid) := by
  intro i j
  simp only [gain,six_table,Function.comp_apply]
  exact h _ _

def sixPrices : Fin 6 → ℚ := ![-1/36,1/4,4/9,11/36,1/12,-1/18]

/-- At each of the six types in Example 5, the full square's quadratic
charge equals the listed rational price. -/
theorem six_prices (i : Fin 6) : charge (bid i) = (sixPrices i : ℝ) := by
  fin_cases i <;> norm_num [bid,a,b,c,d,e,f,charge,sixPrices]

private theorem six_constraints {z : ℝ} {p : Fin 6 → ℝ} (hp : Regret.Bound six z p) :
    1/18 ≤ z ∧ (z = 1/18 → IR (realTable six) p → p ≤ charge ∘ bid) := by
  let δ (i : Fin 6) := p i - charge (bid i)
  have step (i j : Fin 6) (hm : (bid i,bid j) ∈ lies) :
      δ i ≤ δ j + (z - 1/18) := by
    have he := binding charge_bound (bid i,bid j) hm
    have hb := hp i j
    simp only [gain,six_table] at he hb
    dsimp [δ]
    linarith
  have h01 := step 0 1 (by simp [bid,lies])
  have h12 := step 1 2 (by simp [bid,lies])
  have h23 := step 2 3 (by simp [bid,lies])
  have h34 := step 3 4 (by simp [bid,lies])
  have h45 := step 4 5 (by simp [bid,lies])
  have h50 := step 5 0 (by simp [bid,lies])
  refine ⟨by linarith,?_⟩
  intro hz hi i
  have h4 : δ 4 ≤ 0 := by
    have he := hi 4
    rw [six_table] at he
    norm_num [δ,bid,e,charge,values,restricted,value,allocation] at he ⊢
    linarith
  have hδ : δ i ≤ 0 := by fin_cases i <;> simp only [Fin.reduceFinMk] <;> linarith
  exact sub_nonpos.mp hδ

/-- On just the six listed reports of Example 5, the lowest attainable
worst gain over all real charges is the full square's 1/18. -/
theorem six_sharp : IsLeast {z : ℝ | ∃ p, Regret.Bound six z p} (1/18) :=
  ⟨⟨_,restrict_bound charge_bound⟩,by rintro _ ⟨_,hp⟩; exact (six_constraints hp).1⟩

/-- Among all real charges on the six reports of Example 5 that limit gains
to 1/18 and give nonnegative truthful payoffs, the full square's quadratic
charge is greatest at every report. -/
theorem six_greatest :
    IsGreatest {p | Regret.Bound six (1/18) p ∧ IR (realTable six) p} (charge ∘ bid) := by
  refine ⟨⟨restrict_bound charge_bound,?_⟩,?_⟩
  · intro i
    rw [six_table]
    exact charge_ir _
  rintro p ⟨hp,hi⟩
  exact (six_constraints hp).2 rfl hi

end Vohra.Regret.Square
