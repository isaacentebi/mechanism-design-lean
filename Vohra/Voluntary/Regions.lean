module

public import Vohra.Voluntary.Examples
public import Vohra.TypeExamples.Jump

@[expose] public section

/-! A finite check covers a larger domain when each true-report pair
has exactly the value of its two recorded regions. In that case honesty
forces all reports in one region to carry the same charge. -/

namespace Vohra.Checker
open IC Floyd Examples

section
variable {T : Type} {n : ℕ} {U : Input n} {V : Table T ℝ} {σ : T → Fin n}

/-- If a finite table of nonempty regions gives the exact rational value for every true type and
report, the real charges making truth maximize value minus charge with payoff at least zero are
precisely those obtained by applying prices with the same properties to the regions. -/
theorem voluntary_iff_regions (onto : Function.Surjective σ)
    (agree : ∀ t s, V t s = realTable U (σ t) (σ s)) (q : T → ℝ) :
    Honest V q ∧ IR V q ↔
      ∃ p, Honest (realTable U) p ∧ IR (realTable U) p ∧ q = p ∘ σ := by
  constructor
  · obtain ⟨pick,right⟩ := onto.hasRightInverse
    rintro ⟨hq,hi⟩
    refine ⟨q ∘ pick,?_,?_,?_⟩
    · intro t s
      simpa only [Function.comp_apply,agree,right t,right s] using hq (pick t) (pick s)
    · intro t
      simpa only [Function.comp_apply,agree,right t] using hi (pick t)
    funext t
    have a := hq t (pick (σ t))
    have b := hq (pick (σ t)) t
    rw [agree,agree,right] at a b
    change q t = q (pick (σ t))
    linarith
  rintro ⟨p,hp,hi,rfl⟩
  exact ⟨fun t s => by rw [agree,agree]; exact hp _ _,
    fun t => by rw [agree]; exact hi _⟩

/-- If a finite table of nonempty regions gives the exact rational value for every true type and
report, the checker accepts it exactly when some real charges on the full domain make honesty
maximize value minus charge and leave all types at least zero payoff. -/
theorem payments_iff_regions (onto : Function.Surjective σ)
    (agree : ∀ t s, V t s = realTable U (σ t) (σ s)) :
    (∃ p, solve U = .payments p) ↔ ∃ q, Honest V q ∧ IR V q := by
  rw [payments_iff_voluntary]
  constructor
  · rintro ⟨p,hp,hi⟩
    exact ⟨_,(voluntary_iff_regions onto agree _).mpr ⟨p,hp,hi,rfl⟩⟩
  rintro ⟨q,hq⟩
  obtain ⟨p,hp,hi,_⟩ := (voluntary_iff_regions onto agree q).mp hq
  exact ⟨p,hp,hi⟩

/-- If a finite table of nonempty regions gives the exact rational value for every true type and
report and Floyd’s final diagonal is nonnegative, the highest computed region prices give each
type the highest real charge compatible with honesty maximizing value minus charge and all
truthful payoffs being nonnegative. -/
theorem highest_regions (onto : Function.Surjective σ)
    (agree : ∀ t s, V t s = realTable U (σ t) (σ s)) (h : Regular (paths (arc U))) :
    IsGreatest {q : T → ℝ | Honest V q ∧ IR V q} (fun t => (highest U (σ t) : ℝ)) := by
  obtain ⟨hp,hi⟩ := (highest_greatest h).1
  refine ⟨(voluntary_iff_regions onto agree _).mpr ⟨_,hp,hi,rfl⟩,?_⟩
  intro q hq t
  obtain ⟨p,hp,hi,rfl⟩ := (voluntary_iff_regions onto agree q).mp hq
  exact highest_dominates hp hi _

end

/-- For private types in [0,1] with a worth 1 below 1/2 and zero otherwise, b worth 1/2 and the
better outcome assigned, the highest real charges making honesty maximize value minus charge and
keeping truthful payoff nonnegative are 1 below 1/2 and 1/2 from that point onward (Example 9). -/
theorem example9_interval :
    IsGreatest {q : Jump.Bid → ℝ | Honest (table Jump.value Jump.allocation) q ∧
      IR (table Jump.value Jump.allocation) q}
      (fun t => if t.val < 1/2 then 1 else 1/2) := by
  have onto : Function.Surjective Jump.region := by
    intro i
    fin_cases i
    · exact ⟨Jump.low,by norm_num [Jump.region,Jump.low]⟩
    exact ⟨Jump.half,by norm_num [Jump.region,Jump.half]⟩
  have reg := regular_of_honest (real_honest ((audit_iff _ _).mp example9_prices.2.2.2.1))
  have g := highest_regions (U := ex9) onto Jump.agrees reg
  convert g using 1
  funext t
  unfold Jump.region
  split <;> norm_num [example9_prices.2.1,example9_prices.2.2.1]

end Vohra.Checker
