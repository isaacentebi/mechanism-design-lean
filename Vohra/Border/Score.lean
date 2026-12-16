module

public import Vohra.Border.Greedy
public import Vohra.Border.Anonymous
public import Vohra.Optimal.Myerson

@[expose] public section

/-! Section 6.2.4. The interim allocation of an actual highest-score
lottery fills the upper sets that separate winning scores from
all lower scores. Tied types receive identical chances. -/

namespace Vohra.Border
open Finset Optimal
noncomputable section

variable {I T : Type} [Fintype I] [DecidableEq I]

abbrev sale (I : Type) [Fintype I] [DecidableEq I] (w : T → ℝ) : Rule I T :=
  award (fun _ => w)

/-- With finitely many bidders and one common scoring rule, splitting equally among the highest
nonnegative scores and otherwise withholding the object is invariant under bidder relabeling. -/
theorem anonymous_sale (w : T → ℝ) : Anonymous (sale I w) := by
  intro e
  funext r i
  let s : I → ℝ := fun i => w (r i)
  have mem (j : I) : j ∈ winners (s ∘ e) ↔ e j ∈ winners s := by
    simp only [mem_winners, Function.comp_apply]
    exact and_congr_right fun _ => (e.surjective.forall (p := fun k => s k ≤ s (e j))).symm
  have card : (winners (s ∘ e)).card = (winners s).card :=
    card_bij (fun j _ => e j) (fun j h => (mem j).mp h)
      (fun _ _ _ _ h => e.injective h)
      (fun j h => ⟨e.symm j, (mem _).mpr (by simpa only [e.apply_symm_apply] using h), e.apply_symm_apply _⟩)
  change share (s ∘ e) (e.symm i) = share s i
  simp only [share, mem, card, e.apply_symm_apply]

variable [Fintype T] {F : Prior I T} {f w : T → ℝ}

def chances (F : Prior I T) (w : T → ℝ) (i : I) := F.interim (sale I w) i

/-- For independent draws from a common positive finite type distribution, equal shares at the
highest nonnegative score give every bidder the same interim chance at each type. -/
theorem identical_chances (law : Common F f) (w : T → ℝ) (i : I) :
    F.interim (sale I w) = fun _ => chances F w i := by
  funext j t
  have h := relabel_interim law (sale I w) (Equiv.swap j i) j t
  rw [anonymous_sale w] at h
  simpa [chances] using h

/-- For finite independent draws with positive type probabilities, a type with negative score has
zero interim winning chance when only highest nonnegative scores win. -/
theorem none_below (F : Prior I T) (i : I) {t : T} (k : w t < 0) : chances F w i t = 0 := by
  unfold chances Prior.interim
  apply sum_eq_zero
  intro r _
  have h : i ∉ winners (fun j => w (Function.update r i t j)) :=
    fun win => k.not_ge (by simpa using (mem_winners.mp win).1)
  unfold offers sale award
  simp only [share, ite_eq_right h, mul_zero]

variable [DecidableEq T]

def Separated (w : T → ℝ) (s : Finset T) :=
  ∀ t ∈ s, 0 ≤ w t ∧ ∀ u, u ∉ s → w u < w t

omit [Fintype T] in
private theorem hit_wins {s : Finset T} (sep : Separated w s) (r : I → T) :
    ∑ i, (if r i ∈ s then (1 : ℝ) else 0) * sale I w r i =
      if ∃ i, r i ∈ s then 1 else 0 := by
  let z : I → ℝ := fun i => w (r i)
  by_cases e : ∃ i, r i ∈ s
  · rw [ite_eq_left e]
    obtain ⟨i, hi⟩ := e
    obtain ⟨j, _, hj⟩ := exists_max_image univ z ⟨i, mem_univ _⟩
    have ne : (winners z).Nonempty :=
      ⟨j, mem_winners.mpr ⟨(sep _ hi).1.trans (hj i (mem_univ _)), fun _ => hj _ (mem_univ _)⟩⟩
    conv_rhs => rw [← share_sum z ne]
    apply sum_congr rfl
    intro k _
    by_cases inS : r k ∈ s
    · rw [ite_eq_left inS, one_mul]
      rfl
    · have h : k ∉ winners z := fun win => ((sep _ hi).2 _ inS).not_ge ((mem_winners.mp win).2 i)
      rw [ite_eq_right inS, zero_mul, share, ite_eq_right h]
  · rw [ite_eq_right e]
    exact sum_eq_zero fun i _ => by rw [ite_eq_right (fun k => e ⟨i,k⟩), zero_mul]

/-- At identical independent draws, when all types in a set have
nonnegative scores strictly higher than every outsider, equal splitting
among highest nonnegative scores fills the Border inequality for that set. -/
theorem tight_score_set (law : Common F f) (i : I) {s : Finset T} (sep : Separated w s) :
    (Fintype.card I : ℝ) * mass f (chances F w i) s = 1 - (outside f s) ^ Fintype.card I := by
  let k := univ.filter (fun z : I × T => z.2 ∈ s)
  let score (_ : I) (t : T) : ℝ := if t ∈ s then 1 else 0
  have e (j : I) (t : T) : (j,t) ∈ k ↔ t ∈ s := by simp [k]
  have same := show ∀ j, F.mass j = f from law
  have left : F.weighted score (sale I w) = (Fintype.card I : ℝ) * mass f (chances F w i) s := by
    rw [Prior.weighted_eq, identical_chances law w i]
    simp [score, same, mass, mul_ite, ite_mul]
  have right : F.weighted score (sale I w) = ∑ r ∈ LP.Transport.sources pair k, F.prob r := by
    unfold Prior.weighted
    unfold LP.Transport.sources
    rw [sum_filter]
    refine sum_congr rfl fun r _ => ?_
    unfold score
    rw [hit_wins sep]
    simp [pair, k, mul_ite]
  rw [← left, right, hit_probability F k (fun _ => s) e]
  simp [same]

end
end Vohra.Border
