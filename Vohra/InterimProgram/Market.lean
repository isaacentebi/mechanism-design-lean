module

public import Vohra.InterimProgram.Information

@[expose] public section

/-! Page 113. Optimization over all allocation rules in the
full-information benchmark separates profile by profile. -/

namespace Vohra.InterimProgram
open IC SymmetryLaw Finset
noncomputable section

variable {I T A : Type} [Fintype I]

def total (v : T → A → ℝ) (r : I → T) (y : I → A) := ∑ i, v (r i) (y i)

def efficient (K : Set (I → A)) (v : T → A → ℝ) (x : (I → T) → I → A) :=
  ∀ r, x r ∈ K ∧ ∀ y ∈ K, total v r y ≤ total v r (x r)

def bestOnSupport (K : Set (I → A)) (D : Lottery T) (v : T → A → ℝ) (L : Plan I T A) :=
  ∀ (r : I → D.Seed) (s : L.Seed), ∀ y ∈ K,
    total v (D.draw ∘ r) y ≤ total v (D.draw ∘ r) (L.draw s (D.draw ∘ r))

variable {D : Lottery T} {v : T → A → ℝ} {M : Mechanism I T A}
  {K : Set (I → A)} {L : Plan I T A} {x : (I → T) → I → A}

/-- For finitely many bidders and any nonempty finite set of feasible allocations, some
deterministic rule maximizes total private value separately at every profile. -/
theorem exists_efficient (v : T → A → ℝ) (hne : K.Nonempty) (hf : K.Finite) :
    ∃ x, efficient K v x := by
  choose x h hx using fun r => Set.exists_max_image K (total v r) hf hne
  exact ⟨x, fun r => ⟨h r, hx r⟩⟩

variable [DecidableEq I]

def benchmark (D : Lottery T) (v : T → A → ℝ) (x : (I → T) → I → A) :=
  ∑ r, (D.iid I).prob r * total v (D.draw ∘ r) (x (D.draw ∘ r))

private theorem average (D : Lottery T) (v : T → A → ℝ) (L : Plan I T A) :
    welfare D v L = ∑ r, (D.iid I).prob r * ∑ s, L.mass s *
      total v (D.draw ∘ r) (L.draw s (D.draw ∘ r)) := by
  unfold welfare Optimal.Prior.expected
  apply sum_congr rfl
  intro r _
  unfold Lottery.expect total
  simp only [mul_sum, Function.comp_apply]
  rw [sum_comm]

private theorem constant (D : Lottery T) (v : T → A → ℝ) (x : (I → T) → I → A)
    (L : Plan I T A) :
    benchmark D v x = ∑ r, (D.iid I).prob r * ∑ s, L.mass s *
      total v (D.draw ∘ r) (x (D.draw ∘ r)) := by
  simp only [← sum_mul, L.total, one_mul, benchmark]

/-- With common independent finite type draws and risk-neutral private values, a rule
maximizing total value at each profile weakly beats every feasible finite lottery in
expected total value, with equality exactly when every draw is efficient on every profile
of positive probability. -/
theorem compare_welfare (D : Lottery T) (hx : efficient K v x) (h : possible K L) :
    welfare D v L ≤ benchmark D v x ∧
      (welfare D v L = benchmark D v x ↔ bestOnSupport K D v L) := by
  have cmp (r : I → D.Seed) (s : L.Seed) :
      total v (D.draw ∘ r) (L.draw s (D.draw ∘ r)) ≤ total v (D.draw ∘ r) (x (D.draw ∘ r)) :=
    (hx _).2 _ (h s _)
  have mul (r : I → D.Seed) (s : L.Seed) :=
    mul_le_mul_of_nonneg_left (cmp r s) (L.pos s).le
  have le (r : I → D.Seed) := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) (fun s _ => mul r s)) ((D.iid I).prob_pos r).le
  rw [average, constant D v x L, sum_eq_sum_iff_of_le (fun i _ => le i)]
  refine ⟨sum_le_sum (fun i _ => le i), ?_, fun good r _ => ?_⟩
  · intro eq r s y hy
    have e := mul_left_cancel₀ ((D.iid I).prob_pos r).ne' (eq r (mem_univ r))
    have ev := mul_left_cancel₀ (L.pos s).ne'
      ((sum_eq_sum_iff_of_le (fun s _ => mul r s)).mp e s (mem_univ s))
    exact ((hx _).2 y hy).trans_eq ev.symm
  · exact congrArg ((D.iid I).prob r * ·) (sum_congr rfl fun s _ =>
      congrArg (L.mass s * ·) (le_antisymm (cmp r s) (good r s _ (hx _).1)))

/-- Under independent finite draws and common risk-neutral private values, observed types,
unrestricted charges and interim participation at zero, expected value under any efficient
selection is the greatest attainable revenue across feasible allocation lotteries. -/
theorem observed_optimum (D : Lottery T) (hx : efficient K v x) :
    IsGreatest {z : ℝ | ∃ M, Feasible K M ∧ InterimIR D v M ∧ revenue D M = z}
      (benchmark D v x) := by
  have ok : possible K (Lottery.certain x) := fun _ r => (hx r).1
  obtain ⟨M,hm,hi,_,he⟩ := (full_information D v ok).1
  refine ⟨⟨_,hm,hi,he.trans ?_⟩,?_⟩
  · apply (compare_welfare D hx ok).2.mpr
    intro r _ y hy
    exact (hx _).2 y hy
  · rintro z ⟨N,hn,hir,rfl⟩
    exact (upper_welfare hir).trans (compare_welfare D hx (L := allocations N) hn).1

/-- With identical independent finite draws, private values and interim participation at
zero, a feasible lottery reaches the full-information maximum exactly when every bidder's
interim rent vanishes and every draw maximizes total value, both on the support of the prior. -/
theorem equality (hx : efficient K v x) (hf : Feasible K M) (hi : InterimIR D v M) :
    revenue D M = benchmark D v x ↔
      (∀ i s, payment D M i (D.draw s) = gross D v M i (D.draw s) (D.draw s)) ∧
      bestOnSupport K D v (allocations M) := by
  obtain ⟨hle, he⟩ := compare_welfare D hx (L := allocations M) hf
  rw [← welfare_iff hi, ← he]
  exact ⟨fun h => ⟨le_antisymm (upper_welfare hi) (hle.trans_eq h.symm),
    le_antisymm hle (h.symm.le.trans (upper_welfare hi))⟩,
    fun h => h.1.trans h.2⟩

end
end Vohra.InterimProgram
