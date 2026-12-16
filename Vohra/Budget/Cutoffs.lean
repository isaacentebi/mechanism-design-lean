module

public import Vohra.Budget.Efficient

@[expose] public section

/-! Theorem 6.3.1, allowing for the two discrete boundaries. The lower
cutoff r is the first nonnegative corrected score. The top score starts
at k, but the equal-quantity pool may start one type later, at s. -/

namespace Vohra.Budget
open Finset Optimal Border IC
noncomputable section

variable {T : Type} [Fintype T] [LinearOrder T] {f v q : T → ℝ}
  {n : ℕ} {η b : ℝ} {r k s i : T}

structure Cutoffs (n : ℕ) (f v : T → ℝ) (b η : ℝ) (r k s : T) (q : T → ℝ) : Prop where
  cert : Certificate n f v b η k q
  reserve : ∀ t, r ≤ t ↔ 0 ≤ corrected f v η t
  order : r ≤ k
  start : s = k ∨ (k < s ∧ nextType k = s ∧ q k < q s ∧ η = tieRate f v k)
  excluded : ∀ t, t < r → q t = 0
  boundary : r < k → q r ≤ efficient n f r
  middle : ∀ t, t < k → 0 < corrected f v η t → q t = efficient n f t
  top : 0 < poolScore f v η k → Tight n f q k ∧ efficient n f k ≤ q k
  pooled : ∀ t, s ≤ t → q t = q s
  charged : ∀ t, s ≤ t → price v q t = bill v q

private theorem pool_of_flat (s : T) (h : ∀ i, s < i → rise q i = 0) :
    ∀ t, s ≤ t → q t = q s := by
  intro t st
  have e : cumul (rise q) s = cumul (rise q) t := by
    refine sum_subset (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans st⟩)
      fun i _ ni => h _ (lt_of_not_ge (fun l => ni (mem_filter.mpr ⟨mem_univ _, l⟩)))
  rwa [cumul_rise, eq_comm] at e

theorem rise_next (q : T → ℝ) (lt : k < nextType k) :
    rise q (nextType k) = q (nextType k) - q k := by
  let j : T := nextType (T := Tᵒᵈ) (nextType (T := T) k)
  have hi : j < nextType k := lt_next (T := Tᵒᵈ) lt
  have eq : j = k := le_antisymm (le_of_not_gt fun l => hi.not_ge (next_le l))
    (next_le (T := Tᵒᵈ) lt)
  change q (nextType k) - (if j < nextType k then q j else 0) = _
  rw [ite_eq_left hi, eq]

theorem Certificate.pool (h : Certificate n f v b η k q) (hf : ∀ t, 0 < f t)
    (pos : ∀ t, 0 < v t) (unit : UnitSteps v) (strict : StrictMono (corrected f v η)) :
    ∃ s, (s = k ∨ (k < s ∧ nextType k = s ∧ q k < q s ∧ η = tieRate f v k)) ∧
      ∀ t, s ≤ t → q t = q s := by
  have flat (i : T) (lt : nextType k < i) : rise q i = 0 :=
    h.flat i ((le_next k).trans_lt lt) (h.peak.after hf pos unit h.nonneg strict lt)
  have pool := pool_of_flat _ flat
  rcases (h.feasible.mono (le_next k)).eq_or_lt with e | e
  · refine ⟨k, Or.inl rfl, fun t le => ?_⟩
    rcases le.eq_or_lt with rfl | l
    · rfl
    · exact (pool t (next_le l)).trans e.symm
  have lt : k < nextType k := lt_of_le_of_ne (le_next k) fun a => e.ne (congrArg q a)
  have tie : poolScore f v η k = poolScore f v η (nextType k) := by
    apply le_antisymm _ (h.peak.best _)
    by_contra! bad
    have z := h.flat _ lt ((div_lt_iff₀ (survival_pos hf _)).mp bad)
    rw [rise_next q lt] at z
    exact (sub_pos.mpr e).ne' z
  exact ⟨_, .inr ⟨lt, rfl, e, tie_formula hf pos unit lt tie⟩, pool⟩

theorem Certificate.fills (h : Certificate n f v b η k q) (hf : ∀ t, 0 < f t)
    (unit : UnitSteps v) (strict : StrictMono (corrected f v η))
    (ik : i ≤ k) (p : 0 < score f v η k i) : Tight n f q i := by
  apply h.clears.fills
  refine ⟨p, fun j ji => ?_⟩
  rw [score, ite_eq_left (ji.trans_le ik), score]
  split
  · exact strict ji
  · exact h.peak.before hf unit strict.monotone (ji.trans_le ik)

theorem Certificate.next_fills (h : Certificate n f v b η k q) (hf : ∀ t, 0 < f t)
    (unit : UnitSteps v) (strict : StrictMono (corrected f v η))
    (lt : i < k) (p : 0 ≤ corrected f v η i) : Tight n f q (nextType i) := by
  apply h.fills hf unit strict (next_le lt)
  rw [score]
  split
  · exact p.trans_lt (strict (lt_next lt))
  · exact p.trans_lt (h.peak.before hf unit strict.monotone lt)

/-- With at least one bidder, a full-support law on a finite grid of positive values increasing by
one and strictly increasing corrected scores, a certified schedule excludes types below the first
nonnegative corrected score, gives efficient chances at positive scores before the first maximum
of the adjusted upper-tail average and equalizes chances and charges from that maximum or its
successor onward. -/
theorem Certificate.cutoffs (h : Certificate n f v b η k q) (hn : 0 < n)
    (hf : ∀ t, 0 < f t) (total : ∑ i, f i = 1) (hv : StrictMono v)
    (pos : ∀ t, 0 < v t) (unit : UnitSteps v) (strict : StrictMono (corrected f v η)) :
    ∃ r s, Cutoffs n f v b η r k s q := by
  have cap := h.peak.nonneg total pos h.bounded
  have pk := cap.trans (h.peak.at_pool hf pos unit h.nonneg)
  let lo := univ.filter (fun t => 0 ≤ corrected f v η t)
  obtain ⟨r, hr, low⟩ := exists_min_image lo id ⟨k, mem_filter.mpr ⟨mem_univ _, pk⟩⟩
  have pr : 0 ≤ corrected f v η r := (mem_filter.mp hr).2
  have reserve (t : T) : r ≤ t ↔ 0 ≤ corrected f v η t :=
    ⟨fun le => pr.trans (strict.monotone le),
      fun p => low t (mem_filter.mpr ⟨mem_univ _, p⟩)⟩
  have order := (reserve k).mpr pk
  obtain ⟨s, start, pool⟩ := h.pool hf pos unit strict
  have tails := h.feasible.relaxed.2
  refine ⟨r, s, h, reserve, order, start, ?_, ?_, ?_, ?_, pool, ?_⟩
  · intro t lt
    apply h.clears.zero
    rw [score, ite_eq_left (lt.trans_le order)]
    exact lt_of_not_ge fun p => lt.not_ge ((reserve t).mpr p)
  · exact fun lt => (h.next_fills hf unit strict lt pr).upper hn hf total tails (lt_next lt)
  · intro t lt p
    have tight := h.fills hf unit strict lt.le (by rw [score, ite_eq_left lt]; exact p)
    exact le_antisymm ((h.next_fills hf unit strict lt p.le).upper hn hf total tails (lt_next lt))
      (tight.lower hn hf total tails)
  · intro p
    have tight := h.fills hf unit strict (le_refl k) (by simpa only [score, lt_self_iff_false,
      ↓reduceIte] using p)
    exact ⟨tight, tight.lower hn hf total tails⟩
  · intro t le
    obtain ⟨m, _, hm⟩ := exists_max_image (univ : Finset T) id ⟨s, mem_univ s⟩
    have top (i : T) : i ≤ m := hm i (mem_univ i)
    rw [bill_eq v q top]
    exact taxation (price_IC hv h.feasible.mono) ((pool t le).trans (pool m (top s)).symm)

/-- Under the cutoff conditions and strictly increasing corrected scores, every type strictly
between the reserve and the first maximizer of the adjusted upper-tail average receives its
efficient winning chance. -/
theorem Cutoffs.between (h : Cutoffs n f v b η r k s q) (strict : StrictMono (corrected f v η))
    (lo : r < i) (hi : i < k) : q i = efficient n f i :=
  h.middle _ hi (((h.reserve r).mp le_rfl).trans_lt (strict lo))

/-- With at least one bidder and a full-support law, if the cutoff pool starts at the first
maximizer of the adjusted upper-tail average and that maximum is positive, the common winning
chance equals the probability of a nonempty pool divided by the expected number of bidders in it. -/
theorem Cutoffs.pool_chance (h : Cutoffs n f v b η r k s q) (hn : 0 < n)
    (hf : ∀ t, 0 < f t) (total : ∑ i, f i = 1) (e : s = k) (p : 0 < poolScore f v η k) :
    q k = pooledChance n f k := by
  subst s
  exact (h.top p).1.pooled hn hf total h.pooled

/-- For at least two bidders with positive strictly increasing values and full-support probabilities, a cutoff certificate with a binding top charge puts the first binding type exactly at the equal-quantity pool. -/
theorem Cutoffs.binding_iff (h : Cutoffs n f v b η r k s q) (hn : 1 < n)
    (hf : ∀ t, 0 < f t) (total : ∑ i, f i = 1) (hv : StrictMono v)
    (pos : ∀ t, 0 < v t) (bind : bill v q = b) (t : T) : price v q t = b ↔ s ≤ t := by
  refine ⟨fun eq => ?_, fun st => (h.charged _ st).trans bind⟩
  by_contra! ts
  have mono := h.cert.feasible.mono
  have same := (binding_pool pos hv (price_IC hv mono) h.cert.feasible.cap eq ts.le).2
  rcases h.start with e | ⟨ks, next, lt, _⟩
  · subst s
    obtain ⟨j, jt, jk, next⟩ := predecessor ts
    have p : 0 < poolScore f v η k := by
      by_contra! bad
      have hn' : 0 ≤ poolScore f v η k := h.cert.peak.nonneg total pos h.cert.bounded
      have low (i : T) : survival f i ≤ η := by
        have net0 := (h.cert.peak.bound hf i).trans
          (mul_nonpos_of_nonpos_of_nonneg bad (survival_pos hf _).le)
        exact sub_nonpos.mp (nonpos_of_mul_nonpos_right net0 (pos i))
      have ht : survival f k < survival f j := by
        have z := survival_step f (lt_next jk)
        rw [next] at z
        linarith [hf j]
      have hη : η ≤ survival f k := by
        have hi : 0 ≤ net f v η k :=
          (pool_net hf v η k) ▸ mul_nonneg hn' (survival_pos hf k).le
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hi (pos k))
      exact ht.not_ge ((low j).trans hη)
    have tight : Tight n f q (nextType j) := by rw [next]; exact (h.top p).1
    have u := tight.upper (by omega) hf total h.cert.feasible.relaxed.2 (lt_next jk)
    have lt := efficient_strict hn hf total hv pos jk
    exact (u.trans_lt (lt.trans_le (h.top p).2)).not_ge (same.trans_le (mono jt))
  · have le : t ≤ k := le_of_not_gt fun l => ts.not_ge (next.symm.trans_le (next_le l))
    exact lt.not_ge (same.trans_le (mono le))

/-- For n ≥ 1 bidders, finitely many positive values one unit apart, positive nonincreasing masses
totaling one, strictly increasing virtual values and a nonnegative budget, every BOPT optimum in the
corrected Theorem 6.3.1 excludes negative scores (virtual value plus a supporting multiplier divided
by type probability), gives efficient chances at positive scores below the first maximizer k of the
adjusted upper-tail average and pools from k or its successor, with a rise after k forcing (6.28). -/
theorem two_cutoffs [Nonempty T] (hn : 0 < n) (hf : ∀ i, 0 < f i) (total : ∑ i, f i = 1)
    (hv : StrictMono v) (pos : ∀ t, 0 < v t) (unit : UnitSteps v) (hb : 0 ≤ b)
    (dec : Antitone f) (reg : StrictMono (virtual f v)) (opt : Solves n f v b q) :
    ∃ η r k s, Cutoffs n f v b η r k s q := by
  obtain ⟨η, k, h⟩ := (certificate_iff hn hf total hv pos unit hb dec reg).mp opt
  obtain ⟨r, s, c⟩ := h.cutoffs hn hf total hv pos unit (corrected_strict hf dec h.nonneg reg)
  exact ⟨η, r, k, s, c⟩

/-- For n ≥ 1 independent draws from a common finite distribution of positive unit-spaced private
values with positive nonincreasing probabilities and strictly increasing virtual values, every
nonnegative budget admits an anonymous one-item lottery with the corrected cutoffs and charges fixed
by own report that maximizes revenue under the cap at every profile, Bayesian truthfulness and
nonnegative interim payoffs. -/
theorem budget_auction {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Nonempty T] {F : Prior I T} (law : Common F f)
    (hv : StrictMono v) (pos : ∀ t, 0 < v t) (unit : UnitSteps v) (hb : 0 ≤ b)
    (dec : Antitone f) (reg : StrictMono (virtual f v)) :
    ∃ q η r k s x, Solves (Fintype.card I) f v b q ∧
      Cutoffs (Fintype.card I) f v b η r k s q ∧
      Anonymous x ∧ F.interim x = (fun _ => q) ∧ Maximizes F v b x (collect I v q) ∧
      F.expected (collect I v q) = Fintype.card I * payoff f (virtual f v) q := by
  obtain ⟨q, _, h⟩ := support_exists (Fintype.card I) law.positive law.normalized hv pos hb
  have opt := h.solves pos hv
  obtain ⟨η, r, k, s, c⟩ := two_cutoffs Fintype.card_pos law.positive law.normalized hv pos unit
    hb dec reg opt
  obtain ⟨x, hx⟩ := optimal_auction law hv pos hb opt
  exact ⟨q, η, r, k, s, x, opt, c, hx⟩

end
end Vohra.Budget
