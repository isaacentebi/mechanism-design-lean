module

public import Vohra.Regret.Cycles
public import Vohra.Regret.SimpleCycle
public import Vohra.Regret.Witness

@[expose] public section

/-! Chapters 3–4. A quantitative certificate. Match a cycle to the
smallest achievable bound. The algorithm finds a shortest cycle of
moves that all earn this bound under the chosen charges. -/

namespace Vohra.Regret
open Network Floyd IC Checker Quiver
attribute [local instance] Network.complete
variable {n : ℕ} (U : Input n)

def tight (r : Result n) (i j : Fin n) : Bool :=
  decide (gain U r.prices i j = r.limit)

structure Cycle (n : ℕ) where
  start : Fin n
  moves : List (Move n)
  weight : ℚ
  deriving Repr

variable [NeZero n]

/-- At the computed charges, take a shortest cycle of reports that
each earn the largest possible gain and compute its original cost. -/
def certificate (r : Result n) : Cycle n :=
  let a := Shortest.pick (tight U r)
  ⟨a.1,a.2,-(a.2.length : ℚ) * r.limit⟩

/-- On a nonempty finite rational table, the computed amount is the
least real bound on every gain from a single change of report, even
without excluding negative bounds in advance. -/
theorem least :
    IsLeast {e | ∃ p, Bound U e p} ((compute U).limit : ℝ) := by
  refine ⟨⟨_,(optimal U).1.1⟩,?_⟩
  rintro e ⟨p,hp⟩
  exact (limit_iff U e).mpr ⟨by simpa [gain] using hp 0 0,p,hp⟩

/-- On a nonempty finite rational table, the computed bound is the
greatest average gain of any simple cycle of reports at any charges. -/
theorem limit_is_mean :
    IsGreatest (cycleMeans U) ((compute U).limit : ℝ) :=
  (least_iff_maximum U _).mp (least U)

omit [NeZero n] in
private theorem tight_iff (i j : Fin n) :
    tight U (compute U) i j = true ↔
      gain (realTable U) (fun s => ((compute U).prices s : ℝ)) i j =
        ((compute U).limit : ℝ) := by
  rw [tight,decide_eq_true_eq,← Rat.cast_inj (α := ℝ)]
  simp only [gain,realTable,Rat.cast_sub]

omit [NeZero n] in
private theorem reports_size {i j : Fin n} (c : Route i j) :
    (reports c).length = c.length := by
  induction c with
  | nil => rfl
  | cons c f ih => simp [reports,ih]

omit [NeZero n] in
private theorem tight_cycle {i : Fin n} (c : Route i i) :
    Shortest.uses (tight U (compute U)) c ↔
    Network.cost (arc (realTable U)) c = -(c.length : ℝ) * (compute U).limit := by
  let p := fun s => ((compute U).prices s : ℝ)
  constructor
  · intro h
    have H : ((reports c).map fun m => gain (realTable U) p m.1 m.2) =
        (reports c).map (fun _ => ((compute U).limit : ℝ)) :=
      List.map_congr_left fun b hb => (tight_iff U _ _).mp (h b hb)
    have he := congrArg List.sum H
    rw [reports_gain,cycle_gain,List.map_const',List.sum_replicate,nsmul_eq_mul,
      reports_size] at he
    linarith
  exact fun h m hm => (tight_iff U _ _).mpr
    (cycle_binds h p (optimal U).1.1 m hm)

/-- In a nonempty finite rational table, the computed certificate is a
shortest nonempty cycle attaining the largest average gain and repeats
no type before the closing move. -/
theorem certificate_shortest :
    let a := certificate U (compute U)
    ∃ c : Route a.start a.start, reports c = a.moves ∧ 0 < c.length ∧ c.length ≤ n ∧
      c.vertices.dropLast.Nodup ∧
      Network.cost (arc (realTable U)) c = -(c.length : ℝ) * (compute U).limit ∧
      ∀ (i : Fin n) (d : Route i i), 0 < d.length →
        Network.cost (arc (realTable U)) d = -(d.length : ℝ) * (compute U).limit →
        c.length ≤ d.length := by
  obtain ⟨i,d,hd,hn,_,he,_⟩ :=
    minimizing_cycle (least U).1 (fun _ h => (least U).2 h)
  obtain ⟨c,hc,hp,hn',ht,hmin⟩ := Shortest.pick_spec (tight U (compute U))
    ⟨i,d,hd,hn,(tight_cycle U d).mpr he⟩
  exact ⟨c,hc,hp,hn',Shortest.simple _ hp ht hmin,(tight_cycle U c).mp ht,
    fun j b hb ha => hmin j b hb ((tight_cycle U b).mpr ha)⟩

/-- If the computed bound is positive, the returned cycle refutes every
real truthful price vector, its listed gains sum to minus its cost under
any real charges and the scan finds a profitable listed lie at any rational
charges on this finite quasilinear table. -/
theorem certificate_correct (h : 0 < (compute U).limit) :
    let a := certificate U (compute U)
    Correct U (.cycle a.start a.moves a.weight) := by
  obtain ⟨c,hc,hp,_,_,he,_⟩ := certificate_shortest U
  have hw : (certificate U (compute U)).weight = -(c.length : ℚ) * (compute U).limit := by
    rw [← reports_size c,hc]
    rfl
  apply correct_cycle U c hc
  · rw [hw,Rat.cast_mul,Rat.cast_neg,Rat.cast_natCast,he]
  · rw [hw]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.mpr hp)) h

/-- On a nonempty finite rational table, for every real charge vector some
move on this cycle earns at least the computed bound and at every optimal
price vector every move on this cycle earns exactly that amount. -/
theorem certificate_forces :
    let a := certificate U (compute U)
    (∀ p : Fin n → ℝ, ∃ m ∈ a.moves,
      ((compute U).limit : ℝ) ≤ gain (realTable U) p m.1 m.2) ∧
    ∀ p, Bound U (compute U).limit p →
      ∀ m ∈ a.moves, gain (realTable U) p m.1 m.2 = ((compute U).limit : ℝ) := by
  obtain ⟨c,hc,hp,_,_,he,_⟩ := certificate_shortest U
  dsimp only
  rw [← hc]
  exact ⟨cycle_forces hp he, cycle_binds he⟩

end Vohra.Regret
