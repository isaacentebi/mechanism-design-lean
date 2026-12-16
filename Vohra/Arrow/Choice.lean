module

public import Vohra.Arrow.Impossibility

@[expose] public section

/-! Section 2.2. A social choice rule selects one outcome. We extract a
social ranking from its choices in pair contests and apply Arrow's theorem. -/

namespace Vohra.Arrow
variable {A I : Type} {x y z : A}

def Ranking.raise (r : Ranking A) (s : Set A) : Ranking A where
  pref a b := (a ∈ s ∧ b ∉ s) ∨ ((a ∈ s ↔ b ∈ s) ∧ r.pref a b)
  irrefl a := by simp [r.irrefl]
  trans := by
    rintro a b c (⟨ha, hb⟩ | ⟨e, ab⟩) (⟨hb', hc⟩ | ⟨e', bc⟩)
    · contradiction
    · exact .inl ⟨ha, fun k => hb (e'.mpr k)⟩
    · exact .inl ⟨e.mpr hb', hc⟩
    · exact .inr ⟨e.trans e', r.trans ab bc⟩
  total := by
    intro a b h
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> simp [ha, hb, r.total h]

namespace Choice

abbrev Profile (I A : Type) := I → Ranking A
abbrev Rule (I A : Type) := Profile I A → A

def raise (s : Set A) (P : Profile I A) : Profile I A := fun i => (P i).raise s

def Above (P : Profile I A) (s : Set A) := ∀ i x, x ∈ s → ∀ y, y ∉ s → (P i).pref x y

theorem raise_above (s : Set A) (P : Profile I A) : Above (raise s P) s :=
  fun _ _ a _ b => .inl ⟨a, b⟩

theorem raise_votes (P : Profile I A) {s : Set A} (a : x ∈ s) (b : y ∈ s) :
    votes id (raise s P) x y = votes id P x y := by
  ext i
  simp [votes, raise, Ranking.raise, a, b]

def Pareto (f : Rule I A) := ∀ P x y, x ≠ y → (∀ i, (P i).pref x y) → f P ≠ y

def Positive (f : Rule I A) := ∀ P Q, (∀ i y, (P i).pref (f P) y →
    (Q i).pref (f P) y) → f Q = f P

def StrategyProof (f : Rule I A) := ∀ (P Q : Profile I A) i,
    (∀ j, j ≠ i → P j = Q j) → ¬(P i).pref (f Q) (f P)

def Dictator (f : Rule I A) := ∃ i, ∀ P y, f P ≠ y → (P i).pref (f P) y

/-- Two distinct winners cannot have exactly the same supporters in
their mutual comparison at both profiles. -/
def Coherent (f : Rule I A) := ∀ P Q, votes id P (f P) (f Q) = votes id Q (f P) (f Q) →
  f P = f Q

variable {f : Rule I A} {P Q : Profile I A}

theorem Pareto.above (hp : Pareto f) {s : Set A} (ne : s.Nonempty)
    (a : Above P s) : f P ∈ s := by
  by_contra h
  obtain ⟨x, hx⟩ := ne
  exact hp P x (f P) (fun e => h (e ▸ hx)) (fun i => a i x hx _ h) rfl

theorem Positive.lift_pair (h : Positive f) (P Q : Profile I A) (y : A)
    (e : votes id P (f P) y = votes id Q (f P) y) :
    f (raise {f P, y} Q) = f P := by
  apply h
  intro i z a
  by_cases b : z ∈ ({f P, y} : Set A)
  · refine .inr ⟨iff_of_true (Set.mem_insert _ _) b, ?_⟩
    rcases b with rfl | rfl
    · exact False.elim ((P i).irrefl _ a)
    · exact (Set.ext_iff.mp e i).mp a
  · exact .inl ⟨Set.mem_insert _ _, b⟩

theorem Positive.coherent (h : Positive f) : Coherent f := by
  intro P Q e
  have a := h.lift_pair P Q (f Q) e
  have b := h.lift_pair Q Q (f P) rfl
  rw [Set.pair_comm] at b
  exact a.symm.trans b

/-- For finitely many voters and all strict ballot profiles, if a rule picks one winner and no
voter can benefit by changing only their own report, that winner stays chosen whenever each
voter preserves every earlier comparison in the winner’s favor (2.2.1). -/
theorem strategyproof_positive [Finite I] (h : StrategyProof f) : Positive f := by
  classical
  let := Fintype.ofFinite I
  intro P Q hQ
  let change (s : Finset I) : Profile I A := fun i => if i ∈ s then Q i else P i
  have step (s : Finset I) : f (change s) = f P := by
    induction s using Finset.induction_on with
    | empty => simp [change]
    | @insert i s hi ih =>
      have same : ∀ j, j ≠ i → change s j = change (insert i s) j := by
        intro j hj
        simp [change, hj]
      have a := h _ _ i same
      have b := h _ _ i (fun j hj => (same j hj).symm)
      rw [ih, show change s i = P i by simp [change, hi]] at a
      rw [ih, show change (insert i s) i = Q i by simp [change]] at b
      by_contra e
      exact b (hQ i _ (((P i).total e).resolve_left a))
  simpa [change] using step Finset.univ

def Beats (f : Rule I A) (P : Profile I A) (x y : A) :=
  x ≠ y ∧ ∃ Q, f Q = x ∧ votes id Q x y = votes id P x y

theorem Beats.asymm (hc : Coherent f) (a : Beats f P x y) (b : Beats f P y x) : False := by
  obtain ⟨h, U, hu, eu⟩ := a
  obtain ⟨_, V, hv, ev⟩ := b
  have e := hc U V (by rw [hu, hv, eu, votes_reverse id V h.symm, ev,
    ← votes_reverse id P h.symm])
  exact h (hu.symm.trans (e.trans hv))

theorem beats_total (hp : Pareto f) (P : Profile I A) (e : x ≠ y) :
    Beats f P x y ∨ Beats f P y x := by
  let s : Set A := {x, y}
  have a : x ∈ s := by simp [s]
  have b : y ∈ s := by simp [s]
  have w : f (raise s P) = x ∨ f (raise s P) = y :=
    hp.above ⟨_, a⟩ (raise_above s P)
  exact w.imp (fun k => ⟨e, _, k, raise_votes P a b⟩)
    (fun k => ⟨e.symm, _, k, raise_votes P b a⟩)

theorem beats_trans (hp : Pareto f) (hc : Coherent f)
    (a : Beats f P x y) (b : Beats f P y z) : Beats f P x z := by
  let s : Set A := {x, y, z}
  have ix : x ∈ s := by simp [s]
  have iy : y ∈ s := by simp [s]
  have iz : z ∈ s := by simp [s]
  have e : x ≠ z := by
    rintro rfl
    exact a.asymm hc b
  have w : f (raise s P) = x ∨ f (raise s P) = y ∨ f (raise s P) = z :=
    hp.above ⟨_, ix⟩ (raise_above s P)
  rcases w with k | k | k
  · exact ⟨e, _, k, raise_votes P ix iz⟩
  · exact False.elim (a.asymm hc ⟨a.1.symm, _, k, raise_votes P iy ix⟩)
  · exact False.elim (b.asymm hc ⟨b.1.symm, _, k, raise_votes P iz iy⟩)

def ranking (hp : Pareto f) (hc : Coherent f) (P : Profile I A) : Ranking A where
  pref := Beats f P
  irrefl _ h := h.1 rfl
  total := beats_total hp P
  trans := beats_trans hp hc

/-- If a rule on all strict profiles picks one winner, rejects every unanimously beaten option
and never switches between winners with unchanged votes on their pair, ranking x above
distinct y whenever x can win with that split yields a strict social ranking respecting
unanimity and using only each pair’s votes. -/
theorem ranking_arrovian (hp : Pareto f) (hc : Coherent f) : Arrovian id (ranking hp hc) := by
  constructor
  · intro P x y e all
    rcases beats_total hp P e with a | ⟨_, Q, hq, ev⟩
    · exact a
    · rw [votes_reverse id Q e, votes_reverse id P e] at ev
      have eq := compl_injective ev
      exact False.elim (hp Q x y e (fun i => (Set.ext_iff.mp eq i).mpr (all i)) hq)
  · intro P Q x y e
    rw [joint_id, joint_id] at e
    simp only [ranking, Beats, e]

/-- For finitely many voters and all strict profiles on at least three alternatives, a rule
picking one winner, rejecting every unanimously beaten option and never switching between
winners with unchanged votes on their pair always selects one fixed voter’s favorite. -/
theorem dictator_of_coherent [Finite I] (t : Three A) (hp : Pareto f) (hc : Coherent f) :
    Dictator f := by
  obtain ⟨i, hi⟩ := (arrow t _).mp (ranking_arrovian hp hc)
  refine ⟨i, fun P y e => ?_⟩
  rw [← hi P]
  exact ⟨e, P, rfl, rfl⟩

/-- For finitely many voters and all strict profiles on at least three alternatives, a rule
picking one winner always selects one fixed voter’s favorite if it rejects every unanimously
beaten option and keeps the winner whenever each voter preserves every comparison in its favor
(Muller–Satterthwaite, 2.2.2). -/
theorem muller_satterthwaite [Finite I] (t : Three A) (hp : Pareto f) (h : Positive f) :
    Dictator f :=
  dictator_of_coherent t hp h.coherent

/-- For finitely many voters and all strict profiles on at least three alternatives, a rule
picking one winner always selects one fixed voter’s favorite if it rejects every unanimously
beaten option and no voter can gain by misreporting alone (Gibbard–Satterthwaite, 2.2.3). -/
theorem gibbard_satterthwaite [Finite I] (t : Three A) (hp : Pareto f)
    (h : StrategyProof f) : Dictator f :=
  muller_satterthwaite t hp (strategyproof_positive h)

end Choice
end Vohra.Arrow
