module

public import Vohra.Profiles.Basic

@[expose] public section

/-! Sections 4.2 and 5.1.  Numerical indices for the checker's full
product of reports, in the order used by `profiles`. -/

namespace Vohra.Profiles
variable {m n : ℕ}

/-- The index of entry i within the block selected by first report t. -/
def blockIndex (t : Fin n) (i : Fin (n ^ m)) : Fin (n ^ (m + 1)) :=
  ⟨n ^ m * t.val + i.val, by
    calc
      _ < n ^ m * t.val + n ^ m := Nat.add_lt_add_left i.isLt _
      _ = n ^ m * (t.val + 1) := (Nat.mul_succ _ _).symm
      _ ≤ n ^ m * n := Nat.mul_le_mul_left _ t.isLt
      _ = n ^ (m + 1) := (pow_succ n m).symm⟩

/-- The first agent's report is the most significant digit in base n. -/
def encode : {m n : ℕ} → Profile m n → Fin (n ^ m)
  | 0, _, _ => ⟨0, by simp⟩
  | _ + 1, _, r => blockIndex (r 0) (encode (Fin.tail r))

/-- Division by the block size gives the first report and the remainder indexes the remaining reports. -/
def decode : {m n : ℕ} → Fin (n ^ m) → Profile m n
  | 0, _, _ => Fin.elim0
  | m + 1, n, i =>
    let j := Fin.cast (pow_succ' n m) i
    Fin.cons j.divNat (decode j.modNat)

/-- With m further agents and n reports, prepending a report advances the index by that report times n raised to m. -/
theorem encode_cons (t : Fin n) (r : Profile m n) :
    (encode (Fin.cons t r : Profile (m + 1) n)).val = n ^ m * t.val + (encode r).val := by
  rw [encode, Fin.cons_zero, Fin.tail_cons]
  rfl

private theorem decode_blockIndex (t : Fin n) (i : Fin (n ^ m)) :
    decode (blockIndex t i) = Fin.cons t (decode i) := by
  let j := Fin.cast (pow_succ' n m) (blockIndex t i)
  have hd : j.divNat = t := by
    apply Fin.ext
    change (n ^ m * t.val + i.val) / n ^ m = t.val
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt),
      Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have hr : j.modNat = i := by
    apply Fin.ext
    change (n ^ m * t.val + i.val) % n ^ m = i.val
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  rw [decode]
  change (Fin.cons j.divNat (decode j.modNat) : Profile (m + 1) n) = _
  rw [hd, hr]

/-- For any number of agents each choosing from the same n reports, reading back a profile from
its base-n index with the first agent’s report most significant recovers the original profile,
including the empty one. -/
@[simp] theorem decode_encode (r : Profile m n) : decode (encode r) = r := by
  induction m with
  | zero => exact funext fun i => Fin.elim0 i
  | succ m ih => rw [encode, decode_blockIndex, ih, Fin.cons_self_tail]

/-- For m agents each choosing from the same n reports, reading any index from zero through nᵐ−1
as a profile and numbering it again with the first report most significant returns that index,
including when there are no agents. -/
@[simp] theorem encode_decode (i : Fin (n ^ m)) : encode (decode i) = i := by
  induction m with
  | zero => exact (Fin.eq_zero i).symm
  | succ m ih =>
    simp only [decode, encode, Fin.cons_zero, Fin.tail_cons, ih]
    exact Fin.ext (Nat.div_add_mod i.val (n ^ m))

/-- For m agents sharing n possible reports, decoding the nᵐ consecutive indices in base n with
the first report most significant gives exactly the checker’s full list of report combinations
in order, even when m or n is zero. -/
theorem profiles_eq_ofFn (m n : ℕ) : profiles m n = List.ofFn (@decode m n) := by
  induction m with
  | zero =>
    change [Fin.elim0] = List.ofFn (fun _ : Fin 1 => (Fin.elim0 : Profile 0 n))
    rw [List.ofFn_succ, List.ofFn_zero]
  | succ m ih =>
    rw [profiles, ih, List.flatMap_def, ← List.ofFn_eq_map]
    change _ = List.ofFn (fun i : Fin (n ^ m * n) => @decode (m + 1) n i)
    rw [List.ofFn_mul']
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext t
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact (decode_blockIndex t i).symm

/-- With m agents and n reports per agent the list contains n raised to m entries, including one when m and n are both zero. -/
@[simp] theorem length_profiles (m n : ℕ) : (profiles m n).length = n ^ m := by
  rw [profiles_eq_ofFn, List.length_ofFn]

/-- For all finite numbers of agents and reports, the profile list has no duplicate entries. -/
@[simp] theorem nodup_profiles (m n : ℕ) : (profiles m n).Nodup := by
  rw [profiles_eq_ofFn, List.nodup_ofFn]
  exact Function.LeftInverse.injective (@encode_decode m n)

/-- Looking up any finite profile at its encoded position in the existing list returns that profile. -/
@[simp] theorem getElem_profiles_encode (r : Profile m n) :
    (profiles m n)[(encode r).val]'(by rw [length_profiles]; exact (encode r).isLt) = r := by
  simp only [profiles_eq_ofFn, List.getElem_ofFn, Fin.eta, decode_encode]

/-- For m agents sharing n possible reports and a table with exactly nᵐ entries, looking up
every report combination in the checker’s order using the first report as the most significant
digit returns every entry in its original position. -/
theorem map_profiles_getElem {α : Type*} (a : Array α) (h : a.size = n ^ m) :
    (profiles m n).map (fun r => a[(encode r).val]'(by rw [h]; exact (encode r).isLt)) =
      a.toList := by
  rw [profiles_eq_ofFn, List.map_ofFn]
  apply List.ext_getElem
  · simp [h]
  intro i hi hj
  simp only [List.getElem_ofFn, Function.comp_apply, encode_decode, Array.getElem_toList]

end Vohra.Profiles
