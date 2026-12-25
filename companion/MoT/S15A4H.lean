import MoT.S15A4B
import MoT.S15A4G
import MoT.S04C3A

/-!
# 15.A42, part H: chains which agree up to a level, and the chain which is read near the root

`trunc_part`: the record at the level `L` is read from an initial part of the chain, if this part has size at least `L`.
`raw γ r (b, g, k)`: the beads in the gaps of the stub `k`, for the field `g + b` on the half-disk of radius `r`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A4

open MoT.Anc MoT.Sk15

variable {X : Type} {r s : RawChain X} {f : X → ℝ≥0∞} {L : ℝ≥0∞} {P : ℕ → Prop}

/-! ## An initial part -/

/-- The entries with the property `P`. -/
def part (P : ℕ → Prop) (s : RawChain X) : RawChain X := fun n => if P n then s n else none

theorem part_eq {n : ℕ} (h : P n) : part P s n = s n := ite_eq_left h
theorem part_none {n : ℕ} (h : ¬ P n) : part P s n = none := ite_eq_right h
theorem part_some {n : ℕ} : (part P s n).isSome ↔ P n ∧ (s n).isSome := by
  by_cases h : P n
  · rw [part_eq h]; simp [h]
  · rw [part_none h]; simp [h]

theorem trunc_part (hP : ∀ m m', (s m).isSome → (s m').isSome → P m → ¬ P m' → lab s m < lab s m')
    (hL : L ≤ ∑' n, entry f (part P s) n) : rawTrunc f L (part P s) = rawTrunc f L s := by
  funext n
  by_cases hs : (s n).isSome
  swap
  · have h1 : s n = none := Option.not_isSome_iff_eq_none.1 hs
    have h2 : part P s n = none := by unfold part; rw [h1, ite_self]
    unfold rawTrunc; rw [h1, h2, ite_self, ite_self]
  by_cases hn : P n
  · have e : part P s n = s n := part_eq hn
    have hpre : rawPre f (part P s) n = rawPre f s n := by
      refine tsum_congr fun j => ?_
      by_cases hj : P j
      · have ej : part P s j = s j := part_eq hj
        have l1 : lab (part P s) n = lab s n := by unfold lab; rw [e]
        have l2 : lab (part P s) j = lab s j := by unfold lab; rw [ej]
        have l3 : entry f (part P s) j = entry f s j := by unfold entry; rw [ej]
        by_cases H : (s j).isSome ∧ lab s j < lab s n
        · have H' : (part P s j).isSome ∧ lab (part P s) j < lab (part P s) n := by rw [l1, l2, ej]; exact H
          rw [ite_eq_left H, ite_eq_left H', l3]
        · have H' : ¬ ((part P s j).isSome ∧ lab (part P s) j < lab (part P s) n) := by rw [l1, l2, ej]; exact H
          rw [ite_eq_right H, ite_eq_right H']
      · have h1 : ¬ ((s j).isSome ∧ lab s j < lab s n) := fun h => (hP n j hs h.1 hn hj).not_gt h.2
        have h2 : ¬ ((part P s j).isSome ∧ lab (part P s) j < lab (part P s) n) := fun h => hj (part_some.1 h.1).1
        rw [ite_eq_right h1, ite_eq_right h2]
    unfold rawTrunc; rw [hpre, e]
  · have h1 : L ≤ rawPre f s n := hL.trans (ENNReal.tsum_le_tsum fun j => by
      by_cases hj : (part P s j).isSome
      · obtain ⟨hjP, hsj⟩ := part_some.1 hj
        rw [ite_eq_left ⟨hsj, hP j n hsj hs hjP hn⟩]; unfold entry; rw [part_eq hjP]
      · have : entry f (part P s) j = 0 := by simp [entry, Option.not_isSome_iff_eq_none.1 hj]
        rw [this]; exact zero_le)
    unfold rawTrunc; rw [part_none hn, ite_self, ite_eq_right h1.not_gt]

theorem sum_sub (f : X → ℝ≥0∞) (r : RawChain X) : ∑' n, entry f r n = ∑' n : {n // (r n).isSome}, entry f r n.1 := by
  refine (tsum_subtype_eq_of_support_subset (s := {j | (r j).isSome}) fun j hj => ?_).symm
  by_contra h
  exact hj (by simp [entry, Option.not_isSome_iff_eq_none.1 h])

theorem sum_same (f : X → ℝ≥0∞) (h : SameChain r s) : ∑' n, entry f r n = ∑' n, entry f s n := by
  obtain ⟨e, h1, -⟩ := h
  rw [sum_sub, sum_sub, ← e.tsum_eq]
  exact tsum_congr fun n => entry_same f e h1 n

/-- **The record is read from an initial part of size at least `L`.** -/
theorem trunc_mk_eq (hP : ∀ m m', (s m).isSome → (s m').isSome → P m → ¬ P m' → lab s m < lab s m') (h : SameChain r (part P s))
    (hL : L ≤ ∑' n, entry f r n) : Chain.trunc f L (Chain.mk s) = Chain.trunc f L (Chain.mk r) := by
  rw [Chain.trunc_mk, Chain.trunc_mk, ← trunc_part hP (hL.trans_eq (sum_same f h))]
  exact Quotient.sound (rawTrunc_same f L h.symm)

/-- Two chains with the same positions and the same objects at each position. -/
theorem same_of_key (κ : ℕ → ℝ) (h1 : ∀ n, (r n).isSome → ∃ m, (s m).isSome ∧ κ m = lab r n)
    (h2 : ∀ m, (s m).isSome → ∃ n, (r n).isSome ∧ κ m = lab r n)
    (h3 : ∀ n m p q, r n = some p → s m = some q → κ m = lab r n → p.2 = q.2)
    (h4 : ∀ m m', (s m).isSome → (s m').isSome → (lab s m < lab s m' ↔ κ m < κ m'))
    (h5 : ∀ n n', (r n).isSome → (r n').isSome → lab r n = lab r n' → n = n')
    (h6 : ∀ m m', (s m).isSome → (s m').isSome → κ m = κ m' → m = m') : SameChain r s := by
  choose φ hφ hκ using fun n : {n // (r n).isSome} => h1 n.1 n.2
  have bij : Function.Bijective (fun n : {n // (r n).isSome} => (⟨φ n, hφ n⟩ : {m // (s m).isSome})) := by
    constructor
    · intro n n' e
      have e' : φ n = φ n' := congrArg Subtype.val e
      exact Subtype.ext (h5 _ _ n.2 n'.2 (by rw [← hκ n, ← hκ n', e']))
    · rintro ⟨m, hm⟩
      obtain ⟨n, hn, e⟩ := h2 m hm
      exact ⟨⟨n, hn⟩, Subtype.ext (h6 _ _ (hφ _) hm ((hκ _).trans e.symm))⟩
  refine ⟨Equiv.ofBijective _ bij, fun n => ?_, fun n m => ?_⟩
  · exact h3 n.1 (φ n) _ _ (Option.some_get n.2).symm (Option.some_get (hφ n)).symm (hκ n)
  · rw [← lab_eq n.2, ← lab_eq m.2, ← hκ n, ← hκ m, ← h4 _ _ (hφ n) (hφ m), lab_eq (hφ n), lab_eq (hφ m)]; rfl

/-! ## A list without repetitions -/

variable {g : ℕ → Option (ℝ × X)}

theorem canon_exists {n : ℕ} (h : (g n).isSome) : ∃ n', (canon g n').isSome ∧ lab (canon g) n' = lab g n := by
  have hp : ∃ k, (g k).isSome ∧ lab g k = lab g n := ⟨n, h, rfl⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hp
  have e : canon g (Nat.find hp) = g (Nat.find hp) := by
    refine ite_eq_right ?_
    rintro ⟨k, hk, h3, -, h4⟩
    exact Nat.find_min hp hk ⟨h3, h4.trans h2⟩
  exact ⟨_, e ▸ h1, (congrArg (fun o : Option (ℝ × X) => (o.map Prod.fst).getD 0) e).trans h2⟩

theorem canon_lab {n : ℕ} (h : (canon g n).isSome) : lab (canon g) n = lab g n := by unfold lab; rw [(canon_some h).1]

theorem canon_inj {n m : ℕ} (hn : (canon g n).isSome) (hm : (canon g m).isSome) (e : lab (canon g) n = lab (canon g) m) : n = m := by
  rw [canon_lab hn, canon_lab hm] at e
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (canon_some hm).2 n h ((canon_some hn).1 ▸ hn) e
  · exact (canon_some hn).2 m h ((canon_some hm).1 ▸ hm) e.symm

/-! ## The chain which is read near the root -/

/-- Height, field near the root, stub. -/
abbrev Dat (r : ℝ) : Type := ℝ × Fld (ballWin hWin r) × Curve

/-- A dense sequence of times. -/
def ts (n : ℕ) : ℝ := TopologicalSpace.denseSeq ℝ n

/-- The bead in the gap at `-t` can be read. -/
def GapOk (r : ℝ) (k : Curve) (t : ℝ) : Prop :=
  0 < t ∧ IsGap k t ∧ Ok (off r k) (base k t) (-(lo k t : ℂ)) (-(hi k t : ℂ))

/-- The chart of the bead in the gap at `-t`. -/
def kchart (r : ℝ) (k : Curve) (t : ℝ) : ℂ → ℂ := chartAt (off r k) (base k t) (-(lo k t : ℂ)) (-(hi k t : ℂ))

/-- The field of this bead. -/
def kfield (γ r : ℝ) (p : Dat r) (t : ℝ) : HField := chg γ hWin (kchart r p.2.2 t) (shift p.2.1 p.1)

def list (γ r : ℝ) (p : Dat r) : RawChain HField := fun n =>
  if _h : GapOk r p.2.2 (ts n) then some (lo p.2.2 (ts n), kfield γ r p (ts n)) else none

/-- **The beads in the gaps of the stub**, each once, labelled by their first points. -/
def raw (γ r : ℝ) (p : Dat r) : RawChain HField := canon (list γ r p)

theorem GapOk.conf {r t : ℝ} {k : Curve} (h : GapOk r k t) : Conf (kchart r k t) hWin (ballWin hWin r) :=
  h.2.2.conf (by rw [points_off]; exact sdiff_subset)

theorem meas_gapOk (r t : ℝ) : MeasurableSet {k | GapOk r k t} :=
  (MeasurableSet.const _).inter ((meas_gap t).inter (meas_ok (meas_off r) (meas_base t)
    (Complex.measurable_ofReal.comp (meas_lo t)).neg (Complex.measurable_ofReal.comp (meas_hi t)).neg))

theorem meas_kchart (r t : ℝ) (z : ℂ) : Measurable fun k => kchart r k t z := by
  have h1 : Measurable fun k => (-(lo k t : ℂ)) := (Complex.measurable_ofReal.comp (meas_lo t)).neg
  have h2 : Measurable fun k => (-(hi k t : ℂ)) := (Complex.measurable_ofReal.comp (meas_hi t)).neg
  exact meas_chartAt (meas_off r) (meas_base t) h1 h2 z

attribute [local irreducible] kchart GapOk in
theorem meas_chg (γ r t : ℝ) :
    Measurable fun q : Fld (ballWin hWin r) × {k : Curve // GapOk r k t} => chg γ hWin (kchart r q.2.1 t) q.1 := by
  have hc : ∀ k : {k : Curve // GapOk r k t}, Conf (kchart r k.1 t) hWin (ballWin hWin r) := fun k => k.2.conf
  have hF : ∀ z ∈ points hWin, Measurable fun k : {k : Curve // GapOk r k t} => kchart r k.1 t z := fun z _ =>
    (meas_kchart r t z).comp measurable_subtype_coe
  exact S05M6.measurable_chg_family γ hc hF

attribute [local irreducible] kchart GapOk lo in
theorem meas_entryAt (γ r t : ℝ) :
    Measurable fun q : {p : Dat r | GapOk r p.2.2 t} => (some (lo q.1.2.2 t, kfield γ r q.1 t) : Option (ℝ × HField)) := by
  have hk : Measurable fun q : {p : Dat r | GapOk r p.2.2 t} => q.1.2.2 := (measurable_snd.comp measurable_snd).comp measurable_subtype_coe
  have hg : Measurable fun q : {p : Dat r | GapOk r p.2.2 t} => q.1.2.1 := (measurable_fst.comp measurable_snd).comp measurable_subtype_coe
  have hb : Measurable fun q : {p : Dat r | GapOk r p.2.2 t} => q.1.1 := measurable_fst.comp measurable_subtype_coe
  have h2 : Measurable fun q : {p : Dat r | GapOk r p.2.2 t} => shift q.1.2.1 q.1.1 := S04C3.meas_shift hg hb
  have h3 : Measurable fun q : {p : Dat r | GapOk r p.2.2 t} => (⟨q.1.2.2, q.2⟩ : {k : Curve // GapOk r k t}) := hk.subtype_mk
  have h5 : Measurable fun q : {p : Dat r | GapOk r p.2.2 t} => kfield γ r q.1 t := (meas_chg γ r t).comp (h2.prodMk h3)
  have h6 : Measurable fun q : {p : Dat r | GapOk r p.2.2 t} => lo q.1.2.2 t := (meas_lo t).comp hk
  exact measurable_some.comp (h6.prodMk h5)

attribute [local irreducible] kfield GapOk lo in
theorem meas_list (γ r : ℝ) : Measurable (list γ r) := by
  refine measurable_pi_iff.2 fun n => ?_
  have hk : Measurable fun p : Dat r => p.2.2 := measurable_snd.comp measurable_snd
  have hB : MeasurableSet {p : Dat r | GapOk r p.2.2 (ts n)} := hk (meas_gapOk r (ts n))
  have hN : Measurable fun _ : ({p : Dat r | GapOk r p.2.2 (ts n)}ᶜ : Set (Dat r)) => (none : Option (ℝ × HField)) := measurable_const
  exact Measurable.dite (meas_entryAt γ r (ts n)) hN hB

theorem meas_raw (γ r : ℝ) : Measurable (raw γ r) := meas_canon.comp (meas_list γ r)

/-- The rule. -/
def rule (γ L r : ℝ) (p : Dat r) : Chain (Bead γ) := record γ L (plainBeads γ (raw γ r p))

/-- The test of success. -/
def test (γ L r : ℝ) : Set (Dat r) := {p | ENNReal.ofReal L ≤ ∑' n, entry (beadLen γ .left) ((raw γ r p).map (Bead.of γ)) n}

theorem meas_rule (γ L r : ℝ) : Measurable (rule γ L r) := (meas_record γ L).comp ((measurable_plainBeads γ).comp (meas_raw γ r))

theorem meas_test (γ L r : ℝ) : MeasurableSet (test γ L r) :=
  measurableSet_le measurable_const (Measurable.tsum fun n =>
    (meas_entry (meas_beadLen γ .left) n).comp ((RawChain.measurable_map (Bead.measurable_of γ)).comp (meas_raw γ r)))

theorem list_some {γ r : ℝ} {p : Dat r} {n : ℕ} {q : ℝ × HField} (h : list γ r p n = some q) :
    GapOk r p.2.2 (ts n) ∧ q = (lo p.2.2 (ts n), kfield γ r p (ts n)) := by
  by_cases h1 : GapOk r p.2.2 (ts n)
  · have e : list γ r p n = some (lo p.2.2 (ts n), kfield γ r p (ts n)) := dite_eq_left h1
    exact ⟨h1, (Option.some.inj (e.symm.trans h)).symm⟩
  · have e : list γ r p n = none := dite_eq_right h1
    rw [e] at h; exact absurd h (by simp)

theorem raw_some {γ r : ℝ} {p : Dat r} {n : ℕ} {q : ℝ × HField} (h : raw γ r p n = some q) :
    GapOk r p.2.2 (ts n) ∧ q = (lo p.2.2 (ts n), kfield γ r p (ts n)) :=
  list_some ((canon_some (g := list γ r p) (n := n) (by show (raw γ r p n).isSome; rw [h]; rfl)).1.symm.trans h)

end MoT.S15A4
