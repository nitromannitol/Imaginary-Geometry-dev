import MoT.S15B2A
import MoT.S15B2B

/-!
# 15.B2, part C: the clock of one side (deterministic)

`e` lists the pieces of the side `s` in all beads. `timeMass` is the length of the inner bank in the bead `i`, as a measure on the times of the chord;
`pre` is the length of the inner bank in the earlier beads. The clock `clockOf i v = pre i + timeMass i (-∞, v)` reads the position `bankPos` at every
bank point (`bankPos_clock`), and it is a homeomorphism on `[0,1]` (`clockOf_mono`, `clockOf_cont`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S15B2

open MoT.Anc MoT.S13C1 MoT.S12E1
open IGBlueprint.Lib.N5_3Fin (Good)

variable {γ : ℝ} {r : RawChain (Dec hWin 1)} {e : CutData} {s : Side}

/-- **What is used of the list of one side**: the chords are simple, with contacts of length zero; positions on the inner bank are finite; the inner
lengths have no atoms and full support. -/
structure SideOK (γ : ℝ) (r : RawChain (Dec hWin 1)) (e : CutData) (s : Side) : Prop where
  list : e.Of γ half (walls (sideOf s)) r
  good : ∀ i l h c, r i = some (l, h, c) → Good (c 0) ∧ volume (c 0).realTrace = 0
  fin : ∀ m x, (e.out m).isSome → 0 < x → bankPos γ e.out s.opp m x < ⊤
  diffuse : ∀ m, (e.out m).isSome → diffuseSupport (Ioi 0) (bankLen γ (fieldAt e.out m) s.opp)

/-- The time on the chord of the inner bank point at distance `x` of the piece `m`. -/
abbrev tm (e : CutData) (s : Side) (m : ℕ) (x : ℝ) : ℝ := (e.piece m).u s.opp x

/-- The inner length in the bead `i`, on the times of the chord. -/
def timeMass (γ : ℝ) (e : CutData) (s : Side) (i : ℕ) : Measure ℝ :=
  Measure.sum fun m => if (e.out m).isSome ∧ e.idx m = i then (bankLen γ (fieldAt e.out m) s.opp).map (tm e s m) else 0

/-- The whole inner length in the bead `i`. -/
def len (γ : ℝ) (e : CutData) (s : Side) (i : ℕ) : ℝ≥0∞ :=
  ∑' m, if (e.out m).isSome ∧ e.idx m = i then bankTotal γ (fieldAt e.out m) s.opp else 0

/-- The inner length in the beads before the bead `i`. -/
def pre (γ : ℝ) (r : RawChain (Dec hWin 1)) (e : CutData) (s : Side) (i : ℕ) : ℝ≥0∞ :=
  ∑' m, if (e.out m).isSome ∧ lab r (e.idx m) < lab r i then bankTotal γ (fieldAt e.out m) s.opp else 0

/-- **The clock of the side `s`.** -/
def clockOf (γ : ℝ) (r : RawChain (Dec hWin 1)) (e : CutData) (s : Side) (i : ℕ) (v : ℝ) : ℝ≥0∞ :=
  pre γ r e s i + timeMass γ e s i (Iio v)

theorem bankLen_inter (γ : ℝ) (h : HField) (s : Side) (A : Set ℝ) : bankLen γ h s A = bankLen γ h s (A ∩ Ioi 0) := by
  unfold bankLen
  rw [Measure.restrict_apply' measurableSet_Ioi, Measure.restrict_apply' measurableSet_Ioi, inter_assoc, inter_self]

/-- The piece `m` of a list is on the side `s` of the chord in its bead. -/
theorem entry_on (H : SideOK γ r e s) {m : ℕ} (hm : (e.out m).isSome) :
    ∃ l h c, r (e.idx m) = some (l, h, c) ∧ On (c 0) s (e.piece m) := by
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l, h, c, hr, hp, -⟩ := H.list.1 m l' g hg
  refine ⟨l, h, c, hr, ?_⟩
  have ec : (fun _ : Fin 1 => c 0) = c := funext fun j => by rw [Subsingleton.elim j 0]
  unfold On
  rwa [ec]

theorem idx_some (H : SideOK γ r e s) {m : ℕ} (hm : (e.out m).isSome) : (r (e.idx m)).isSome := by
  obtain ⟨l, h, c, hr, -⟩ := entry_on H hm
  rw [hr]; rfl

/-- Two pieces of the list in one bead have disjoint intervals of time, and the labels give their order. -/
theorem entry_apart (H : SideOK γ r e s) {j m : ℕ} (hj : (e.out j).isSome) (hm : (e.out m).isSome) (hi : e.idx j = e.idx m) (hne : j ≠ m) :
    ((e.piece j).b s.opp ≤ (e.piece m).a s.opp ∧ (e.piece j).a .left < (e.piece m).a .left) ∨
      ((e.piece m).b s.opp ≤ (e.piece j).a s.opp ∧ ¬ (e.piece j).a .left < (e.piece m).a .left) := by
  obtain ⟨l, h, c, hr, hp⟩ := entry_on H hj
  obtain ⟨l', h', c', hr', hp'⟩ := entry_on H hm
  rw [hi, hr'] at hr
  cases hr
  have hc := (H.good _ _ _ _ hr').1
  rw [on_order hc hp hp' .left]
  rcases on_apart hc hp hp' (fun hU => hne (H.list.2.1 j m hj hm hi hU)) with h1 | h1
  · exact Or.inl ⟨h1, (on_runs hp _).2.1.trans_le h1⟩
  · exact Or.inr ⟨h1, not_lt.2 ((on_runs hp' _).2.1.le.trans h1)⟩

theorem tm_mem (H : SideOK γ r e s) {m : ℕ} (hm : (e.out m).isSome) {x : ℝ} (hx : 0 < x) :
    tm e s m x ∈ Ioo ((e.piece m).a s.opp) ((e.piece m).b s.opp) ∧ tm e s m x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨_, _, _, _, hp⟩ := entry_on H hm
  have h := on_time hp s.opp hx
  exact ⟨h, (on_runs hp s.opp).1.trans_lt h.1, h.2.trans_le (on_runs hp s.opp).2.2.1⟩

theorem mass_apply (H : SideOK γ r e s) (i : ℕ) {A : Set ℝ} (hA : MeasurableSet A) : timeMass γ e s i A =
    ∑' m, if (e.out m).isSome ∧ e.idx m = i then bankLen γ (fieldAt e.out m) s.opp (tm e s m ⁻¹' A ∩ Ioi 0) else 0 := by
  rw [timeMass, Measure.sum_apply _ hA]
  refine tsum_congr fun m => ?_
  split_ifs with h
  · obtain ⟨_, _, _, _, hp⟩ := entry_on H h.1
    have h1 : AEMeasurable (tm e s m) (bankLen γ (fieldAt e.out m) s.opp) :=
      (on_runs hp s.opp).2.2.2.1.aemeasurable measurableSet_Ioi
    rw [Measure.map_apply_of_aemeasurable h1 hA, bankLen_inter]
  · rfl

theorem bank_atom (H : SideOK γ r e s) {m : ℕ} (hm : (e.out m).isSome) (x : ℝ) : bankLen γ (fieldAt e.out m) s.opp {x} = 0 :=
  (H.diffuse m hm).1 x

theorem mass_atom (H : SideOK γ r e s) (i : ℕ) (v : ℝ) : timeMass γ e s i {v} = 0 := by
  rw [mass_apply H i (measurableSet_singleton v), ENNReal.tsum_eq_zero]
  intro m
  split_ifs with h
  · obtain ⟨_, _, _, _, hp⟩ := entry_on H h.1
    have hs : (tm e s m ⁻¹' {v} ∩ Ioi 0).Subsingleton := fun x hx y hy =>
      (on_runs hp s.opp).2.2.2.2.1.injOn hx.2 hy.2 ((show tm e s m x = v from hx.1).trans (show tm e s m y = v from hy.1).symm)
    rcases hs.eq_empty_or_singleton with e' | ⟨x, e'⟩
    · rw [e', measure_empty]
    · rw [e']; exact bank_atom H h.1 x
  · rfl

/-- **The clock reads the position on the bank.** -/
theorem bankPos_clock (H : SideOK γ r e s) {m : ℕ} (hm : (e.out m).isSome) {x : ℝ} (hx : 0 < x) :
    bankPos γ e.out s.opp m x = clockOf γ r e s (e.idx m) (tm e s m x) := by
  have hL : bankLen γ (fieldAt e.out m) s.opp (Ioc 0 x) = ∑' j, if j = m then bankLen γ (fieldAt e.out m) s.opp (Ioc 0 x) else 0 := by
    rw [tsum_ite_eq]
  unfold bankPos clockOf pre
  rw [mass_apply H _ measurableSet_Iio, hL, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine tsum_congr fun j => ?_
  by_cases hj : (e.out j).isSome
  swap
  · have : j ≠ m := fun h => hj (h ▸ hm)
    simp [hj, this]
  obtain ⟨_, _, _, _, hp⟩ := entry_on H hm
  obtain ⟨_, _, _, _, hq⟩ := entry_on H hj
  have hlab := H.list.2.2.2 j m hj hm
  by_cases hi : e.idx j = e.idx m
  swap
  · have h1 : j ≠ m := fun h => hi (h ▸ rfl)
    have h2 : lab e.out j < lab e.out m ↔ lab r (e.idx j) < lab r (e.idx m) := by rw [hlab]; simp [hi]
    simp [hj, h1, h2, hi]
  have h0 : ¬ lab r (e.idx j) < lab r (e.idx m) := by rw [hi]; exact lt_irrefl _
  by_cases hjm : j = m
  · subst hjm
    have h1 : tm e s j ⁻¹' Iio (tm e s j x) ∩ Ioi 0 = Ioo 0 x := by
      ext y
      constructor
      · rintro ⟨h, hy⟩; exact ⟨hy, ((on_runs hp s.opp).2.2.2.2.1.lt_iff_lt hy hx).1 h⟩
      · rintro ⟨hy, h⟩; exact ⟨(on_runs hp s.opp).2.2.2.2.1 hy hx h, hy⟩
    have h2 : bankLen γ (fieldAt e.out j) s.opp (Ioc 0 x) = bankLen γ (fieldAt e.out j) s.opp (Ioo 0 x) := by
      refine le_antisymm ?_ (measure_mono Ioo_subset_Ioc_self)
      rw [← Ioo_union_right hx]
      exact (measure_union_le _ _).trans (by rw [bank_atom H hm, add_zero])
    simp [hj, h1, h2]
  · rcases entry_apart H hj hm hi hjm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : tm e s j ⁻¹' Iio (tm e s m x) ∩ Ioi 0 = Ioi 0 := inter_eq_right.2 fun y hy =>
        (on_time hq s.opp hy).2.trans ((h1.trans_lt (on_time hp s.opp hx).1))
      have h4 : lab e.out j < lab e.out m := hlab.2 (Or.inr ⟨hi, h2⟩)
      have h5 : bankTotal γ (fieldAt e.out j) s.opp = bankLen γ (fieldAt e.out j) s.opp (Ioi 0) := by
        rw [bankTotal, bankLen_inter, univ_inter]
      rw [h3]
      simp [hj, h4, hjm, hi, h5]
    · have h3 : tm e s j ⁻¹' Iio (tm e s m x) ∩ Ioi 0 = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun y ⟨h, hy⟩ => ?_
        exact lt_asymm h (((on_time hp s.opp hx).2.trans_le h1).trans (on_time hq s.opp hy).1)
      have h4 : ¬ lab e.out j < lab e.out m := fun h => (hlab.1 h).elim h0 fun h => h2 h.2
      rw [h3]
      simp [h4, hjm, h0]

/-- A time at which the chord is in the open half-plane is the time of a bank point of the list. -/
theorem cover_at (H : SideOK γ r e s) {i : ℕ} {l : ℝ} {h : HField} {c : Fin 1 → Curve} (hi : r i = some (l, h, c)) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (hh : (c 0).run v ∈ half) : ∃ m x, (e.out m).isSome ∧ e.idx m = i ∧ 0 < x ∧ tm e s m x = v := by
  have hc := (H.good _ _ _ _ hi).1
  have ec : (fun _ : Fin 1 => c 0) = c := funext fun j => by rw [Subsingleton.elim j 0]
  obtain ⟨p, hp, hpv⟩ := on_cover hc hv hh s
  have hp' := hp
  unfold On at hp'
  rw [ec] at hp'
  obtain ⟨m, hm, hmi, hU⟩ := H.list.2.2.1 i l h c hi p hp'
  obtain ⟨l', h', c', hr, hq⟩ := entry_on H hm
  rw [hmi, hi] at hr
  cases hr
  obtain ⟨h1, h2⟩ := on_same hc hp hq hU.symm
  rw [h1, h2, ← (on_runs hq s.opp).2.2.2.2.2] at hpv
  obtain ⟨x, hx, e'⟩ := hpv
  exact ⟨m, x, hm, hmi, hx, e'⟩

/-- In every interval of time there is a time at which both sides, and any other list, have a bank point. -/
theorem common_time (H : SideOK γ r e s) {i : ℕ} (hi : (r i).isSome) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ v ∈ Ioo a b, ∀ e' s', SideOK γ r e' s' → ∃ m x, (e'.out m).isSome ∧ e'.idx m = i ∧ 0 < x ∧ tm e' s' m x = v := by
  obtain ⟨⟨l, h, c⟩, e1⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨hc, h0⟩ := H.good _ _ _ _ e1
  obtain ⟨v, hv, hh⟩ := exists_inside hc h0 ha hab hb
  exact ⟨v, hv, fun e' s' H' => cover_at H' e1 ⟨ha.trans hv.1.le, hv.2.le.trans hb⟩ hh⟩

theorem mass_pos (H : SideOK γ r e s) {i : ℕ} (hi : (r i).isSome) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < timeMass γ e s i (Ioo a b) := by
  obtain ⟨v, hv, hv'⟩ := common_time H hi ha hab hb
  obtain ⟨m, x, hm, hmi, hx, rfl⟩ := hv' e s H
  obtain ⟨_, _, _, _, hp⟩ := entry_on H hm
  rw [mass_apply H i measurableSet_Ioo]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum m)
  rw [ite_eq_left ⟨hm, hmi⟩]
  refine (H.diffuse m hm).2 _ inter_subset_right ?_ ⟨x, hv, hx⟩
  rw [inter_comm]
  exact (on_runs hp s.opp).2.2.2.1.isOpen_inter_preimage isOpen_Ioi isOpen_Ioo

theorem clock_fin (H : SideOK γ r e s) {i : ℕ} (hi : (r i).isSome) {v : ℝ} (hv : v < 1) :
    pre γ r e s i < ⊤ ∧ timeMass γ e s i (Iio v) < ⊤ := by
  obtain ⟨w, hw, hw'⟩ := common_time H hi (le_max_right v 0) (max_lt hv zero_lt_one) le_rfl
  obtain ⟨m, x, hm, hmi, hx, rfl⟩ := hw' e s H
  have h1 := H.fin m x hm hx
  rw [bankPos_clock H hm hx, hmi, clockOf, ENNReal.add_lt_top] at h1
  exact ⟨h1.1, (measure_mono (Iio_subset_Iio ((le_max_left _ _).trans hw.1.le))).trans_lt h1.2⟩

theorem clockOf_mono (H : SideOK γ r e s) {i : ℕ} (hi : (r i).isSome) : StrictMonoOn (clockOf γ r e s i) unitInterval :=
  fun _ ha _ hb hab => ENNReal.add_lt_add_left (clock_fin H hi zero_lt_one).1.ne
    (clock_mono (fun _ hv => (clock_fin H hi hv).2) (fun _ _ h1 h2 h3 => mass_pos H hi h1 h2 h3) ha hb hab)

theorem clockOf_cont (H : SideOK γ r e s) {i : ℕ} (hi : (r i).isSome) : ContinuousOn (clockOf γ r e s i) unitInterval :=
  continuousOn_const.add (clock_cont (mass_atom H i) fun _ hv => (clock_fin H hi hv).2)

end MoT.S15B2
