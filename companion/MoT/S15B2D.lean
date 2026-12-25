import MoT.S15B2C
import MoT.Anc15Def

/-!
# 15.B2, part D: both sides have one clock; the intervals of the beads (deterministic)

`clock_eq`: two lists whose positions agree at common times have the same clock. `interface_of`: from the clock of the left side, the statement of 15.B2,
if the whole inner length is infinite.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S15B2

open MoT.Anc

variable {γ : ℝ} {r : RawChain (Dec hWin 1)} {e e' : CutData} {s s' : Side}

/-- **Two lists whose positions agree at common times have the same clock.** -/
theorem clock_eq (H : SideOK γ r e s) (H' : SideOK γ r e' s')
    (hM : ∀ m m' x y, (e.out m).isSome → (e'.out m').isSome → 0 < x → 0 < y → e.idx m = e'.idx m' → tm e s m x = tm e' s' m' y →
      bankPos γ e.out s.opp m x = bankPos γ e'.out s'.opp m' y) {i : ℕ} (hi : (r i).isSome) :
    EqOn (clockOf γ r e s i) (clockOf γ r e' s' i) unitInterval := by
  have h1 : EqOn (clockOf γ r e s i) (clockOf γ r e' s' i)
      {v | v ∈ Ioo (0 : ℝ) 1 ∧ clockOf γ r e s i v = clockOf γ r e' s' i v} := fun v hv => hv.2
  refine h1.of_subset_closure (clockOf_cont H hi) (clockOf_cont H' hi) (fun v hv => Ioo_subset_Icc_self hv.1) ?_
  have h2 : Icc (0 : ℝ) 1 ⊆ closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]
  refine h2.trans (closure_minimal (fun v hv => ?_) isClosed_closure)
  refine mem_closure_iff.2 fun o ho hvo => ?_
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((ho.inter isOpen_Ioo).mem_nhds ⟨hvo, hv⟩)
  have hlt : a < b := hab.1.trans hab.2
  have ha : 0 ≤ max a 0 := le_max_right _ _
  have hab' : max a 0 < min b 1 :=
    (max_lt hab.1 hv.1).trans (lt_min hab.2 hv.2)
  obtain ⟨w, hw, hw'⟩ := common_time H hi ha hab' (min_le_right _ _)
  obtain ⟨m, x, hm, hmi, hx, e1⟩ := hw' e s H
  obtain ⟨m', y, hm', hmi', hy, e2⟩ := hw' e' s' H'
  have hwo := hsub ⟨(le_max_left _ _).trans_lt hw.1, hw.2.trans_le (min_le_left _ _)⟩
  refine ⟨w, hwo.1, hwo.2, ?_⟩
  have h3 := hM m m' x y hm hm' hx hy (hmi.trans hmi'.symm) (e1.trans e2.symm)
  rw [bankPos_clock H hm hx, bankPos_clock H' hm' hy, hmi, hmi', e1, e2] at h3
  exact h3

/-! ## The ends of the beads -/

theorem mass_univ (H : SideOK γ r e s) (i : ℕ) {A : Set ℝ} (hA : MeasurableSet A) (h : Ioo (0 : ℝ) 1 ⊆ A) :
    timeMass γ e s i A = len γ e s i := by
  rw [mass_apply H i hA, len]
  refine tsum_congr fun m => ?_
  split_ifs with hm
  · have h2 : Ioi (0 : ℝ) ⊆ tm e s m ⁻¹' A := fun x hx => h (tm_mem H hm.1 hx).2
    rw [inter_eq_right.2 h2, bankTotal, bankLen_inter γ _ _ univ, univ_inter]
  · rfl

theorem clock_zero (H : SideOK γ r e s) (i : ℕ) : clockOf γ r e s i 0 = pre γ r e s i := by
  have : timeMass γ e s i (Iio 0) = 0 := by
    rw [mass_apply H i measurableSet_Iio, ENNReal.tsum_eq_zero]
    intro m
    split_ifs with hm
    · rw [show tm e s m ⁻¹' Iio 0 ∩ Ioi 0 = ∅ from eq_empty_iff_forall_notMem.2 fun x ⟨h, hx⟩ => lt_asymm h (tm_mem H hm.1 hx).2.1,
        measure_empty]
    · rfl
  rw [clockOf, this, add_zero]

theorem clock_one (H : SideOK γ r e s) (i : ℕ) : clockOf γ r e s i 1 = pre γ r e s i + len γ e s i := by
  rw [clockOf, mass_univ H i measurableSet_Iio fun x hx => hx.2]

theorem len_pos (H : SideOK γ r e s) {i : ℕ} (hi : (r i).isSome) : 0 < len γ e s i := by
  rw [← mass_univ H i measurableSet_Ioo Subset.rfl]
  exact mass_pos H hi le_rfl zero_lt_one le_rfl

/-- A sum over the pieces is a sum over the beads. -/
theorem sum_beads (H : SideOK γ r e s) (Q : ℕ → Prop) :
    (∑' j, if (r j).isSome ∧ Q j then len γ e s j else 0) =
      ∑' m, if (e.out m).isSome ∧ Q (e.idx m) then bankTotal γ (fieldAt e.out m) s.opp else 0 := by
  have h1 : ∀ j, (if (r j).isSome ∧ Q j then len γ e s j else 0) = ∑' m, if ((r j).isSome ∧ Q j) ∧ (e.out m).isSome ∧ e.idx m = j
      then bankTotal γ (fieldAt e.out m) s.opp else 0 := fun j => by
    by_cases h : (r j).isSome ∧ Q j
    · simp only [h, and_self, true_and, ite_true]; rfl
    · simp only [h, false_and, ite_false, tsum_zero]
  simp_rw [h1]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun m => ?_
  rw [tsum_eq_single (e.idx m) fun j hj => ite_eq_right fun h => hj h.2.2.symm]
  by_cases hm : (e.out m).isSome
  · simp [hm, idx_some H hm]
  · simp [hm]

theorem pre_eq (H : SideOK γ r e s) (i : ℕ) :
    pre γ r e s i = ∑' j, if (r j).isSome ∧ lab r j < lab r i then len γ e s j else 0 :=
  (sum_beads H fun j => lab r j < lab r i).symm

/-- Two `if` with equivalent conditions agree, whatever the instances. -/
theorem ite_inst {α : Type*} {p q : Prop} (i1 : Decidable p) (i2 : Decidable q) (h : p ↔ q) (a b : α) :
    @ite α p i1 a b = @ite α q i2 a b := by
  obtain rfl : p = q := propext h
  congr

/-- `dense_intervals` with a name for the prefix sums. -/
theorem dense_of_prefix {J : Set ℕ} {f : ℕ → ℝ} (hf : InjOn f J) {N S : ℕ → ℝ≥0∞} (h0 : ∀ i ∈ J, 0 < N i)
    (hSe : ∀ i, S i = ∑' j, if j ∈ J ∧ f j < f i then N j else 0) (hS : ∀ i ∈ J, S i < ⊤)
    (hT : (∑' j, if j ∈ J then N j else 0) = ⊤) : Dense (⋃ i ∈ J, Ioo (S i) (S i + N i)) := by
  have h1 := dense_intervals hf h0 (fun i hi => hSe i ▸ hS i hi) hT
  simp_rw [← hSe] at h1
  exact h1

/-- **15.B2, deterministic part.** If the two inner banks match and the inner length of the left side is infinite, the clock of the left side has all
properties of the interface clock. -/
theorem interface_of {d : Side → CutData} (hr : S13C0.Labelled r) (H : ∀ s, SideOK γ r (d s) s)
    (hM : Matched γ (d .left) .right (d .right) .left)
    (hT : (∑' m, if ((d .left).out m).isSome then bankTotal γ (fieldAt (d .left).out m) .right else 0) = ⊤) :
    ∃ ℓ : ℕ → ℝ → ℝ≥0∞, InterfaceClock γ r d ℓ ∧
      (∀ i j, (r i).isSome → (r j).isSome → lab r i < lab r j → ℓ i 1 ≤ ℓ j 0) ∧
      Dense (⋃ i ∈ {i | (r i).isSome}, Ioo (ℓ i 0) (ℓ i 1)) := by
  have HL := H .left
  have HR := H .right
  refine ⟨clockOf γ r (d .left) .left, ⟨fun i hi => ⟨clockOf_mono HL hi, clockOf_cont HL hi⟩, fun s m x hm hx => ?_⟩, fun i j hi hj hij => ?_, ?_⟩
  · cases s
    · exact (bankPos_clock HL hm hx).symm
    · have h1 := clock_eq HL HR (fun m m' x y hm hm' hx hy hi ht => (hM.2.2 m m' x y hm hm' hx hy).1 ⟨hi, ht⟩) (idx_some HR hm)
      exact (h1 (Ioo_subset_Icc_self (tm_mem HR hm hx).2)).trans (bankPos_clock HR hm hx).symm
  · rw [clock_one HL, clock_zero HL, pre_eq HL i, pre_eq HL j]
    have h1 : len γ (d .left) .left i = ∑' l, if l = i then len γ (d .left) .left l else 0 := by rw [tsum_ite_eq]
    rw [h1, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun l => ?_
    by_cases hl : l = i
    · subst hl; simp [hi, hij]
    · by_cases hl' : (r l).isSome ∧ lab r l < lab r i
      · simp [hl, hl', hl'.2.trans hij]
      · simp [hl, hl']
  · have h1 := dense_of_prefix (J := {i | (r i).isSome}) (f := lab r) (fun i hi j hj h => hr i j hi hj h) (N := len γ (d .left) .left)
      (S := pre γ r (d .left) .left) (fun i hi => len_pos HL hi)
      (fun i => (pre_eq HL i).trans (tsum_congr fun j => ite_inst _ _ Iff.rfl _ _)) (fun i hi => (clock_fin HL hi zero_lt_one).1) (by
        have := sum_beads HL fun _ => True
        simp only [and_true] at this
        exact (tsum_congr fun j => ite_inst _ _ Iff.rfl _ _).trans (this.trans hT))
    refine h1.mono (iUnion₂_mono fun i hi => ?_)
    rw [clock_one HL, clock_zero HL]

end MoT.S15B2
