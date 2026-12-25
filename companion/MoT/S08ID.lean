import MoT.S08IC
import MoT.S08BA
import MoT.Sk08Def
import MoT.S08AB

/-!
# Piece 8i1, part D: the chord read backwards; the end of the block is known at each reverse time

* `Good a`: the chord is regular (`S08A.Chord`) and its driver and force points are continuous; `ae_good`.
* `ae_not_zero`: a fixed positive time is almost surely not a contact time.
* `known_end`: for `t > 0`, `T ≠ t`, the event `T ≤ t` says that the reversed gap is zero just before `t`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open InteractingSLE.MartChar.RealFlow (rightImg continuousOn_rightImg le_rightImg volume_rightImg_eq_zero)
open scoped Real NNReal ENNReal Classical

namespace MoT.S08I
open Anc8 S08A S08B Sk08

structure Good (a : Stage) : Prop where
  ch : Chord a
  cts : Cts a

variable {k w : ℝ}

theorem ordered_one (ρ : ℝ) : (Word.one .right 0 ρ).ordered := by
  have h0 : ∀ i j : Fin (Word.one .right 0 ρ).right.length, i = j := fun i j => by
    have hi : i.1 < 1 := i.2; have hj : j.1 < 1 := j.2; exact Fin.ext (by omega)
  have hR : ∀ i, (Word.one .right 0 ρ).xR i = 0 := fun i => by
    rw [h0 i ⟨0, Nat.one_pos⟩]; rfl
  refine ⟨fun i => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
  · exact absurd i.2 (Nat.not_lt_zero _)
  · exact absurd i.2 (Nat.not_lt_zero _)
  · rw [hR, hR]
  · rw [hR]

theorem ae_good (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) : ∀ᵐ a ∂stageLaw k (.one .right 0 (w - 2)), Good a := by
  have h1 : ∀ᵐ a ∂stageLaw k (.one .right 0 (w - 2)), a ∈ {a | Cts a} :=
    N6_2Parts.ae_stageLaw_of (StageLaw.exists_isStageLaw hk0 (ordered_one _)) measurableSet_cts fun e X hR => by
      filter_upwards [hR.2.2] with ω hω using ⟨hω.1.1, hω.1.2.1⟩
  filter_upwards [h1, ae_chord hk0 hk hw] with a h1 h2 using ⟨h2, h1⟩

theorem measurable_life : Measurable fun a : Stage => a.life := by
  have h : Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) := comap_measurable _
  have h1 : Measurable fun a : Drive => (a.W, a.V, a.life, decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) := comap_measurable _
  exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (h1.comp (measurable_fst.comp h))))

/-- **A fixed positive time is no contact time.** -/
theorem ae_not_zero (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ a ∂stageLaw k (.one .right 0 (w - 2)), t ∉ zeros a := by
  have hS : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life → a.V .right 0 t ≠ a.W t} := by
    have e : {a : Stage | (t : ℝ≥0∞) < a.life → a.V .right 0 t ≠ a.W t} = {a : Stage | (t : ℝ≥0∞) < a.life}ᶜ ∪ {a : Stage | a.V .right 0 t = a.W t}ᶜ := by
      ext a; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    rw [e]
    exact (measurableSet_lt measurable_const measurable_life).compl.union (measurableSet_eq_fun (measurable_V t) (measurable_W t)).compl
  have h1 := N6_2Parts.ae_stageLaw_of (StageLaw.exists_isStageLaw hk0 (ordered_one (w - 2))) hS fun e X hR => by
    obtain ⟨-, ⟨F, B, hP, hE⟩, -⟩ := hR
    filter_upwards [InteractingSLE.RLC.OrdLate.fixedTimeGapStatement hk0 _ _ _ _ (ordered_one (w - 2)) e.law F _ _ _ B _ hE t ht] with ω hω hl
    exact ((hω hl).2 ⟨0, Nat.one_pos⟩).symm
  filter_upwards [h1, ae_chord hk0 hk hw] with a h1 h2 h3
  exact h1 (h2.shore.top ▸ ENNReal.coe_lt_top) h3

variable {a : Stage} (h : Good a)
include h

theorem Good.zero_mem : (0 : ℝ≥0) ∈ zeros a := (mem_zeros h.ch).2 (by rw [h.ch.start]; simp)

theorem Good.W_zero : a.W 0 = 0 := h.ch.shore.zero

theorem Good.V_zero : a.V .right 0 0 = 0 := by
  have : a.V .right 0 0 = a.W 0 := h.zero_mem
  rw [this, h.W_zero]

theorem Good.gap_nonneg (t : ℝ≥0) : a.W t ≤ a.V .right 0 t := by
  have h1 := le_rightImg (cW h.ch) 0 t.coe_nonneg
  rw [← h.ch.force] at h1
  simpa [Drive.realDriver] using h1

omit h in
theorem chordGap_eq (a : Stage) (T t : ℝ≥0) : chordForce a T t - chordTip a T t = chordGap a T t := by
  simp only [chordForce, chordTip, chordGap]; ring

theorem Good.gap_after {T t : ℝ≥0} (hT : T ≤ t) : chordGap a T t = 0 := by
  rw [chordGap, tsub_eq_zero_of_le hT, h.V_zero, h.W_zero, sub_zero]

theorem Good.continuous_gap (T : ℝ≥0) : Continuous (chordGap a T) := by
  have h1 : Continuous fun t : ℝ≥0 => T - t := continuous_const.sub continuous_id
  exact ((h.cts.2 _ _).comp h1).sub (h.cts.1.comp h1)

/-- The contact times contain no interval. -/
theorem Good.no_interval {r s : ℝ≥0} (hrs : r < s) : ¬ Ioo r s ⊆ zeros a := by
  intro hsub
  have h0 := volume_rightImg_eq_zero (cW h.ch) 0
  have h1 : Ioo (r : ℝ) s ⊆ {t : ℝ | 0 ≤ t ∧ rightImg a.realDriver 0 t = a.realDriver t} := fun t ht => by
    have ht0 : 0 ≤ t := r.coe_nonneg.trans ht.1.le
    lift t to ℝ≥0 using ht0
    refine ⟨t.coe_nonneg, ?_⟩
    have h2 : a.V .right 0 t = a.W t := hsub ⟨NNReal.coe_lt_coe.1 ht.1, NNReal.coe_lt_coe.1 ht.2⟩
    rw [← h.ch.force, h2]; simp [Drive.realDriver]
  have h2 := measure_mono_null h1 h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at h2
  exact h2.not_gt (NNReal.coe_lt_coe.2 hrs)

/-- **The end is known**: at a time `t ≠ T` the block has ended if and only if the reversed gap is zero on some `[q, t]`, `q < t`. -/
theorem Good.known_end {T t : ℝ≥0} (hT : T ≠ t) :
    T ≤ t ↔ ∃ k, pt' k < t ∧ ∀ j, pt' k ≤ pt' j → pt' j ≤ t → chordGap a T (pt' j) = 0 := by
  constructor
  · intro hle
    obtain ⟨_, h1, k, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 (lt_of_le_of_ne hle hT))
    exact ⟨k, h1.2, fun j hj _ => h.gap_after (h1.1.le.trans hj)⟩
  · rintro ⟨k, hk, H⟩
    by_contra! hlt
    refine h.no_interval (tsub_lt_tsub_left_of_le hlt.le hk) fun s hs => ?_
    have hsT : s ≤ T := hs.2.le.trans tsub_le_self
    have h1 : ∀ r ∈ Ioo (pt' k) t, chordGap a T r = 0 := by
      have hc : IsClosed {r | chordGap a T r = 0} := isClosed_eq (h.continuous_gap T) continuous_const
      intro r hr
      by_contra hne
      obtain ⟨_, ⟨h2, h3⟩, j, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ (isOpen_Ioo.inter hc.isOpen_compl) ⟨r, hr, hne⟩
      exact h3 (H j h2.1.le h2.2.le)
    have h2 := h1 (T - s) ⟨by rw [lt_tsub_comm]; exact hs.2, by
      rw [tsub_lt_iff_left hsT]; exact (tsub_lt_iff_right hlt.le).1 hs.1⟩
    rw [chordGap, tsub_tsub_cancel_of_le hsT] at h2
    exact sub_eq_zero.1 h2

end MoT.S08I
