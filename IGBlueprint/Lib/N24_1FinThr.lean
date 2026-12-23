import IGBlueprint.Lib.N24_1FinPath
import IGBlueprint.Lib.N24_1FinRec
import IGBlueprint.Lib.N21_1PairCodeKilling

/-!
# Node 24.1: no threshold before the exit, and the generating trace

A radial path of infinite lifetime never reaches the threshold of its word, so the chart driver has
not reached the threshold of the chordal word before the exit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW
open QuantumZipper (H fwdHull)
open InteractingSLE.Sec7.PocketTraversal

theorem cot_inj {x y : ℝ} (hx : x ∈ Ioo 0 Real.pi) (hy : y ∈ Ioo 0 Real.pi)
    (h : Real.cot x = Real.cot y) : x = y := by
  rcases lt_trichotomy x y with hl | he | hl
  · exact absurd h (cot_lt hx.1 hl hy.2).ne'
  · exact he
  · exact absurd h (cot_lt hy.1 hl hx.2).ne

/-- A legal word does not start at its threshold. -/
theorem not_killed_of_legal {a : CircleWord} (h : a.legal) : ¬ a.killed := by
  have hpi := Real.pi_pos
  rintro (h1 | h1)
  · have h2 := (h.2 0 ⟨le_rfl, by unfold fullTurn; positivity⟩).1
    have e : a.atGap 0 = ∑ i : a.Idx, if a.gap i ≤ 0 then a.ρ i else 0 := by
      unfold CircleWord.atGap
      refine Finset.sum_congr rfl fun i _ => ?_
      have : a.gap i = 0 ↔ a.gap i ≤ 0 := ⟨le_of_eq, fun h' => le_antisymm h' (h.1.2 i).1⟩
      simp only [this]
    rw [e] at h1
    exact absurd h1 (not_le.2 h2)
  · have h2 := (h.2 (2 * Real.pi) ⟨by positivity, le_rfl⟩).2
    have e : a.atGap (2 * Real.pi) = ∑ i : a.Idx, if 2 * Real.pi ≤ a.gap i then a.ρ i else 0 := by
      unfold CircleWord.atGap
      refine Finset.sum_congr rfl fun i _ => ?_
      have : a.gap i = 2 * Real.pi ↔ 2 * Real.pi ≤ a.gap i :=
        ⟨fun h' => h'.ge, fun h' => le_antisymm (h.1.2 i).2 h'⟩
      simp only [this]
    rw [e] at h1
    exact absurd h1 (not_le.2 h2)

namespace Reg

variable {o : Opening} {r : Radial} (h : Reg o r) (g : Geo o)
include h g

theorem relMark_right {q μ : ℝ} {B : Angle} (hs : r.solves q μ o.a B) {t : ℝ≥0} (ht : t ≤ o.time r)
    {i : o.a.Idx} (hi : Rt o i) :
    relMark r o.a (Θo o r.W) (Ao o r.W) t i = 0 ↔ r.gap o.a i t = 0 := by
  have hts : (t : ℝ) ∈ Icc 0 (o.time r : ℝ) := ⟨t.coe_nonneg, ht⟩
  have hP := polePos h g.z_big g.R_pos g.ordered g.marks hs
  have hA : 0 < Ao o r.W t := by
    have := (h.clear g.z_big g.R_pos ht).2.2.1; linarith [g.R_pos]
  have h1 := hP.drive t hts
  have h2 := hP.right t hts i hi
  rw [Real.toNNReal_coe] at h1 h2
  unfold relMark Radial.gap
  rw [Real.toNNReal_coe]
  constructor
  · intro h0
    have h3 := mul_left_cancel₀ hA.ne' (sub_eq_zero.1 h0)
    have := cot_inj ⟨by linarith [h2.1], by linarith [h2.2]⟩ ⟨by linarith [h1.1], by linarith [h1.2]⟩ h3
    linarith
  · intro h0
    rw [show r.V i.val t + o.a.offset i = r.W t by linarith, sub_self]

theorem relMark_left {q μ : ℝ} {B : Angle} (hs : r.solves q μ o.a B) {t : ℝ≥0} (ht : t ≤ o.time r)
    {i : o.a.Idx} (hi : ¬ Rt o i) :
    relMark r o.a (Θo o r.W) (Ao o r.W) t i = 0 ↔ r.gap o.a i t = 2 * Real.pi := by
  have hts : (t : ℝ) ∈ Icc 0 (o.time r : ℝ) := ⟨t.coe_nonneg, ht⟩
  have hP := polePos h g.z_big g.R_pos g.ordered g.marks hs
  have hA : 0 < Ao o r.W t := by
    have := (h.clear g.z_big g.R_pos ht).2.2.1; linarith [g.R_pos]
  have h1 := hP.drive t hts
  have h2 := hP.left t hts i hi
  rw [Real.toNNReal_coe] at h1 h2
  unfold relMark Radial.gap
  rw [Real.toNNReal_coe]
  have e : ∀ x : ℝ, Real.cot x = Real.cot (x + (1 : ℤ) * Real.pi) := fun x =>
    (WinDet.cot_add_int_mul_pi _ _).symm
  constructor
  · intro h0
    have h3 := mul_left_cancel₀ hA.ne' (sub_eq_zero.1 h0)
    rw [e] at h3
    have := cot_inj ⟨by push_cast; linarith [h2.1], by push_cast; linarith [h2.2]⟩
      ⟨by linarith [h1.1], by linarith [h1.2]⟩ h3
    push_cast at this
    linarith
  · intro h0
    rw [e ((Θo o r.W t - (r.V i.val t + o.a.offset i)) / 2),
      show (Θo o r.W t - (r.V i.val t + o.a.offset i)) / 2 + (1 : ℤ) * Real.pi =
        (Θo o r.W t - r.W t) / 2 by push_cast; linarith, sub_self]

variable {S : Type*} {W : ℝ≥0 → S → ℝ} {x : S} (hW : ∀ v : ℝ≥0, W v x = Do o r v)
include hW

theorem geomR (j : Fin o.word.right.length) {t : ℝ≥0} (ht : t ≤ o.time r) :
    geomRW W (fun _ => o.word.xR) j (Uo o r.W t).toNNReal x =
      InteractingSLE.MartChar.RealFlow.rightImg (Do o r) (o.word.xR j) (Uo o r.W t) := by
  have hreal : Bessel.realPath W x = Do o r := by
    funext v
    rw [Bessel.realPath, hW, h.Do_toNNReal g]
  show InteractingSLE.MartChar.RealFlow.rightImg (Bessel.realPath W x) (o.word.xR j) (_ : ℝ) = _
  rw [hreal, h.coe_u g ht]

theorem geomL (j : Fin o.word.left.length) {t : ℝ≥0} (ht : t ≤ o.time r) :
    geomLW W (fun _ => o.word.xL) j (Uo o r.W t).toNNReal x =
      -InteractingSLE.MartChar.RealFlow.rightImg (fun v => -Do o r v) (-o.word.xL j) (Uo o r.W t) := by
  have hrealN : Bessel.realPath (fun t ω => -W t ω) x = fun v => -Do o r v := by
    funext v
    rw [Bessel.realPath, hW, h.Do_toNNReal g]
  show -InteractingSLE.MartChar.RealFlow.rightImg (Bessel.realPath (fun t ω => -W t ω) x) (-o.word.xL j)
      (_ : ℝ) = _
  rw [hrealN, h.coe_u g ht]

open Classical in
theorem not_threshold {q μ : ℝ} {B : Angle} (hs : r.solves q μ o.a B) {t : ℝ≥0} (ht : t ≤ o.time r) :
    ¬ ForceWord.ThresholdCondition o.word.ρL o.word.ρR (W (Uo o r.W t).toNNReal x)
      (fun i => geomLW W (fun _ => o.word.xL) i (Uo o r.W t).toNNReal x)
      (fun j => geomRW W (fun _ => o.word.xR) j (Uo o r.W t).toNNReal x) := by
  have hts : (t : ℝ) ∈ Icc 0 (o.time r : ℝ) := ⟨t.coe_nonneg, ht⟩
  have hz := g.z_big
  have hR := g.R_pos
  have hP := polePos h hz hR g.ordered g.marks hs
  have hk : ¬ (r.atCut o.a t).killed := fun hc => by
    have := (hs.2 t (by rw [h.life]; exact le_top)).2.1.1 hc
    rw [h.life] at this; exact ENNReal.coe_ne_top this
  have hWv : W (Uo o r.W t).toNNReal x = Do o r (Uo o r.W t) := by rw [hW, h.coe_u g ht]
  have h1 := hP.drive t hts
  rw [Real.toNNReal_coe] at h1
  rw [hWv]
  rintro (hL | hR')
  · refine hk (Or.inr ?_)
    rw [IGBlueprint.Lib.N21_1Pair.cut_atGap_sum]
    refine le_of_eq_of_le ?_ hL
    rw [Finset.sum_filter]
    simp only [h.geomL g hW _ ht]
    have := sum_left o g.gap_ne (fun p => if -InteractingSLE.MartChar.RealFlow.rightImg
      (fun v => -Do o r v) (-p.1) (Uo o r.W t) = Do o r (Uo o r.W t) then p.2 else 0)
    refine Eq.trans ?_ this.symm
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : Rt o i
    · have h2 := hP.right t hts i hi
      rw [Real.toNNReal_coe] at h2
      rw [if_pos hi, if_neg]
      unfold Radial.gap
      intro hc
      linarith [h1.2, h2.1]
    · rw [if_neg hi]
      have h3 := h.relMark_left g hs ht hi
      rw [relMark_eq h hz hR g.ordered hs i hts, (mark_left h hz hR g.ordered g.marks hs hi hts).2,
        Vh_zero_eq o h hz hR g.marks hs, sub_eq_zero] at h3
      simp only [← h3]
  · refine hk (Or.inl ?_)
    rw [IGBlueprint.Lib.N21_1Pair.cut_atGap_sum]
    refine le_of_eq_of_le ?_ hR'
    rw [Finset.sum_filter]
    simp only [h.geomR g hW _ ht]
    have := sum_right o (fun p => if InteractingSLE.MartChar.RealFlow.rightImg
      (Do o r) p.1 (Uo o r.W t) = Do o r (Uo o r.W t) then p.2 else 0)
    refine Eq.trans ?_ this.symm
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : Rt o i
    · rw [if_pos hi]
      have h3 := h.relMark_right g hs ht hi
      rw [relMark_eq h hz hR g.ordered hs i hts, (mark_right h hz hR g.ordered hs hi hts).2,
        Vh_zero_eq o h hz hR g.marks hs, sub_eq_zero] at h3
      simp only [← h3]
    · have h2 := hP.left t hts i hi
      rw [Real.toNNReal_coe] at h2
      rw [if_neg hi, if_neg]
      unfold Radial.gap
      intro hc
      linarith [h1.1, h2.2]

theorem le_thresholdTime {q μ : ℝ} {B : Angle} (hs : r.solves q μ o.a B) :
    ENNReal.ofReal (eo o r) ≤ MartChar.thresholdTime o.word.ρL o.word.ρR (W · x)
      (fun i t => geomLW W (fun _ => o.word.xL) i t x) (fun j t => geomRW W (fun _ => o.word.xR) j t x) := by
  unfold MartChar.thresholdTime
  split_ifs with hne
  · by_contra hc
    rw [not_le, ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal] at hc
    obtain ⟨v, hv, hlt⟩ := (csInf_lt_iff (OrderBot.bddBelow _) hne).1
      (show sInf _ < (eo o r).toNNReal from (Real.lt_toNNReal_iff_coe_lt).2 hc)
    have hv1 : (v : ℝ) ∈ Icc 0 (eo o r) := ⟨v.coe_nonneg, (Real.lt_toNNReal_iff_coe_lt.1 hlt).le⟩
    have hS := h.So_mem g hv1
    have ht : (So o r v).toNNReal ≤ o.time r := Real.toNNReal_le_iff_le_coe.2 hS.2
    have := h.not_threshold g hW hs ht
    rw [Real.coe_toNNReal _ hS.1, h.u_So g hv1, Real.toNNReal_coe] at this
    exact this hv
  · exact le_top

/-- **The trace of the chart generates the chart driver up to the exit.** -/
theorem trace : IsGeneratingTrace (W · x) (ENNReal.ofReal (eo o r)) (fun v => ηo o r v) := by
  refine ⟨h.ηo_zero g, ?_, fun t ht => ?_⟩
  · refine (h.ηo_cont g).comp NNReal.continuous_coe.continuousOn fun v hv => ?_
    refine ⟨v.coe_nonneg, ?_⟩
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
    rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal (h.eo_pos g).le] at this
  · rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal] at ht
    have hv1 : (t : ℝ) ∈ Icc 0 (eo o r) := ⟨t.coe_nonneg, ht.le⟩
    have hS := h.So_mem g hv1
    have ht' : (So o r t).toNNReal ≤ o.time r := Real.toNNReal_le_iff_le_coe.2 hS.2
    have hf := h.fill_eq g ht'
    rw [Real.coe_toNNReal _ hS.1, h.u_So g hv1] at hf
    have hd : (fun s : ℝ => W s.toNNReal x) = Do o r := by
      funext s; rw [hW, h.Do_toNNReal g]
    have hi : (fun v : ℝ≥0 => ηo o r v) '' Icc 0 t = ηo o r '' Icc 0 (t : ℝ) := by
      ext y
      constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨s, ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs.2⟩, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hs.2⟩, by
          show ηo o r (s.toNNReal : ℝ) = _
          rw [Real.coe_toNNReal _ hs.1]⟩
    show IsFilling (fwdHull (fun s : ℝ => W s.toNNReal x) t) _
    rw [hd, hi, hf]
    exact isFilling_fillH (isCompact_Icc.image_of_continuousOn
      ((h.ηo_cont g).mono (Icc_subset_Icc_right hv1.2)))

end Reg

end IGBlueprint.Lib.N24_1Fin
