import IGBlueprint.Lib.N27_4_ReceiverExit
import IGBlueprint.Lib.N27_4_IncomingExit
import IGBlueprint.Lib.N27_4_ReceiverTail
import IGBlueprint.Lib.N27_4_CoverSide
import IGBlueprint.Lib.N27_4_CoverCalibration
import IGBlueprint.Lib.N27_4ClearEvent

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem cal_sRec {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (w : Fld p.obsWin) (n : ℤ) :
    localRec_sRec Ψ (addCalibration j n) w = localRec_sRec Ψ j w := rfl

theorem cal_tRec {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (w : Fld p.obsWin) (n : ℤ) :
    localRec_tRec Ψ (addCalibration j n) w = localRec_tRec Ψ j w := rfl

theorem cal_uEx {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (w : Fld p.obsWin) (n : ℤ) :
    localRec_uEx Ψ (addCalibration j n) w = localRec_uEx Ψ j w := rfl

theorem cal_tFin {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (w : Fld p.obsWin) (n : ℤ) :
    localRec_tFin Ψ (addCalibration j n) w = localRec_tFin Ψ j w := rfl

theorem cal_Kpre {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (w : Fld p.obsWin) (n : ℤ) :
    localRec_Kpre Ψ (addCalibration j n) w = localRec_Kpre Ψ j w := rfl

theorem cal_F {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (w : Fld p.obsWin) (n : ℤ) :
    localRec_F Ψ (addCalibration j n) w = localRec_F Ψ j w := rfl

theorem cal_Fext {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (w : Fld p.obsWin) (n : ℤ) :
    localRec_Fext Ψ (addCalibration j n) w = localRec_Fext Ψ j w := rfl

theorem cal_invExt {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (w : Fld p.obsWin) (n : ℤ) :
    localRec_invExt Ψ (addCalibration j n) w = localRec_invExt Ψ j w := rfl


theorem cover_packet {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {j : LocalRecSpec p} {e : Side} {s t : ℝ} (k : ℝ)
    (h : CoverPacket e Ψ j w s t)
    (ha : ContinuousOn (fun v => value ((Ψ w).1.run v)) (Icc 0 1))
    (hb : ContinuousOn (fun v => value ((Ψ w).2.run v)) (Icc 0 1))
    (hf : ∀ v ∈ Icc (0 : ℝ) 1, (Ψ w).1.run v ≠ pole ∧ (Ψ w).2.run v ≠ pole)
    (h0 : (value ((Ψ w).2.run 0)).im = 0)
    (hs : (Ψ w).2.Simple) (hh : MapsTo (fun v => value ((Ψ w).2.run v)) (Ioo 0 1) H)
    (he : value ((Ψ w).1.run s) = value ((Ψ w).2.run t)) :
    ∃ n : ℤ, let i := addCalibration j n
             w ∈ localRec_Bobs Ψ e i ∧ CapSide Ψ i w ∧
             (localRec_Robs Ψ i w).covers (boundaryPassage k g.α (Ψ w).1)
               (boundaryPassage k g.β (Ψ w).2) s t := by
  obtain ⟨d, hd, hdi⟩ := h.first
  obtain ⟨d', hd', hd'i⟩ := h.second
  have hre := receiver_exit (j := j) (s := localRec_sRec Ψ j w) (d := d) rfl
    (h.sr.2.trans_lt hd.1) hd.2 ha hdi h.outside.1
  have hie := incoming_exit (j := j) (u := localRec_tRec Ψ j w) (t := t) (d := d') rfl h.tr.2
    hd'.1 hd'.2 hb (fun v hv => (hd'i v hv).1) (fun v hv => (hd'i v hv).2) h.outside.2.1
  have ht1 : t < 1 := hd'.1.trans hd'.2
  have htpos : 0 < localRec_tRec Ψ j w := j.hq_inc.1.trans h.tr.1
  have hside := cover_side h.param htpos h.outside.2.2
  obtain ⟨n, hn⟩ := cover_calibration h.param k ⟨h.tr.1, h.tr.2.trans_lt ht1⟩ hs
    (fun v hv => (hf v (Ico_subset_Icc_self hv)).2) h0 hh
  refine ⟨n, ?_⟩
  intro i
  have esR : localRec_sRec Ψ i w = localRec_sRec Ψ j w := cal_sRec Ψ j w n
  have etR : localRec_tRec Ψ i w = localRec_tRec Ψ j w := cal_tRec Ψ j w n
  have euE : localRec_uEx Ψ i w = localRec_uEx Ψ j w := cal_uEx Ψ j w n
  have etF : localRec_tFin Ψ i w = localRec_tFin Ψ j w := cal_tFin Ψ j w n
  have eK : localRec_Kpre Ψ i w = localRec_Kpre Ψ j w := cal_Kpre Ψ j w n
  have eF : localRec_F Ψ i w = localRec_F Ψ j w := cal_F Ψ j w n
  have eFx : localRec_Fext Ψ i w = localRec_Fext Ψ j w := cal_Fext Ψ j w n
  have eInv : localRec_invExt Ψ i w = localRec_invExt Ψ j w := cal_invExt Ψ j w n
  refine ⟨?_, ?_, ?_⟩
  · unfold localRec_Bobs
    simp only [mem_setOf_eq, esR, etR, euE, etF, eK, eF]
    refine ⟨h.tr.1, h.tr.2.trans_lt ht1, h.sr.1, h.sr.2.trans_lt (hd.1.trans hd.2),
      h.sr.2.trans_lt (hd.1.trans_le hre.1), hre.2, h.tr.2.trans_lt hie.1, hie.2, h.near,
      fun q h0q hq => (h.poleGap q ⟨h0q, le_trans hq hre.2.le⟩).1,
      fun q h0q hq => (h.poleGap q ⟨h0q, le_trans hq (h.tr.2.trans ht1.le)⟩).2 (le_trans hq h.tr.2),
      h.param.pre, fun idx hidx => Metric.mem_ball.1 (h.small hidx), fun q h0q h1q => hf q ⟨h0q, h1q⟩,
      fun M => ?_, h.tail⟩
    obtain ⟨q, h1, h2, h3, h4⟩ := hn M
    refine ⟨q, h1, h2, h3, ?_⟩
    change |secArgLift (Ψ w).2 q (localRec_tRec Ψ j w) -
      localRec_turnLift Ψ (addCalibration j n) w q - e.select 0 Real.pi| < 1 / 2
    rw [h4, sub_self, abs_zero]
    norm_num
  · unfold CapSide at hside ⊢
    simp only [esR, etR, eInv]
    exact hside
  · change localRec_sRec Ψ i w ≤ s ∧ t ∈ Ico (localRec_tRec Ψ i w) (localRec_tFin Ψ i w) ∧
      (boundaryPassage k g.α (Ψ w).1).pos s = (boundaryPassage k g.β (Ψ w).2).pos t ∧
      (boundaryPassage k g.α (Ψ w).1).pos s ∈ localRec_Fext Ψ i w '' (Complex.ofReal '' Ioo (-1) 1)
    rw [esR, etR, etF, eFx]
    exact ⟨h.sr.2, ⟨h.tr.2, hie.1⟩, he, h.target⟩

end IGBlueprint.Lib.N27_4
