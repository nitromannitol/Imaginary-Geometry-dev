import IGBlueprint.Lib.N80_3FinColAsm
import IGBlueprint.Lib.N80_3FinLocGen
import IGBlueprint.Lib.N80_3FinLocWin
import IGBlueprint.Lib.N24_2FinFull
import IGBlueprint.Lib.N24_2FinRestB
import IGBlueprint.Lib.N40_2RepWord
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N21_1PairCoincidence
import IGBlueprint.Lib.N24_1DiskSurvival

/-!
# Node 80.3, part `LocalStep` of `CollarStep`

The radial line up to time 1 is a measurable function of the disk field in the collar: `localStep`. The disk off the trace at a fixed time is
local (21.1 and 25.3), its wall stays in the collar (Koebe), and the field determines the line (24.2). So the windows at the dyadic times are
functions of the field in the collar, and they determine the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open InteractingSLE.Sec2.Assembly (dyad)

namespace IGBlueprint.Lib.N80_3Fin.Loc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N80_3Fin.Col
open IGBlueprint.Lib.N21_1Pair (encodeRadial decodeRadial measurable_encodeRadial measurable_decodeRadial decodeRadial_encode)

variable {q ρ w x : ℝ}

theorem disk_valid (a : CircleWord) (q C : ℝ) : (Background.proper dWin (a.harmonic q C)).valid := by
  refine .inl ⟨N40_2Rep.greenian_dWin, fun h => ?_, ?_, rfl⟩
  · have h1 : (2 : ℂ) ∈ points dWin := by
      have h2 : dWin = ⊤ := h
      rw [h2]; exact mem_univ _
    rw [N40_2Rep.points_dWin] at h1
    have := mem_ball_zero_iff.1 h1
    norm_num at this
  · show Harmonic (points dWin) _
    rw [N40_2Rep.points_dWin]
    exact N24_2Fin.harmonic_word a q C

/-- What is used of a path of the law. -/
structure Whole (q w x ρ : ℝ) (r : Radial) : Prop where
  fine : Fine r
  zero : r.W 0 = w
  sol : ∃ B, r.solves q 0 (refWord ρ w x) B

theorem freeze_eq {r r' : Radial} (h : Whole q w x ρ r) (h' : Whole q w x ρ r')
    (he : ∀ m k, dyad m k ≤ 1 → rw (dyad m k) r.W = rw (dyad m k) r'.W) : freeze r = freeze r' := by
  have hW : ∀ t ≤ (1 : ℝ≥0), r.W t = r'.W t := fun t ht => driver_of_windows h.fine h'.fine (h.zero.trans h'.zero.symm) he ht
  obtain ⟨B, hB⟩ := h.sol
  obtain ⟨B', hB'⟩ := h'.sol
  have hV := N21_1Pair.radial_force_eq_of_driver_eq hB hB' (T := 1) (by rw [h.fine.life]; exact le_top) (by rw [h'.fine.life]; exact le_top) hW
  unfold freeze
  rw [ite_eq_left (show Continuous r.W ∧ ∀ i, Continuous (r.V i) from h.fine.cset),
    ite_eq_left (show Continuous r'.W ∧ ∀ i, Continuous (r'.V i) from h'.fine.cset)]
  have e1 : (fun t => r.W (min t 1)) = fun t => r'.W (min t 1) := funext fun t => hW _ (min_le_right _ _)
  have e2 : (fun i t => r.V i (min t 1)) = fun i t => r'.V i (min t 1) := funext fun i => funext fun t => hV _ (min_le_right _ _) i
  rw [e1, e2]

/-- **`LocalStep`.** -/
theorem localStep : LocalStep := by
  intro q ρ w x hq hq4 hρ hx
  set a := refWord ρ w x with ha
  set C := refC q ρ
  set P := diskK q 0 C a with hP
  have hleg : a.legal := word_legal hx hρ
  have hk := RepDisk.diskKernels_diskK (b := 0) (C := C) hq
  have hx' : w - x + 2 * π - w ∈ Icc 0 (2 * π) := ⟨by linarith [hx.2, show fullTurn = 2 * π from rfl], by linarith [hx.1]⟩
  obtain ⟨M, hD⟩ := N21_2Fin.exists_kernelData (w := w) (v := w - x) hk hρ hx'
  have : IsProbabilityMeasure P := hD.prob
  -- the paths
  have hfst : P.map Prod.fst = radial q 0 a := by have := hD.fst; rwa [zero_div] at this
  have hw : ∀ᵐ z ∂P, Whole q w x ρ z.1 := by
    refine N24_2Fin.ae_pair hfst ?_
    filter_upwards [N21_2Fin.ae_recip (q := q) (μ := 0) hρ hx', N21_1Pair.ae_radial_valid_all (μ := 0) hq hleg.1,
      N24_2Fin.ae_solves (μ := 0) hq hleg.1 (N24_2Fin.not_killed_of_legal hleg)] with r h1 h2 h3
    exact ⟨⟨⟨h1.2.1, h1.2.2.1⟩, h1.1, h2.1⟩, h1.2.2.2.2.1, h3⟩
  -- the field determines the path
  obtain ⟨-, f, hf, hfe⟩ := (N24_2Fin.n24_2 q 0 C a hq hleg P (N24_1.diskSurvival_of_diskKernels hq hk hleg)).1
  have hsnd : HasLawOn P Prod.snd (gffLaw dWin (a.harmonic q C)) := ⟨measurable_snd.aemeasurable, hD.snd⟩
  have hmW : Measurable fun r : Radial => r.W := N20_1T.measurable_W
  have hR : Measurable (restrictField collar : DiskField → Fld collar) := N37_3.measurable_restrictField collar_le
  -- the windows are read in the collar
  have key : ∀ t : ℝ≥0, t ≤ 1 → ∀ B : Set Window, MeasurableSet B →
      ∃ S : Set (Fld collar), MeasurableSet S ∧ ∀ᵐ z ∂P, rw t z.1.W ∈ B ↔ restrictField collar z.2 ∈ S := by
    intro t ht B hB
    have hAm : Measurable fun z : DiskPair => rw t z.1.W := (measurable_rw t).comp (hmW.comp measurable_fst)
    have hAG : Measurable[readSigma P fun z : DiskPair => z.1.record a t] fun z : DiskPair => rw t z.1.W := by
      refine N42_1Fin.measurable_readSigma_of (F := fun z : DiskPair => z.1.record a t) (f := fun y => rw t y.2.1.1)
        ((measurable_rw t).comp measurable_snd.fst.fst) hAm ?_
      filter_upwards [hw] with z hz
      exact (hz.fine.rw_stop t).symm
    have hgr := hD.green (fun _ => t) (N21_2Fin.recordStop_const t)
    have hres : ∀ᵐ z ∂P, points (rw t z.1.W) = z.1.residual t := hw.mono fun z hz => hz.fine.points_rw t
    have hgr' : GreenGiven P (readSigma P fun z : DiskPair => z.1.record a t) Prod.snd (fun z => M z.1 t) (points ∘ fun z : DiskPair => rw t z.1.W) := by
      refine ⟨hgr.1, hgr.2.1, fun φ => (hgr.2.2 φ).trans ?_⟩
      filter_upwards [hres] with z hz
      show _ = charGaussian _ (greenCov (points (rw t z.1.W)) φ φ)
      rw [hz]
    have hharm : ∀ᵐ z ∂P, HarmonicDist (M z.1 t) (points (rw t z.1.W)) := by
      filter_upwards [N24_2Fin.ae_pair hD.fst hD.means, hres, hw] with z h1 h2 h3
      rw [h2]
      exact (h1 t (by rw [h3.fine.life]; exact ENNReal.coe_lt_top)).2.1
    have hloc := local_of_green (m := a.harmonic q C) (N42_1Fin.readSigma_le _) measurable_snd.aemeasurable hAG hgr' hharm
    refine known_inside (disk_valid a q C) hsnd collar_le hAm.aemeasurable (ae_of_all _ fun z => rw_le t _)
      (f := fun h => rw t (f h).W) ((measurable_rw t).comp (hmW.comp hf)) ?_ hloc ?_ hB
    · filter_upwards [hfe] with z hz
      rw [hz]
    · filter_upwards [hw] with z hz
      exact hz.fine.wall ht
  -- countably many events
  have : Countable (TopologicalSpace.countableBasis ℂ) := (TopologicalSpace.countable_countableBasis ℂ).to_subtype
  let ev (O : Set ℂ) : Set Window := {V | (O \ points V).Nonempty}
  have hev : ∀ O ∈ TopologicalSpace.countableBasis ℂ, MeasurableSet (ev O) := fun O hO =>
    MeasurableSpace.measurableSet_generateFrom ⟨O, TopologicalSpace.isOpen_of_mem_countableBasis hO, rfl⟩
  choose S hS hSe using fun i : {p : ℕ × ℕ // dyad p.1 p.2 ≤ 1} × TopologicalSpace.countableBasis ℂ =>
    key (dyad i.1.1.1 i.1.1.2) i.1.2 (ev i.2.1) (hev _ i.2.2)
  let E : Set DiskPair := {z | Whole q w x ρ z.1 ∧ ∀ i, rw (dyad i.1.1.1 i.1.1.2) z.1.W ∈ ev i.2.1 ↔ restrictField collar z.2 ∈ S i}
  have hE : ∀ᵐ z ∂P, z ∈ E := by
    filter_upwards [hw, ae_all_iff.2 hSe] with z h1 h2
    exact ⟨h1, h2⟩
  have : StandardBorelSpace (Fld collar) := LQGMetric.standardBorelSpace_distOn collar
  obtain ⟨g, hg, hge⟩ := N26_1Fin.inj_factor (P := P) (N24_2Fin.stdAe_pair (hw.mono fun z hz => hz.fine.cset))
    (F := fun z : DiskPair => restrictField collar z.2) (hR.comp measurable_snd).aemeasurable
    (G := fun z : DiskPair => freeze z.1) (measurable_freeze.comp measurable_fst).aemeasurable
    measurable_encodeRadial measurable_decodeRadial (ae_of_all _ fun z => decodeRadial_encode (freeze_cont z.1)) hE
    (fun z hz z' hz' h => by
      refine freeze_eq hz.1 hz'.1 fun m k hmk => win_ext fun O hO => ?_
      have h1 := hz.2 ⟨⟨(m, k), hmk⟩, ⟨O, hO⟩⟩
      have h2 := hz'.2 ⟨⟨(m, k), hmk⟩, ⟨O, hO⟩⟩
      rw [show restrictField collar z.2 = restrictField collar z'.2 from h] at h1
      exact h1.trans h2.symm)
  exact ⟨g, hg, hge.mono fun z hz => hz.symm⟩

end IGBlueprint.Lib.N80_3Fin.Loc
