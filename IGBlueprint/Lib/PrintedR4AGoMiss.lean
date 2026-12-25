import IGBlueprint.Lib.PrintedR4ATrace
import InteractingSLE.Spec.Supplement.GB7aCmpPath
import InteractingSLE.Spec.Supplement.SB2WeCol
import InteractingSLE.Spec.Supplement.SB2CfHull
import QuantumZipper.Proofs.RS.GenerationBasic

/-!
# A time off the real line and off the earlier line is off the earlier hull
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open QuantumZipper (H fwdHull fwdMapInv)
open InteractingSLE InteractingSLE.GB7a

namespace IGBlueprint.PrintedIV.R4A

/-- The line at time `r` is off the hull at an earlier time `q` if it is in the open half plane and
the line has not been there up to time `q`. -/
theorem notMem_fwdHull_of_off {w : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (hwc : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) (hw0 : w 0 = 0)
    (h0 : traceFn w 0 = 0) (hc : ContinuousOn (traceFn w) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ})
    (hfill : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
      IsFilling (fwdHull (fun s : ℝ => w s.toNNReal) t) (traceFn w '' Icc 0 t))
    {q r : ℝ≥0} (hqr : q < r) (hr : (r : ℝ≥0∞) < ζ) (hoff : traceFn w r ∉ traceFn w '' Icc 0 q)
    (him : 0 < (traceFn w r).im) : traceFn w r ∉ fwdHull (fun s : ℝ => w s.toNNReal) q := by
  obtain ⟨T, hrT, hTζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  have hrT' : r < T := ENNReal.coe_lt_coe.1 hrT
  have hlt : ∀ s : ℝ≥0, s ≤ T → (s : ℝ≥0∞) < ζ := fun s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) hTζ
  have hη : IsGeneratingTrace w T (traceFn w) :=
    ⟨h0, hc.mono fun s hs => hlt s (ENNReal.coe_le_coe.1 hs),
      fun s hs => hfill s (lt_trans hs hTζ)⟩
  set U : ℝ → ℝ := fun s => w (min s.toNNReal T) with hUdef
  have hU : Continuous U :=
    hwc.comp_continuous (continuous_real_toNNReal.min continuous_const)
      fun s => hlt _ (min_le_right _ _)
  have hU0 : U 0 = 0 := by simp [hUdef, hw0]
  have hUw : ∀ s : ℝ, 0 ≤ s → s < T → U s = w s.toNNReal := fun s hs hsT => by
    simp only [hUdef]
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hsT.le)]
  have hηR := isLoewnerTraceLT_of_agree hη le_rfl hUw
  have hηc : ContinuousOn (fun s : ℝ => traceFn w s.toNNReal) (Icc 0 (T : ℝ)) :=
    hη.2.1.comp continuous_real_toNNReal.continuousOn fun s hs =>
      ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)
  have hr0 : (0 : ℝ) < r := NNReal.coe_pos.2 (lt_of_le_of_lt zero_le hqr)
  have htip := InteractingSLE.Theorem14.SB.Vo.tendsto_tip hU hU0 hηR hηc hr0 (NNReal.coe_le_coe.2 hrT'.le)
  rw [Real.toNNReal_coe] at htip
  set x := traceFn w r with hx
  set A := traceFn w '' Icc 0 q with hA
  have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn
    (hc.mono fun s hs => hlt s (hs.2.trans (hqr.trans hrT').le))
  have hopen : IsOpen (QuantumZipper.H \ A) :=
    (isOpen_lt continuous_const Complex.continuous_im : IsOpen QuantumZipper.H).sdiff hAc.isClosed
  obtain ⟨ε, hε, hD⟩ := Metric.isOpen_iff.1 hopen x ⟨him, hoff⟩
  haveI hne : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [show QuantumZipper.H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
    simp
  obtain ⟨y, hyD, hyH⟩ := ((htip.eventually (Metric.ball_mem_nhds x hε)).and
    self_mem_nhdsWithin).exists
  have hmem := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hU hU0 r.coe_nonneg hyH
  have hhull : fwdHull U r = fwdHull (fun s : ℝ => w s.toNNReal) r := by
    refine InteractingSLE.Theorem14.SB.Cf.fwdHull_congr r.coe_nonneg (NNReal.coe_lt_coe.2 hrT')
      fun s hs => ?_
    simp only [hUdef]
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
  have hy' : fwdMapInv U r y ∈ QuantumZipper.H \ fwdHull (fun s : ℝ => w s.toNNReal) q :=
    ⟨hmem.1, fun h => hmem.2 (hhull ▸ (QuantumZipper.fwdHull_mono (W := fun s : ℝ => w s.toNNReal)).1
      (NNReal.coe_le_coe.2 hqr.le) h)⟩
  obtain ⟨⟨z₀, -, e⟩, -⟩ := hfill q (hlt q (hqr.trans hrT').le)
  have hyC : fwdMapInv U r y ∈ connectedComponentIn (QuantumZipper.H \ A) z₀ := e.symm ▸ hy'
  have hball : Metric.ball x ε ⊆ connectedComponentIn (QuantumZipper.H \ A) z₀ := by
    rw [connectedComponentIn_eq hyC]
    exact (convex_ball x ε).isPreconnected.subset_connectedComponentIn hyD hD
  have := e ▸ hball (Metric.mem_ball_self hε)
  exact this.2

end IGBlueprint.PrintedIV.R4A
