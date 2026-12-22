import IGBlueprint.Lib.N27_4_SlitDefs
import IGBlueprint.Lib.N27_4SingleTipLimit
import IGBlueprint.Lib.N4_1ProtectedRestartMean
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_5W
import IGBlueprint.Lib.N21_3Fixed
import IGBlueprint.Lib.N27_4Hull
import IGBlueprint.Lib.N29_3
import IGBlueprint.Lib.N2_5Stage
import InteractingSLE.Spec.Sec7.Lemma71OMeas

/-! The mean of one slit in its exterior (Node 27.4, card 112). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem slit_formula {k : ℝ} {w : Word} {a : Stage} (t : ℝ≥0)
    (hg : a.generated) (hc : Continuous a.W) (h0 : a.W 0 = 0) (hl : a.life = ⊤)
    (ho : (a.reword w t).ordered) :
    let D := QuantumZipper.H \ InteractingSLE.fillH (a.track t)
    EqOn (N4_5W.stageMean k w a t) (slitValue k w a t) D ∧
      Harmonic D (slitValue k w a t) := by
  intro D
  have hf : QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (t : ℝ) = fillH (a.track t) :=
    InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 (by simp [hl])
  have hW : Continuous fun r : ℝ => a.W r.toNNReal := hc.comp continuous_real_toNNReal
  have hW0 : (fun r : ℝ => a.W r.toNNReal) 0 = 0 := by simp [h0]
  have hh : InteractingSLE.IsHPHull (fillH (a.track t)) :=
    N29_3.isHPHull (N2_5.continuous_eta_of_generated hg) hg.1.1 t
  have hm1 := ConformalImage.isMapOut_mapOut hh
  have hm2 := InteractingSLE.isMapOut_fwdMap hW hW0 t.coe_nonneg
  rw [hf] at hm2
  have e1 : ∀ z ∈ D, QuantumZipper.fwdMap (fun r : ℝ => a.W r.toNNReal) (t : ℝ) z =
      ConformalImage.mapOut (fillH (a.track t)) z - (a.W t : ℂ) := fun z hz => by
    have h1 := InteractingSLE.IsMapOut.eqOn hh hm1 hm2 hz
    rw [h1, Real.toNNReal_coe, add_sub_cancel_right]
  have hgen : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := hl ▸ hg.1
  have e2 : ∀ z ∈ D, (QuantumZipper.logDerivFwd (fun r : ℝ => a.W r.toNNReal) (t : ℝ) z).im =
      (Restart.canonDerivLog (fillH (a.track t)) z).im := fun z hz =>
    (congrArg Complex.im
      (InteractingSLE.Sec7.Lemma71O.canonDerivLog_eqOn_logDerivFwd hgen hc h0 t hz)).symm
  have hcen : ∀ z ∈ D, ConformalImage.mapOut (fillH (a.track t)) z - (a.W t : ℂ) ∈ H :=
    fun z hz => Restart.sub_ofReal_mem_H (hm1.1.2.mapsTo hz) _
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hLe : ∀ i, a.toDrive.left w i t ≤ a.W t := fun i => by
      have hi := ho.2.1 (Fin.cast (by simp [Stage.reword]) i)
      simp [Stage.reword, Word.xL, Drive.left, sub_nonpos] at hi ⊢
      exact hi
    have hRe : ∀ j, a.W t ≤ a.toDrive.right w j t := fun j => by
      have hj := ho.2.2.2 (Fin.cast (by simp [Stage.reword]) j)
      simp [Stage.reword, Word.xR, Drive.right, sub_nonneg] at hj ⊢
      exact hj
    have h1 := N4_1.protected_restart_mean (X := fun _ : Unit => a) (w := w) (q := k) () t
      ho hLe hRe (z := z) (by
        change QuantumZipper.fwdMap (fun r : ℝ => a.W r.toNNReal) (t : ℝ) z ∈ H
        rw [e1 z hz]
        exact hcen z hz)
    refine Eq.trans h1 ?_
    change (a.reword w t).mean k (QuantumZipper.fwdMap (fun s : ℝ => a.W s.toNNReal) (t : ℝ) z) -
      chi k * (QuantumZipper.logDerivFwd (fun s : ℝ => a.W s.toNNReal) (t : ℝ) z).im = _
    rw [e1 z hz, e2 z hz]
    rfl
  · have hdiff : AnalyticAt ℂ
        (fun u => ConformalImage.mapOut (fillH (a.track t)) u - (a.W t : ℂ)) z :=
      (hm1.1.1.analyticAt (hh.isOpen.mem_nhds hz)).sub analyticAt_const
    have hh1 : InnerProductSpace.HarmonicAt (fun u => (a.reword w t).mean k
        (ConformalImage.mapOut (fillH (a.track t)) u - (a.W t : ℂ))) z :=
      N21_3.harmonicAt_comp QuantumZipper.isOpen_H (N4_1.mean_spec' k (a.reword w t)).1 hdiff
        (hcen z hz)
    have hh2 : InnerProductSpace.HarmonicAt
        (fun u => chi k * (Restart.canonDerivLog (fillH (a.track t)) u).im) z :=
      ((Restart.isCanonicalDerivLog_canonDerivLog hh).1.1.analyticAt
        (hh.isOpen.mem_nhds hz)).harmonicAt_im.const_smul (c := chi k)
    exact hh1.sub hh2

end IGBlueprint.Lib.N27_4
