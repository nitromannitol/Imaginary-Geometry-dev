import IGBlueprint.Lib.N4_1AmbientFlowMeasurable
import IGBlueprint.Lib.N4_1AmbientEvolutionMeanRead

/-! A jointly Borel active point mean at a random closed capacity is
given by the explicit force boundary extension and the integrated
Loewner winding. It is zero on the complementary hull. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex QuantumZipper InteractingSLE
open scoped NNReal Real
namespace IGBlueprint.Lib.N4_1
open N2_2Green Classical
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

def ambientLiveLog (W : ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0) (ω : Ω) (z : ℂ) : ℂ :=
  -(∫ u in Ioc (0:ℝ) (σ ω:ℝ), 2/(ambientLiveForward W ω z u)^2)

theorem ambient_live_log_measurable {W : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous (W · ω)) (hσ : Measurable σ) :
    Measurable (fun p : Ω × ℂ => ambientLiveLog W σ p.1 p.2) := by
  have hf := ambient_live_forward_joint hWm hWc
  let S : Set ((Ω × ℂ) × ℝ) := {p | p.2∈Ioc (0:ℝ) (σ p.1.1:ℝ)}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (NNReal.continuous_coe.measurable.comp (hσ.comp measurable_fst.fst)))
  have hm : Measurable (fun p : (Ω × ℂ) × ℝ => 2/(ambientLiveForward W p.1.1 p.1.2 p.2)^2) :=
    measurable_const.div ((hf.comp (measurable_snd.prodMk (measurable_fst.snd.prodMk measurable_fst.fst))).pow_const 2)
  have hi := ((hm.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg
  have he : (fun p : Ω × ℂ => ambientLiveLog W σ p.1 p.2) =
      fun p => -(∫ u, S.indicator (fun p => 2/(ambientLiveForward W p.1.1 p.1.2 p.2)^2) (p,u)) := by
    funext p
    unfold ambientLiveLog
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  rw [he]
  exact hi

theorem ambient_live_log_eq {W : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} (ω : Ω) {z : ℂ}
    (hz : z∈H\fwdHull (Ito.rpath (W · ω)) (σ ω)) :
    ambientLiveLog W σ ω z=logDerivFwd (Ito.rpath (W · ω)) (σ ω) z := by
  unfold ambientLiveLog logDerivFwd
  rw [intervalIntegral.integral_of_le (σ ω).coe_nonneg]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  have hz' : z∈H\fwdHull (Ito.rpath (W · ω)) u :=
    ⟨hz.1,fun hn => hz.2 (fwdHull_mono.1 hu.2 hn)⟩
  change 2/(ambientLiveForward W ω z u)^2=2/(fwdMap (Ito.rpath (W · ω)) u z)^2
  rw [ambientLiveForward,max_eq_left hu.1.le,if_pos hz']

def ambientActiveMean (q : ℝ) (w : Word) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin w.left.length → ℝ≥0 → Ω → ℝ) (VR : Fin w.right.length → ℝ≥0 → Ω → ℝ)
    (σ : Ω → ℝ≥0) (ω : Ω) (z : ℂ) : ℝ :=
  let f := ambientLiveForward W ω z (σ ω)
  if 0<f.im then
    lam q*(1-2*(arg f/π)-
      (∑ i,w.ρL i*(arg (f-(min 0 (VL i (σ ω) ω-W (σ ω) ω):ℝ))/π))+
      (∑ i,w.ρR i*(1-arg (f-(max 0 (VR i (σ ω) ω-W (σ ω) ω):ℝ))/π)))-
      chi q*(ambientLiveLog W σ ω z).im
  else 0

variable {q : ℝ} {w : Word} {W : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}
    {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 300000 in
theorem ambient_active_mean_measurable (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous (W · ω))
    (hLm : ∀ i t, Measurable (VL i t)) (hLc : ∀ i ω, Continuous (VL i · ω))
    (hRm : ∀ i t, Measurable (VR i t)) (hRc : ∀ i ω, Continuous (VR i · ω))
    (hσ : Measurable σ) :
    Measurable (fun p : Ω × ℂ => ambientActiveMean q w W VL VR σ p.1 p.2) := by
  let f (p : Ω × ℂ) := ambientLiveForward W p.1 p.2 (σ p.1)
  have hread : Measurable (fun p : Ω × ℂ => ((σ p.1:ℝ),(p.2,p.1))) :=
    (NNReal.continuous_coe.measurable.comp (hσ.comp measurable_fst)).prodMk measurable_swap
  dbg_trace "read passed"
  have hf : Measurable f := (ambient_live_forward_joint hWm hWc).comp hread
  dbg_trace "flow passed"
  have hm (g : ℝ≥0 → Ω → ℝ) (hgm : ∀ t, Measurable (g t)) (hgc : ∀ ω, Continuous (g · ω)) :
      Measurable (fun p : Ω × ℂ => g (σ p.1) p.1) :=
    (measurable_uncurry_of_continuous_of_measurable hgc hgm).comp ((hσ.comp measurable_fst).prodMk measurable_fst)
  dbg_trace "time reads passed"
  have hL (i : Fin w.left.length) : Measurable (fun p : Ω × ℂ => min 0 (VL i (σ p.1) p.1-W (σ p.1) p.1)) :=
    measurable_const.min ((hm (VL i) (hLm i) (hLc i)).sub (hm W hWm hWc))
  dbg_trace "left read passed"
  have hR (i : Fin w.right.length) : Measurable (fun p : Ω × ℂ => max 0 (VR i (σ p.1) p.1-W (σ p.1) p.1)) :=
    measurable_const.max ((hm (VR i) (hRm i) (hRc i)).sub (hm W hWm hWc))
  dbg_trace "right read passed"
  have hLeft : Measurable (fun p : Ω × ℂ => ∑ i,w.ρL i*(arg (f p-(min 0 (VL i (σ p.1) p.1-W (σ p.1) p.1):ℝ))/π)) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul
      ((measurable_arg.comp (hf.sub (Complex.measurable_ofReal.comp (hL i)))).div_const _)
  dbg_trace "left sum passed"
  have hRight : Measurable (fun p : Ω × ℂ => ∑ i,w.ρR i*(1-arg (f p-(max 0 (VR i (σ p.1) p.1-W (σ p.1) p.1):ℝ))/π)) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul
      (measurable_const.sub ((measurable_arg.comp (hf.sub (Complex.measurable_ofReal.comp (hR i)))).div_const _))
  dbg_trace "right sum passed"
  have hWind := Complex.measurable_im.comp (ambient_live_log_measurable hWm hWc hσ)
  dbg_trace "winding passed"
  have hangle : Measurable (fun p : Ω × ℂ => arg (f p)/π) := (measurable_arg.comp hf).div_const _
  dbg_trace "angle passed"
  have hmain : Measurable (fun p : Ω × ℂ => 1-2*(arg (f p)/π)-
      (∑ i,w.ρL i*(arg (f p-(min 0 (VL i (σ p.1) p.1-W (σ p.1) p.1):ℝ))/π))+
      (∑ i,w.ρR i*(1-arg (f p-(max 0 (VR i (σ p.1) p.1-W (σ p.1) p.1):ℝ))/π))) :=
    ((measurable_const.sub (measurable_const.mul hangle)).sub hLeft).add hRight
  dbg_trace "main passed"
  have hbody := (measurable_const (a:=lam q)).mul hmain |>.sub ((measurable_const (a:=chi q)).mul hWind)
  dbg_trace "body passed"
  have hcond : MeasurableSet {p : Ω × ℂ | 0<(f p).im} := measurableSet_lt measurable_const (Complex.measurable_im.comp hf)
  dbg_trace "condition passed"
  unfold ambientActiveMean
  exact Measurable.ite hcond hbody measurable_const

theorem ambient_active_mean_read (ω : Ω) (hW : Continuous (W · ω)) {z : ℂ}
    (hz : z∈H\fwdHull (Ito.rpath (W · ω)) (σ ω)) :
    ambientActiveMean q w W VL VR σ ω z=couplingMean q (Ito.rpath (W · ω)) (σ ω)
      (ambientEvolutionMean q w W VL VR ω (σ ω)) z := by
  have hpos : 0<(fwdMap (Ito.rpath (W · ω)) (σ ω) z).im :=
    Ito.im_fwdMap_pos (hW.comp continuous_real_toNNReal) (σ ω).coe_nonneg hz ⟨(σ ω).coe_nonneg,le_rfl⟩
  unfold ambientActiveMean
  dsimp only []
  rw [ambientLiveForward,max_eq_left (σ ω).coe_nonneg,if_pos hz,if_pos hpos,ambient_live_log_eq ω hz]
  unfold couplingMean ambientEvolutionMean
  change _ = lam q*(-1+2*Impl.jumpExt 0 (fwdMap (Ito.rpath (W · ω)) (σ ω) z)-
      (∑ i,w.ρL i*(1-Impl.jumpExt (min 0 (VL i (σ ω) ω-W (σ ω) ω))
        (fwdMap (Ito.rpath (W · ω)) (σ ω) z)))+
      (∑ i,w.ρR i*Impl.jumpExt (max 0 (VR i (σ ω) ω-W (σ ω) ω))
        (fwdMap (Ito.rpath (W · ω)) (σ ω) z)))-
      chi q*(logDerivFwd (Ito.rpath (W · ω)) (σ ω) z).im
  simp only [Impl.jumpExt_eq,ofReal_zero,sub_zero,sub_sub_cancel]
  ring

end IGBlueprint.Lib.N4_1
