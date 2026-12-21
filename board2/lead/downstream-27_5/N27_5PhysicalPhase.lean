import IGBlueprint.Lib.N27_5SelectedTransitions
import IGBlueprint.Lib.N27_5OpeningLogLift
import IGBlueprint.Lib.N27_5RegularOpeningRead

/-! The absolute derivative argument of an actual physical ordinary
opening is the composite of its literal reciprocal logarithmic
opening and the actual exterior logarithm. Thus the full-plane mean
in the same chart has the exact ordinary two-flank prescription. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical Real

namespace IGBlueprint.Lib.N27_5PhysicalPhase
open N27_5PhysicalOpening N27_5OpeningLogLift N27_5LogExterior
open N27_5OrdinaryOpeningMean N27_5RegularOpeningRead
open N29_1 N21_3

/-- The normalized physical derivative lift, with the actual absolute
reciprocal logarithms and the true exponential argument. -/
def ownPhase (e : PlaneRay) (q : ℝ) (o : Opening) (w : ℂ) : ℝ :=
  openingPhase o w+phase e q (openingLog o w)+(Psi e q (openingLog o w)).im

/-- The explicit phase is a genuine continuous derivative lift on the
whole protected opening. The ordinary mean identity uses exactly
that lift, including its original deck. -/
theorem physical_lift_mean {e : PlaneRay} {q : ℝ} (hf : reciprocalDisk (e.trace q) q (e.inv q))
    {k : ℝ} (hk : flowing k) (z₀ : ℂ) (z : ℂ) (R x : ℝ) (hR : 0<R) (hz : 8*R<z.im) :
    let p := Seed.flow k 0 0
    let o := PlaneTurn.before (-e.U q) (-(e.U q+e.X q)) p.ρ z R x
    Lift (halfDisk (3*R)) (physical e q z₀ o) (ownPhase e q o) ∧
    ∀ w∈halfDisk (3*R),e.mean p q (physical e q z₀ o w-z₀)-chi k*ownPhase e q o w=
      o.a.harmonic p.q p.C (o.f w)+o.correction p.q p.b w := by
  intro p o
  let U := halfDisk (3*R)
  have hU : IsOpen U := QuantumZipper.isOpen_H.inter isOpen_ball
  have hzim : 0<z.im := by linarith
  obtain ⟨hL,hD⟩ := opening_log_specs (-e.U q) (-(e.U q+e.X q)) p.ρ z R x hR hz
  have hF := opening_full_disk (-e.U q) (-(e.U q+e.X q)) p.ρ z R x hzim
  have hLe (w : ℂ) (hw : w∈U) : Complex.exp (o.lift w)=o.f w := hL.2.2 w hw.2
  have hMap (w : ℂ) (hw : w∈U) : openingLog o w∈RightHalf := by
    apply openingLog_mem (hLe w hw)
    have h := hF.2.mapsTo hw.1
    rwa [show points dWin=D from isOpen_ball.interior_eq] at h
  have hO := opening_phase_lift o hU (hL.1.mono inter_subset_right) (hD.1.mono inter_subset_right)
    hLe (fun w hw=>hD.2.2 w hw.2)
  have hP := phase_lift hf
  let G := Psi e q∘openingLog o
  have hWd : DifferentiableOn ℂ (openingLog o) U := (hL.1.mono inter_subset_right).neg
  have hG : DifferentiableOn ℂ G U := (differentiableOn_Psi hf).comp hWd hMap
  have hEq : EqOn (fun w=>Complex.exp (G w)+z₀) (physical e q z₀ o) U := by
    intro w hw
    change Complex.exp (Psi e q (openingLog o w))+z₀=chart (e.inv q) (o.f w)+z₀
    rw [exp_Psi hf (hMap w hw),show -(openingLog o w)=o.lift w from neg_neg _,hLe w hw]
  constructor
  · refine ⟨(hO.1.add (hP.1.comp hWd.continuousOn hMap)).add
      (continuous_im.comp_continuousOn hG.continuousOn),?_⟩
    intro w hw
    have hGder : deriv G w=deriv (Psi e q) (openingLog o w)*deriv (openingLog o) w :=
      (((differentiableOn_Psi hf).differentiableAt (isOpen_rightHalf.mem_nhds (hMap w hw))).hasDerivAt.comp w
        ((hWd.differentiableAt (hU.mem_nhds hw)).hasDerivAt)).deriv
    have hFder : deriv (physical e q z₀ o) w=Complex.exp (G w)*deriv G w := by
      rw [←hEq.deriv hU hw]
      exact (((hG.differentiableAt (hU.mem_nhds hw)).hasDerivAt.cexp).add_const _).deriv
    have ha := N4_5X.argOf_mul (N4_5X.argOf_mul (hO.2 w hw) (hP.2 _ (hMap w hw)))
      (N4_5X.argOf_exp (G w))
    rw [hFder,hGder]
    convert ha using 1
    ring
  · intro w hw
    have hPhysical : physical e q z₀ o w-z₀=Complex.exp (G w) := by rw [←hEq hw,add_sub_cancel_right]
    have hJ : e.jCoord q (Complex.exp (G w))=o.f w := by
      change e.jCoord q (Complex.exp (Psi e q (openingLog o w)))=o.f w
      rw [jCoord_exp_Psi hf (hMap w hw),show -(openingLog o w)=o.lift w from neg_neg _,hLe w hw]
    have hPhase := physical_phase_eq hf o (hMap w hw) 0
    have hPhase' : ownPhase e q o w=
        2*(e.extLog q (fun x=>x*e.jCoord q x/Real.exp q) (Complex.exp (G w))).im-
        (e.extLog q (fun x=>-x^2*deriv (e.jCoord q) x/Real.exp q) (Complex.exp (G w))).im-
        π-2*(o.lift w).im+(o.dlift w).im := by
      simpa [ownPhase,G] using hPhase
    have hMean := ordinary_exterior hk e q o (show o.a=e.lifted p.ρ q from rfl)
      (exp_Psi_mem hf (hMap w hw)) hJ
    rw [hPhysical,hPhase']
    exact hMean

end IGBlueprint.Lib.N27_5PhysicalPhase

#print axioms IGBlueprint.Lib.N27_5PhysicalPhase.physical_lift_mean
