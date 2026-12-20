import IGBlueprint.Lib.N22_1StoppedModeMean
import IGBlueprint.Lib.N22_1StoppedModeClock
import IGBlueprint.Lib.N21_3ModePath
import IGBlueprint.Lib.N22_1StoppedGreenCov

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology Metric MeasureTheory Complex
open scoped NNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3

/-- The explicit first-mode read is governed by the actual local
Loewner coefficient and the two absolute driving angles. -/
def stoppedPhysicalMode (p : Seed) (C : ℝ) (e : PlaneRay) (u : ℝ) : Fin 3→ℝ :=
  ![centerValue e p u,(actualFirst p e u).im/2*C,(actualFirst p e u).re/2*C]

theorem stoppedPhysicalMode_eq {e : PlaneRay} {s R δ : ℝ} (p : Seed)
    (hR : 0<R) (hδ : 0≤δ) (hδR : δ<R⁻¹)
    (hK : e.trace s⊆closedBall (0:ℂ) R) (he : e.geometricTo s)
    (a f g : TestOn puncPlane) (ha : ∫ z,a z=1)
    (has : ∀ z,δ<‖z‖→a z=0) (har : ∀ (c : Circle) z,a (c*z)=a z)
    (hfr : ∀ z,f z=a z*z.re) (hgi : ∀ z,g z=a z*z.im)
    {M : PlaneField} (hM : Represents M (e.outside s) (e.mean p s)) :
    ∀ i : Fin 3,M (planeTest (![a,f,g] i))=stoppedPhysicalMode p (∫ z,a z*‖z‖^2) e s i := by
  have hf := (he.2.2.2 _ le_rfl).2.1.1
  obtain ⟨h₀,h₁,h₂⟩ := stopped_mode_mean p hR hδ hδR hK hf a.continuous has har a f g ha has har hfr hgi hM
  have hfirst : actualFirst p e s=I*(deriv (firstH e p s) 0*deriv (cInv e s) 0) :=
    (first_eq hf p).symm
  intro i
  fin_cases i
  · exact h₀
  · simpa [stoppedPhysicalMode,hfirst,Complex.mul_im] using h₁
  · simpa [stoppedPhysicalMode,hfirst,Complex.mul_re,neg_div] using h₂

theorem continuousOn_stoppedPhysicalMode {e : PlaneRay} {s T : ℝ} (hST : s≤T)
    (he : e.geometricTo T) (hc : e∈N20_0.planeCont) (p : Seed) (C : ℝ) (i : Fin 3) :
    ContinuousOn (fun u=>stoppedPhysicalMode p C e u i) (Icc s T) := by
  have hU : ContinuousOn e.U (Icc s T) := he.2.1.mono (Icc_subset_Iic_self)
  have hV : ContinuousOn e.V (Icc s T) := by
    exact hU.add hc.2.continuousOn
  have hk := continuousOn_kCoef_Icc hST he
  have hf : ContinuousOn (actualFirst p e) (Icc s T) := by
    unfold actualFirst cis
    fun_prop
  fin_cases i
  · simp only [stoppedPhysicalMode,Matrix.cons_val_zero]
    simp_rw [centerValue_explicit]
    exact (((continuousOn_const.add (hU.const_mul _)).add (hV.const_mul _)).add
      (continuousOn_id.const_mul _)).sub continuousOn_const
  · exact ((continuous_im.comp_continuousOn hf).div_const _).mul_const _
  · exact ((continuous_re.comp_continuousOn hf).div_const _).mul_const _

end IGBlueprint.Lib.N22_1
