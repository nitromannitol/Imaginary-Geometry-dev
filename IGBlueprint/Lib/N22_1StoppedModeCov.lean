import IGBlueprint.Lib.N21_3Bil
import IGBlueprint.Lib.N21_3HadPlane
import IGBlueprint.Lib.N22_1CapacityUpper

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal Classical
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3

/-- The full covariance drop of the constant and two first modes holds
on any locally generated segment before a compact exit, with no global
continuation hypothesis and arbitrary initial capacity. -/
theorem stopped_mode_covariance {e : PlaneRay} {s T R δ : ℝ} {t : ℝ≥0}
    (he : e.geometricTo T) (hst : s+(t:ℝ)≤T)
    (hR : 0<R) (hTrace : e.trace (s+t)⊆closedBall (0:ℂ) R)
    (hδ0 : 0≤δ) (hδ : δ<R⁻¹)
    {b : ℂ→ℝ} (hbc : Continuous b) (hbs : ∀ x,δ<‖x‖→b x=0)
    (hbr : ∀ (c : Circle) (x : ℂ),b (c*x)=b x)
    (a f g : TestOn puncPlane) (ha : ∫ z,a z=1)
    (has : ∀ x,δ<‖x‖→a x=0) (har : ∀ (c : Circle) (x : ℂ),a (c*x)=a x)
    (hfr : ∀ z,f z=b z*z.re) (hgi : ∀ z,g z=b z*z.im) :
    let tests : Fin 3→TestOn puncPlane := ![a,f,g]
    let C := ∫ z,b z*‖z‖^2
    let d (u : ℝ) : Fin 3→ℝ := ![1,Real.exp (s+u)*Real.cos ((e.inward s).W u.toNNReal)*C,
      Real.exp (s+u)*Real.sin ((e.inward s).W u.toNNReal)*C]
    ∀ i j,planeCross e s (tests i) (tests j)-planeCross e (s+t) (tests i) (tests j)=
      ∫ u in (0:ℝ)..t,d u i*d u j := by
  intro tests C d
  obtain ⟨hs,hgen,hW⟩ := flow_of_geometricTo he hst
  have hst' : s≤T := by linarith [t.coe_nonneg]
  have hKs := isClosed_trace e s he.1 (he.2.2.1.mono (Iic_subset_Iic.2 hst'))
  have hKt := isClosed_trace e (s+t) he.1 (he.2.2.1.mono (Iic_subset_Iic.2 hst))
  have hB : closedBall 0 δ⊆recipChart (e.inv (s+t)) '' ball 0 1 :=
    (closedBall_subset_ball hδ).trans (recipBall_of_trace_subset hR hTrace (hgen t le_rfl).1.1)
  have hA : ∀ i,tsupport (tests i)⊆recipChart (e.inv (s+t)) '' ball 0 1 := by
    intro i
    fin_cases i
    · exact (tsupport_subset_closedBall (z:=0) fun x hx=>has x (by simpa using hx)).trans hB
    · change tsupport f⊆_
      rw [show (f:ℂ→ℝ)=fun x=>b x*x.re from funext hfr]
      exact tsupport_mode_subset hbs hB _
    · change tsupport g⊆_
      rw [show (g:ℂ→ℝ)=fun x=>b x*x.im from funext hgi]
      exact tsupport_mode_subset hbs hB _
  have hD (i : Fin 3) (u : ℝ) (hu : u∈Icc 0 (t:ℝ)) :
      (∫ z,tests i z*hadK (e.inward s).W u
        (radialMap (e.inward s).W u.toNNReal (cInv e s z)))=d u i := by
    fin_cases i
    · obtain ⟨hVo,hg',hgD,hg0,-⟩ := kernel_chart_recip hs hgen hδ0 hB hu
      change (∫ z,a z*hadK (e.inward s).W u
        (radialMap (e.inward s).W u.toNNReal (cInv e s z)))=1
      have hh := integral_radial_mul_kernel hVo hg' hgD hg0 hδ0 hB (e.inward s).W u a.continuous has har
      rw [ha] at hh
      simpa only [Function.comp_apply,mul_one] using hh
    · change (∫ z,f z*hadK (e.inward s).W u
        (radialMap (e.inward s).W u.toNNReal (cInv e s z)))=_
      simp_rw [hfr]
      exact (kernel_modes_recip hs hgen hδ0 hB hbc hbs hbr hu).1
    · change (∫ z,g z*hadK (e.inward s).W u
        (radialMap (e.inward s).W u.toNNReal (cInv e s z)))=_
      simp_rw [hgi]
      exact (kernel_modes_recip hs hgen hδ0 hB hbc hbs hbr hu).2
  have hDc (i : Fin 3) : ContinuousOn (fun u=>d u i) (Icc 0 (t:ℝ)) := by
    fin_cases i
    · exact continuousOn_const
    · exact ((Real.continuous_exp.comp (continuous_const.add continuous_id)).continuousOn.mul
        (Real.continuous_cos.comp_continuousOn hW)).mul continuousOn_const
    · exact ((Real.continuous_exp.comp (continuous_const.add continuous_id)).continuousOn.mul
        (Real.continuous_sin.comp_continuousOn hW)).mul continuousOn_const
  intro i j
  exact planeCross_sub hs hgen hW hKs hKt hδ0 hB (tests i) (tests j) (hA i) (hA j)
    (hD i) (hD j) (hDc i) (hDc j)

end IGBlueprint.Lib.N22_1
