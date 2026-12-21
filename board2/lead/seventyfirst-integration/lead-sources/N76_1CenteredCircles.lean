import IGBlueprint.Lib.N76_1MollifierMass
import LQGMetric.Field.MarkovWeyl2Pot

/-! The literal smooth circle tests have mass one and are radially
symmetric about their centers. Their concentric difference is the
Laplacian of a smooth compactly supported potential. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology Complex Metric Laplacian
open scoped Real ENNReal

namespace IGBlueprint.Lib.N76_1CenteredCircles

open N76_1CircleRead N76_1MollifierMass

/-- The exact radial bump is invariant under unit rotations. -/
theorem scaledBump_rotate (ε : ℝ) (a : Circle) (w : ℂ) :
    scaledBump ε ((a:ℂ)*w)=scaledBump ε w := by
  unfold scaledBump
  rw [mul_div_assoc,norm_mul,Circle.norm_coe,one_mul]

theorem circleKernel_centered_rotate (ε r : ℝ) (a : Circle) (w : ℂ) :
    circleKernel ε (0,r) ((a:ℂ)*w)=circleKernel ε (0,r) w := by
  have ha : (a:ℂ)=circleMap 0 1 (Complex.arg (a:ℂ)) := by
    simpa [circleMap_zero,Circle.norm_coe] using (Complex.norm_mul_exp_arg_mul_I (a:ℂ)).symm
  have hF (θ : ℝ) : circleMap 0 r (θ+Complex.arg (a:ℂ))=(a:ℂ)*circleMap 0 r θ := by
    calc
      _ = circleMap 0 r (Complex.arg (a:ℂ)+θ) := by rw [add_comm θ]
      _ = circleMap 0 1 (Complex.arg (a:ℂ))*circleMap 0 r θ := by rw [circleMap_zero_mul,one_mul]
      _ = _ := congrArg (fun x=>x*circleMap 0 r θ) ha.symm
  unfold circleKernel
  calc
    _ = (2*π)⁻¹ • ∫ θ in 0..2*π, scaledBump ε ((a:ℂ)*w-circleMap 0 r (θ+Complex.arg (a:ℂ))) :=
      Real.circleAverage_eq_integral_add _
    _ = _ := by
      rw [Real.circleAverage_def]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      change scaledBump ε ((a:ℂ)*w-circleMap 0 r (θ+Complex.arg (a:ℂ)))=scaledBump ε (w-circleMap 0 r θ)
      rw [hF,←mul_sub]
      exact scaledBump_rotate ε a _

/-- The normalized angular convolution has exactly the bump mass.
The product integrability follows by translation on each angular fiber. -/
theorem circleKernel_integral {ε : ℝ} (hε : 0<ε) (p : ℂ × ℝ) : ∫ w,circleKernel ε p w=1 := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2*π))
  letI : IsFiniteMeasure μ := ⟨by
    rw [show μ=volume.restrict (Ioc 0 (2*π)) from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  let F (q : ℝ × ℂ) := scaledBump ε (q.2-circleMap p.1 p.2 q.1)
  have hFc : Continuous F := (scaledBump_smooth ε).continuous.comp
    (continuous_snd.sub ((continuous_circleMap p.1 p.2).comp continuous_fst))
  have hb : Integrable (scaledBump ε) := (scaledBump_smooth ε).continuous.integrable_of_hasCompactSupport (scaledBump_compact hε)
  have hFi : Integrable F (μ.prod volume) := by
    rw [integrable_prod_iff hFc.aestronglyMeasurable]
    constructor
    · exact ae_of_all _ fun θ=>by
        change Integrable (fun w : ℂ=>scaledBump ε (w-circleMap p.1 p.2 θ))
        simpa only [sub_eq_add_neg] using hb.comp_add_right (-circleMap p.1 p.2 θ)
    · have he : (fun θ : ℝ=>∫ w : ℂ,‖F (θ,w)‖) = fun _=>∫ w : ℂ,‖scaledBump ε w‖ := by
        funext θ
        simp only [F,sub_eq_add_neg]
        exact integral_add_right_eq_self (fun w : ℂ=>‖scaledBump ε w‖) (-circleMap p.1 p.2 θ)
      rw [he]
      exact integrable_const _
  have he : (fun w=>circleKernel ε p w)=fun w=>(2*π)⁻¹*∫ θ,F (θ,w)∂μ := by
    funext w
    rw [circleKernel,Real.circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le (by positivity)]
  rw [he,integral_const_mul,←integral_integral_swap (f:=fun θ w=>F (θ,w)) hFi]
  have he' : (fun θ : ℝ=>∫ w : ℂ,F (θ,w))=fun _=>1 := by
    funext θ
    simp only [F,sub_eq_add_neg,integral_add_right_eq_self,scaledBump_integral hε]
  rw [he',integral_const,smul_eq_mul,mul_one,show μ.real univ=2*π from by
    rw [Measure.real,show μ=volume.restrict (Ioc 0 (2*π)) from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
    simp [Real.pi_pos.le]]
  exact inv_mul_cancel₀ (by positivity)

/-- The literal signed concentric test is a compact potential's
Cameron--Martin density. The radius of the potential is the outer circle
radius plus the chosen positive smoothing width. -/
theorem exists_centered_potential {ε r R : ℝ} (hε : 0<ε) (hr : 0<r) (hrR : r≤R) :
    ∃ f : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      tsupport f⊆closedBall (0:ℂ) (R+ε) ∧
      ∀ w, -(2*π)⁻¹ * Δ f w = circleKernel ε (0,r) w-circleKernel ε (0,R) w := by
  let σ : ℂ → ℝ := fun w=>circleKernel ε (0,r) w-circleKernel ε (0,R) w
  have hσ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) σ := (circleKernel_smooth hε _).sub (circleKernel_smooth hε _)
  have hrad (a : Circle) (w : ℂ) : σ ((a:ℂ)*w)=σ w := by
    simp only [σ,circleKernel_centered_rotate]
  have hzero (w : ℂ) (hw : R+ε<‖w‖) : σ w=0 := by
    have hr' : 0≤R := hr.le.trans hrR
    have h1 : w∉tsupport (circleKernel ε (0,r)) := by
      intro h
      have := circleKernel_support hε (0,r) h
      rw [mem_closedBall,dist_zero_right,abs_of_nonneg hr.le] at this
      linarith
    have h2 : w∉tsupport (circleKernel ε (0,R)) := by
      intro h
      have := circleKernel_support hε (0,R) h
      rw [mem_closedBall,dist_zero_right,abs_of_nonneg hr'] at this
      linarith
    simp only [σ,image_eq_zero_of_notMem_tsupport h1,image_eq_zero_of_notMem_tsupport h2,sub_zero]
  have hmass : ∫ w,σ w=0 := by
    unfold σ
    rw [integral_sub ((circleKernel_smooth hε _).continuous.integrable_of_hasCompactSupport (circleKernel_compact hε _))
      ((circleKernel_smooth hε _).continuous.integrable_of_hasCompactSupport (circleKernel_compact hε _)),
      circleKernel_integral hε,circleKernel_integral hε,sub_self]
  obtain ⟨f,hf,hf0,hΔ⟩ := LQGMetric.MarkovWeyl2.exists_poisson_radial hσ hrad hzero hmass
  refine ⟨f,hf,closure_minimal ?_ isClosed_closedBall,hΔ⟩
  intro w hw
  by_contra hn
  apply hw
  exact hf0 w (lt_of_not_ge (fun h=>hn (by simpa [mem_closedBall,dist_zero_right] using h)))

end IGBlueprint.Lib.N76_1CenteredCircles

#print axioms IGBlueprint.Lib.N76_1CenteredCircles.scaledBump_rotate
#print axioms IGBlueprint.Lib.N76_1CenteredCircles.circleKernel_centered_rotate
#print axioms IGBlueprint.Lib.N76_1CenteredCircles.circleKernel_integral
#print axioms IGBlueprint.Lib.N76_1CenteredCircles.exists_centered_potential
