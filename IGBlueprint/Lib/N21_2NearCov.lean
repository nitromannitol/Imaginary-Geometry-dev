import IGBlueprint.Lib.N21_2PlaneApprox

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3 QuantumZipper QuantumZipper.K3 QuantumZipper.Thm11Asm LQGMetric

theorem plane_pos_riesz_normSq {e : PlaneRay} (he : e.generated) (t : ℝ) (φ : PlaneTest) :
    dualNormSq (e.outside t) (zeroSpace (e.outside t)) (testMeasPos φ)=
      ENNReal.ofReal (‖rieszVec (e.outside t) (zeroSpace (e.outside t)) ((testMeasPos φ).restrict (e.outside t))‖^2) := by
  have hU : IsOpen (e.outside t) := (isClosed_trace e t (he t).1 (he t).2.2.1).isOpen_compl
  haveI : IsFiniteMeasure (testMeasPos φ) := (isGoodMeas_withDensity φ.continuous φ.hasCompactSupport).1
  obtain ⟨hfin,⟨K,hK,_,hμ⟩,hN⟩ := plane_positive_admissible he t φ
  rw [dualNormSq_zeroSpace_restrict hU]
  exact dualNormSq_eq_norm_rieszVec (isDNSpace_zeroSpace _) ⟨K,hK,hμ⟩ hN

theorem plane_near_covVec_tendsto {e : PlaneRay} (he : e.generated) (t : ℝ) (φ : PlaneTest) :
    Tendsto (fun n=>covVec (e.outside t) (entranceNear φ n)) atTop (𝓝 0) := by
  obtain ⟨R,hR,hN⟩ := near_zero_dualNorm_bound he t
  obtain ⟨B,hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hB' : ∀ z,|φ z|≤B := fun z=>by simpa [Real.norm_eq_abs] using hB z
  have hB0 : 0≤B := (abs_nonneg _).trans (hB' 0)
  let U := e.outside t
  let C (n : ℕ) := 8*Real.pi^4*B^2*(2*entranceRadius n)^4
  have hC : Tendsto C atTop (𝓝 0) := by
    have h := (entranceRadius_tendsto.const_mul 2).pow 4 |>.const_mul (8*Real.pi^4*B^2)
    simpa [C] using h
  have hN' (n : ℕ) (hn : 2*entranceRadius n≤R) (ψ : PlaneTest)
      (hs : tsupport ψ⊆closedBall 0 (entranceRadius n)) (hb : ∀ z,|ψ z|≤B) :
      ‖rieszVec U (zeroSpace U) ((testMeasPos ψ).restrict U)‖≤Real.sqrt (C n) := by
    have hr : 0<entranceRadius n := entranceRadius_pos n
    have h := hN _ (by positivity) hn ψ (hs.trans (closedBall_subset_ball (by linarith))) B hB0 hb
    rw [plane_pos_riesz_normSq he t] at h
    have he' := ENNReal.ofReal_le_ofReal_iff (show 0≤C n by unfold C;positivity) |>.1 h
    exact (Real.le_sqrt (norm_nonneg _) (by unfold C;positivity)).2 he'
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hRR : Tendsto (fun n=>2*entranceRadius n) atTop (𝓝 0) := by simpa using entranceRadius_tendsto.const_mul 2
  have hR' := hRR.eventually_lt_const hR
  refine squeeze_zero' (g:=fun n=>2*Real.sqrt (C n)) (Eventually.of_forall fun _=>norm_nonneg _) ?_ ?_
  · filter_upwards [hR'] with n hn
    have hS : tsupport (entranceNear φ n)⊆closedBall 0 (entranceRadius n) := planeNearTest_support φ _ (entranceRadius_pos n)
    have hB'' : ∀ z,|entranceNear φ n z|≤B := planeNearTest_bound φ _ (entranceRadius_pos n) hB'
    have hp := hN' n hn.le (entranceNear φ n) hS hB''
    have hm := hN' n hn.le (-entranceNear φ n) (by simpa using hS) (fun z=>by simpa using hB'' z)
    change ‖covVec U (entranceNear φ n)‖ ≤ 2*Real.sqrt (C n)
    unfold covVec
    change ‖rieszVec U (zeroSpace U) ((testMeasPos (entranceNear φ n)).restrict U)-rieszVec U (zeroSpace U) ((testMeasPos (-entranceNear φ n : PlaneTest)).restrict U)‖≤_
    exact (norm_sub_le _ _).trans (by linarith [hp,hm])
  · simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hC).const_mul 2

theorem plane_delta_covVec_tendsto {e : PlaneRay} (he : e.generated) (t : ℝ) (φ : PlaneTest) :
    Tendsto (fun n=>covVec (e.outside t) (entranceDelta φ n)) atTop (𝓝 0) := by
  have h (n : ℕ) : covVec (e.outside t) (entranceDelta φ n)=
      (-mass (entranceNear φ n)) • covVec (e.outside t) entrancePlaneAnchor+covVec (e.outside t) (entranceNear φ n) := by
    apply plane_covVec_linear he t
    intro z
    change entranceNear φ n z-mass (entranceNear φ n)*entrancePlaneAnchor z=_
    ring
  simp_rw [h]
  have h' := ((entranceNear_mass_tendsto φ).neg.smul_const (covVec (e.outside t) entrancePlaneAnchor)).add (plane_near_covVec_tendsto he t φ)
  simpa using h'

theorem plane_approx_cov_tendsto {e : PlaneRay} (he : e.generated) (t : ℝ) (φ : PlaneTest) :
    Tendsto (fun n=>greenCov (e.outside t) (entranceApprox φ n) (entranceApprox φ n)) atTop (𝓝 (greenCov (e.outside t) φ φ)) := by
  simp_rw [plane_greenCov_inner he t]
  have h (n : ℕ) : covVec (e.outside t) (entranceApprox φ n)=
      (-1:ℝ) • covVec (e.outside t) (entranceDelta φ n)+covVec (e.outside t) φ := by
    apply plane_covVec_linear he t
    intro z
    change φ z-entranceDelta φ n z=_
    ring
  have h' : Tendsto (fun n=>covVec (e.outside t) (entranceApprox φ n)) atTop (𝓝 (covVec (e.outside t) φ)) := by
    simp_rw [h]
    simpa using ((plane_delta_covVec_tendsto he t φ).const_smul (-1:ℝ)).add tendsto_const_nhds
  exact h'.inner h'

end IGBlueprint.Lib.N21_2
