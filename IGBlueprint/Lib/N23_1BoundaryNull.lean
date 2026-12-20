import IGBlueprint.Lib.N20_2ColD
import Mathlib.Analysis.Complex.JensenFormula

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint

/-- A bounded holomorphic zero-free function on the disk cannot be
uniformly arbitrarily small along radial approximations to a set of
boundary angles of positive measure. -/
theorem volume_zero_of_radial_small {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F D) (hn : ∀ z ∈ D, F z ≠ 0)
    {E : Set ℝ} (hEm : MeasurableSet E) (hEI : E ⊆ Icc 0 fullTurn)
    {M : ℝ} (hM : 0 < M) (hbound : ∀ z ∈ D, ‖F z‖ ≤ M)
    (hsmall : ∀ δ > (0 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
      ∀ θ ∈ E, ‖F ((r : ℂ)*cis θ)‖ < δ) : volume E = 0 := by
  let I := Icc (0 : ℝ) fullTurn
  have hturn : 0 < fullTurn := by unfold fullTurn; positivity
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hIfin : volume I ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hEfin : volume E ≠ ⊤ := ne_top_of_le_ne_top hIfin (measure_mono hEI)
  by_contra hE0
  have hm : 0 < (volume E).toReal := ENNReal.toReal_pos hE0 hEfin
  let C := fullTurn*(Real.log M - Real.log ‖F 0‖)
  let L := max C 0 / (volume E).toReal + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let δ := Real.exp (Real.log M - L)
  have hδ : 0 < δ := Real.exp_pos _
  obtain ⟨r,⟨hr,hr1⟩,hsmall⟩ := hsmall δ hδ
  let z := fun θ : ℝ => (r : ℂ)*cis θ
  have hzD (θ : ℝ) : z θ ∈ D := by
    apply mem_ball_zero_iff.2
    dsimp [z]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,cis,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact hr1
  have hzcont : Continuous z := continuous_const.mul hcis
  have hFcont : Continuous (fun θ => F (z θ)) :=
    continuousOn_univ.1 (hd.continuousOn.comp hzcont.continuousOn fun θ _ => hzD θ)
  have hnorm : Continuous (fun θ => Real.log ‖F (z θ)‖) :=
    hFcont.norm.log fun θ => norm_ne_zero_iff.2 (hn _ (hzD θ))
  let G := fun θ : ℝ => Real.log M - Real.log ‖F (z θ)‖
  have hGcont : Continuous G := continuous_const.sub hnorm
  have hG_int : IntegrableOn G I := hGcont.continuousOn.integrableOn_compact isCompact_Icc
  have hGnonneg (θ : ℝ) : 0 ≤ G θ := sub_nonneg.2 (Real.log_le_log
    (norm_pos_iff.2 (hn _ (hzD θ))) (hbound _ (hzD θ)))
  have hsub : closedBall (0 : ℂ) |r| ⊆ D := fun a ha => mem_ball_zero_iff.2
    ((mem_closedBall_zero_iff.1 ha).trans_lt (by rwa [abs_of_pos hr]))
  have hMean := (hd.analyticOnNhd isOpen_ball).mono hsub
  have hEq := hMean.circleAverage_log_norm_of_ne_zero (fun a ha => hn a (hsub ha))
  rw [Real.circleAverage_def,smul_eq_mul] at hEq
  have hzEq (θ : ℝ) : circleMap 0 r θ = z θ := by rw [circleMap_zero]; rfl
  simp only [hzEq] at hEq
  have hpos : (2*π : ℝ) ≠ 0 := by positivity
  have hMeanInt : (∫ θ in (0 : ℝ)..2*π, Real.log ‖F (z θ)‖) =
      2*π*Real.log ‖F 0‖ := by
    calc
      _ = (2*π)*((2*π)⁻¹ * ∫ θ in (0 : ℝ)..2*π, Real.log ‖F (z θ)‖) := by
        rw [← mul_assoc,mul_inv_cancel₀ hpos,one_mul]
      _ = _ := by rw [hEq]
  have hGI : (∫ θ in I, G θ) = C := by
    rw [show I = Icc 0 (2*π) from rfl,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2*π)]
    unfold G C fullTurn
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hnorm.intervalIntegrable 0 (2*π)),intervalIntegral.integral_const,hMeanInt]
    simp [smul_eq_mul]
    ring
  have hlarge : ∀ θ ∈ E, L ≤ G θ := by
    intro θ hθ
    have hlog := Real.log_le_log (norm_pos_iff.2 (hn _ (hzD θ))) (hsmall θ hθ).le
    rw [show δ = Real.exp (Real.log M-L) from rfl,Real.log_exp] at hlog
    exact le_sub_comm.1 hlog
  have hlow := setIntegral_mono_on (integrableOn_const hEfin (C := L))
    (hG_int.mono_set hEI) hEm hlarge
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,measureReal_def] at hlow
  have hle := setIntegral_mono_set hG_int (ae_of_all _ hGnonneg) (ae_of_all _ hEI)
  rw [hGI] at hle
  have hC := hlow.trans hle
  have hmul : (volume E).toReal * L = max C 0 + (volume E).toReal := by
    dsimp [L]
    rw [mul_add,mul_one,mul_div_cancel₀ _ hm.ne']
  rw [hmul] at hC
  linarith [le_max_left C 0]

/-- A holomorphic zero-free function on the disk, continuous on its
closure, has zero angular measure of boundary zeros. Jensen's harmonic
logarithm identity keeps its radial logarithmic integrals constant;
uniform continuity would force those integrals to diverge if the
boundary zero set had positive measure. -/
theorem volume_boundary_zero {F : ℂ → ℂ} (hc : ContinuousOn F (closure D))
    (hd : DifferentiableOn ℂ F D) (hn : ∀ z ∈ D, F z ≠ 0) :
    volume {θ ∈ Icc (0 : ℝ) fullTurn | F (cis θ) = 0} = 0 := by
  let I := Icc (0 : ℝ) fullTurn
  let E := {θ ∈ I | F (cis θ) = 0}
  have hturn : 0 < fullTurn := by unfold fullTurn; positivity
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hcB : Continuous fun θ : ℝ => F (cis θ) :=
    continuousOn_univ.1 (hc.comp hcis.continuousOn fun θ _ => N20_2.mem_closure_D
      (by rw [cis,Complex.norm_exp_ofReal_mul_I]))
  have hEm : MeasurableSet E := isClosed_Icc.measurableSet.inter (isClosed_eq hcB continuous_const).measurableSet
  have hEI : E ⊆ I := fun _ h => h.1
  have hDcompact : IsCompact (closure D) := by rw [D,closure_ball _ one_ne_zero]; exact isCompact_closedBall _ _
  have h0D : (0 : ℂ) ∈ D := mem_ball_self zero_lt_one
  obtain ⟨a,ha,hmax⟩ := hDcompact.exists_isMaxOn ⟨0,subset_closure h0D⟩ hc.norm
  let M : ℝ := 1+‖F a‖
  have hM : 0 < M := by dsimp [M]; positivity
  have hbound (z : ℂ) (hz : z ∈ closure D) : ‖F z‖ ≤ M :=
    (hmax hz).trans (by dsimp [M]; linarith)
  apply volume_zero_of_radial_small hd hn hEm hEI hM (fun z hz => hbound z (subset_closure hz))
  intro δ hδ
  obtain ⟨ε,hε,hclose⟩ := Metric.uniformContinuousOn_iff.1
    (hDcompact.uniformContinuousOn_of_continuous hc) δ hδ
  let r : ℝ := 1-min (1/2) (ε/2)
  have hr : 0 < r := by dsimp [r]; linarith [min_le_left (1/2 : ℝ) (ε/2)]
  have hr1 : r < 1 := by dsimp [r]; have := lt_min (show (0 : ℝ) < 1/2 by norm_num) (show 0 < ε/2 by positivity); linarith
  have hrε : 1-r < ε := by dsimp [r]; linarith [min_le_right (1/2 : ℝ) (ε/2)]
  refine ⟨r,⟨hr,hr1⟩,fun θ hθ => ?_⟩
  have hcircle : cis θ ∈ closure D := N20_2.mem_closure_D (by rw [cis,Complex.norm_exp_ofReal_mul_I])
  have hzD : (r : ℂ)*cis θ ∈ D := by
    apply mem_ball_zero_iff.2
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,cis,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact hr1
  have hdist : dist ((r : ℂ)*cis θ) (cis θ) < ε := by
    rw [dist_eq_norm]
    rw [show (r : ℂ)*cis θ-cis θ = ((r : ℂ)-1)*cis θ by ring,norm_mul,
      show ‖cis θ‖ = 1 by rw [cis,Complex.norm_exp_ofReal_mul_I],mul_one,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.2 hr1)]
    linarith
  have h := hclose _ (subset_closure hzD) _ hcircle hdist
  have hzero : F (cis θ) = 0 := hθ.2
  rwa [hzero,dist_zero_right] at h

/-- Every prescribed original circle point has a harmonic-null
boundary fiber in any valid radial disk map: its inverse takes
interior disk points into the open disk, so the translated
holomorphic function is zero-free there. -/
theorem volume_radial_boundary_fiber {W : Angle} {t : ℝ≥0} (hg : diskGenerated W t)
    {y : ℂ} (hy : y ∈ circle) :
    volume {θ ∈ Icc (0 : ℝ) fullTurn | radialInv W t (cis θ) = y} = 0 := by
  have hn : ∀ z ∈ D, radialInv W t z - y ≠ 0 := by
    intro z hz h
    have hD := N20_2.mem_D_of_mem (hg.2.2.1.mapsTo hz)
    have hnorm := mem_ball_zero_iff.1 hD
    rw [sub_eq_zero.1 h,mem_sphere_zero_iff_norm.1 hy] at hnorm
    linarith
  have h := volume_boundary_zero (F := fun z => radialInv W t z-y)
    (hg.1.sub continuousOn_const) (hg.2.1.sub (differentiableOn_const y)) hn
  simpa only [sub_eq_zero] using h

end IGBlueprint.Lib.N23_1
