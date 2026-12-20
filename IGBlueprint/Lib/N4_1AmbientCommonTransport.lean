import IGBlueprint.Lib.N4_1AmbientCommonMartingales
import IGBlueprint.Lib.N4_1AmbientPullSlab
import IGBlueprint.Lib.N4_1AmbientDriftBound

/-! Transport the actual localized image Poisson integral onto the
original tilted Brownian clock, in the common point-protection stop. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE InteractingSLE.Ito.GenCont
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] [Approximable F P]
    {σ ρ : Ω → ℝ≥0} {M B G D I : ℝ≥0 → Ω → ℝ} {s a : ℝ≥0 → Ω → ℝ≥0}

set_option maxHeartbeats 1000000 in
theorem ambient_common_transport
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω:WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω))
    (hs : ∀ ω, StrictMono (s · ω)) (hInv : ∀ u ω, s (a u ω) ω=u)
    (hInv' : ∀ t ω, a (s t ω) ω=t)
    (hs0 : ∀ ω, s 0 ω=0) (hsc : ∀ ω, Continuous (s · ω)) (hac : ∀ ω, Continuous (a · ω))
    (hsm : ∀ t, Measurable[F t] (s t))
    (hSb : ∀ u, ∃ R, ∀ ω, a u ω≤R)
    {T U N : ℝ≥0} (hT : ∀ ω, σ ω≤T) (hSN : ∀ ω, T≤a N ω)
    (hU : ∀ ω, s (σ ω) ω≤U)
    (hρ : IsStoppingTime F (stopE ρ)) (hle : ∀ ω, ρ ω≤σ ω)
    (hM : IsFilteredBrownianReal F M P) (hMc : ∀ ω, Continuous (M · ω))
    (hB : IsFilteredBrownianReal (samplingFiltration ha ham) B P) (hBc : ∀ ω, Continuous (B · ω))
    (hG : Martingale G F P) (hGc : ∀ ω, Continuous (G · ω))
    (hGB : ∀ ω t, t≤σ ω → G t ω=B (s t ω) ω)
    (hDm : ∀ t, Measurable[F t] (D t)) (hDc : ∀ ω, Continuous (D · ω))
    (hcross : Martingale (fun t ω => G t ω*M (min t (σ ω)) ω-
      ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),D u.toNNReal ω) F P)
    (hIe : ∀ ω t, t≤σ ω → I t ω=∫ u in (0:ℝ)..t,D u.toNNReal ω^2)
    (hsi : ∀ ω t, t≤σ ω → (s t ω:ℝ)=I t ω)
    {K L ε C : ℝ} (hK : 0≤K) (hL : 0≤L) (hC : 0≤C) (hε : 0<ε)
    (hMK : ∀ ω t, |M (min t (σ ω)) ω|≤K)
    (hDK : ∀ ω t, |D t ω|≤L)
    (hDpos : ∀ ω t, t≤σ ω → ε≤D t ω)
    {p : Ω → ℝ → ℝ} {Kp : ℝ}
    (hp : IsIntegrand (samplingFiltration ha ham) p Kp)
    (hpM : ∀ ω u, |p ω u|≤C)
    (hpCut : ∀ ω u, (s (ρ ω) ω:ℝ)<u → p ω u=0)
    (hpSlab : ∀ t : ℝ≥0, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (samplingFiltration ha ham t)) _
      (fun q => p q.2 (min q.1 (t:ℝ))))
    (hpRc : ∀ ω u, ContinuousWithinAt (p ω) (Ici u) u)
    (hp0 : ∀ ω u, u≤0 → p ω u=p ω 0) :
    let η := fun ω => s (ρ ω) ω
    let b := fun ω u => p ω (ambientRealClock (s · ω) u)*D u.toNNReal ω
    IsIntegrand F b ((C*L)^2*(T:ℝ)) ∧
    ∃ J, MemLp J 2 P ∧
      TendstoInMeasure P (predSum (stoppedProcess M (stopE ρ)) b) atTop J ∧
      TendstoInMeasure P (predSum (stoppedProcess B (stopE η)) p) atTop J := by
  intro η b
  let X := stoppedProcess M (stopE ρ)
  let Y := stoppedProcess G (stopE ρ)
  let E (t : ℝ≥0) (ω : Ω) := ∫ u in (0:ℝ)..((min t (ρ ω):ℝ≥0):ℝ),D u.toNNReal ω
  have hη := ambient_clock_stop_image ha ham hs hInv (show IsStoppingTime F (fun ω => (ρ ω:WithTop ℝ≥0)) from hρ)
  have hρm := hρ.measurable'.untopA
  have hηm : Measurable η := hη.measurable'.untopA
  obtain ⟨hX,hY,hXY⟩ := ambient_common_stopped_martingales hM hMc hG hGc hDc hcross hρ hle
  have hread := ambient_common_stopped_read hInv hs hle hGB
  have hYB : IsSqMart (samplingFiltration ha ham) P (readAt Y a) (clockA (stopE η)) := by
    rw [show readAt Y a=stoppedProcess B (stopE η) from hread]
    exact ambient_continuous_brownian_sqMart hB hBc hη
  have hρT (ω : Ω) := (hle ω).trans (hT ω)
  have hbM (ω : Ω) (u : ℝ) : |b ω u|≤C*L := by
    rw [show b ω u=p ω (ambientRealClock (s · ω) u)*D u.toNNReal ω from rfl,abs_mul]
    exact mul_le_mul (hpM ω _) (hDK ω _) (abs_nonneg _) hC
  have hbcut (ω : Ω) (u : ℝ) (hu : (T:ℝ)<u) : b ω u=0 := by
    have hh := (ambientRealClock_strictMono (hs ω)) ((NNReal.coe_le_coe.2 (hρT ω)).trans_lt hu)
    rw [ambientRealClock_coe] at hh
    simp only [b,hpCut ω _ hh,zero_mul]
  have hbm := ambient_pull_coeff_slab ha ham hs hInv hs0 hsc hDm hDc hpSlab hpRc hp0
  have hb := isIntegrand_of_bounded_slab (T:=T) (mul_nonneg hC hL) hbM hbcut hbm
  have hbint (ω : Ω) (r : ℝ) : IntegrableOn (b ω) (Ioc 0 r) := by
    letI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) r)) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    exact ((hb.memLp ω).mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).integrable one_le_two
  obtain ⟨J,hJ,hJL,hJp⟩ := hYB.exists_limit_predSum (show Measurable (stopE η) from hη.measurable') hp
  obtain ⟨V,hV,hVL,hVp⟩ := hX.exists_limit_predSum hρ.measurable' hb
  have hE (ω : Ω) : Continuous (E · ω) :=
    (intervalIntegral.differentiable_integral_of_continuous ((hDc ω).comp continuous_real_toNNReal)).continuous.comp
      (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
  have hXM (t : ℝ≥0) (ω : Ω) : |X t ω|≤K := by
    change |M (min t (ρ ω)) ω|≤K
    simpa only [min_eq_left ((min_le_right t (ρ ω)).trans (hle ω))] using hMK ω (min t (ρ ω))
  have hXf (t : ℝ≥0) (ω : Ω) : X (min t T) ω=X t ω := by
    change M (min (min t T) (ρ ω)) ω=M (min t (ρ ω)) ω
    rw [min_assoc,min_eq_right (hρT ω)]
  have hYf (t : ℝ≥0) (ω : Ω) : Y (min t T) ω=Y t ω := by
    change G (min (min t T) (ρ ω)) ω=G (min t (ρ ω)) ω
    rw [min_assoc,min_eq_right (hρT ω)]
  have hEq := ambient_clock_transport_integral hX hρm hY hXY
    (fun ω => (hMc ω).comp (continuous_id.min continuous_const))
    (fun ω => (hGc ω).comp (continuous_id.min continuous_const)) hE hK hXM hρT hXf hYf
    ha ham hSb hSN hYB hηm (fun ω => ((hs ω).monotone (hle ω)).trans (hU ω))
    (fun ω => ambientRealClock_strictMono (hs ω)) (fun ω => by rw [←NNReal.coe_zero,ambientRealClock_coe,hs0,NNReal.coe_zero])
    (fun ω => ambientRealClock_continuousOn (hsc ω) (ρ ω))
    (fun ω u hu => ambient_live_clock_deriv hDc hIe hsi ω u ⟨hu.1,hu.2.trans_le (NNReal.coe_le_coe.2 (hle ω))⟩)
    (fun ω => ((hDc ω).comp continuous_real_toNNReal).continuousOn)
    hε (fun ω u hu => hDpos ω _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans (hle ω)))
    (fun ω => ambientRealClock_inverse (fun t => hInv' t ω))
    (fun ω => ambientRealClock_inverse (fun t => hInv t ω))
    (fun ω => (ambientRealClock_coe (s · ω) (ρ ω)).symm)
    (fun u ω => ambientRealClock_coe (a · ω) u)
    (fun _ _ => rfl)
    (ambient_clock_clamp_measurable (fun t => (hsm t).mono (F.le t) le_rfl) hsc hρm)
    (ambient_inverse_joint_measurable ha hac)
    (ambient_slope_joint_measurable (fun t => (hDm t).mono (F.le t) le_rfl) hDc)
    hp hb (fun _ _ => rfl) hV hJ hVL hJL hbint
    (ambient_bounded_drift_integrable hρm (mul_nonneg hC hL) hbM hbm)
  refine ⟨hb,J,hJ,hVp.congr_right ?_,?_⟩
  · exact hEq
  · simpa only [show readAt Y a=stoppedProcess B (stopE η) from hread] using hJp

end IGBlueprint.Lib.N4_1
