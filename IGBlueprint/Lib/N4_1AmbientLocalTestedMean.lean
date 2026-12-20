import IGBlueprint.Lib.N4_1AmbientOneLaunchPoints
import IGBlueprint.Lib.N4_1AmbientDomainWeightData
import IGBlueprint.Lib.N4_1AmbientTestedTargetIntegrability
import IGBlueprint.Lib.N4_1AmbientOneLaunchMean
import IGBlueprint.Lib.N4_1AmbientInitialPairing
import IGBlueprint.Lib.N4_1AmbientFrozenAdapted
import IGBlueprint.Lib.N4_1AmbientCapAnnounce
import IGBlueprint.Lib.N4_1AmbientActualCoeffBound
import IGBlueprint.Lib.N4_1AmbientSpatialClipData
import IGBlueprint.Lib.N4_1AmbientPointTargetRead
import IGBlueprint.Lib.N4_1AmbientDriftPointRead
import IGBlueprint.Lib.N4_1Stage

/-! Assemble the one-launch tested comparison from the concrete
clock, martingales and actual stages, with the spatial and announcing
stop data derived internally. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex QuantumZipper InteractingSLE InteractingSLE.Ito InteractingSLE.Ito.GenCont InteractingSLE.Coupling ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Adapt N2_2Integrand N2_2Green Classical
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] [Approximable F Q]
    {X Y : Ω → Stage} {σ : Ω → ℝ≥0} {β M B G D I C : ℝ≥0 → Ω → ℝ}
    {s a : ℝ≥0 → Ω → ℝ≥0} {q : ℝ} {w v : Word}
    {a₁ l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 2000000 in
theorem ambient_local_tested_mean_data
    (hQP : Q ≪ P) (hF : usualAugmentation F P=F)
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω:WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω)) (hs : ∀ ω, StrictMono (s · ω))
    (hInv : ∀ u ω, s (a u ω) ω=u) (hInv' : ∀ t ω, a (s t ω) ω=t)
    (hs0 : ∀ ω, s 0 ω=0) (hsc : ∀ ω, Continuous (s · ω)) (hac : ∀ ω, Continuous (a · ω))
    (hsm : ∀ t, Measurable[F t] (s t)) (hSb : ∀ u, ∃ R, ∀ ω, a u ω≤R)
    {T U N : ℝ≥0} (hT : ∀ ω, σ ω≤T) (hSN : ∀ ω, T≤a N ω) (hU : ∀ ω, s (σ ω) ω≤U)
    (hσ : IsStoppingTime F (stopE σ))
    (hM : IsFilteredBrownianReal F M Q) (hMc : ∀ ω, Continuous (M · ω))
    (hG : Martingale G F Q) (hGc : ∀ ω, Continuous (G · ω))
    (hGB : ∀ ω t, t≤σ ω → G t ω=B (s t ω) ω)
    (hDm : ∀ t, Measurable[F t] (D t)) (hDc : ∀ ω, Continuous (D · ω))
    (hcross : Martingale (fun t ω => G t ω*M (min t (σ ω)) ω-
      ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),D u.toNNReal ω) F Q)
    (hIe : ∀ ω t, t≤σ ω → I t ω=∫ u in (0:ℝ)..t,D u.toNNReal ω^2)
    (hsi : ∀ ω t, t≤σ ω → (s t ω:ℝ)=I t ω)
    {Kₘ L ε Kc : ℝ} (hKₘ : 0≤Kₘ) (hL : 0≤L) (hε : 0<ε) (hKc : 0≤Kc)
    (hMK : ∀ ω t, |M (min t (σ ω)) ω|≤Kₘ) (hDK : ∀ ω t, |D t ω|≤L)
    (hDpos : ∀ ω t, t≤σ ω → ε≤D t ω)
    (hMβ : ∀ ω t, t≤σ ω → M t ω=β t ω+∫ u in (0:ℝ)..t,C u.toNNReal ω)
    (hCm : ∀ t, Measurable (C t)) (hCc : ∀ ω, Continuous (C · ω)) (hCK : ∀ ω t, |C t ω|≤Kc)
    (hE : IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P F (drvW X) (drvL w X) (drvR w X) β (drvζ X))
    (hE' : IsIntegratedSLEEvolution q v.xL v.xR v.ρL v.ρR Q (samplingFiltration ha ham) (drvW Y) (drvL v Y) (drvR v Y) B (drvζ Y))
    (hF' : usualAugmentation (samplingFiltration ha ham) Q=samplingFiltration ha ham)

    (hq : 0<q) (hw : w.ready) (hv : v.ready)
    (hβc : ∀ ω, Continuous (β · ω)) (hBc : ∀ ω, Continuous (B · ω))
    (hXm : Measurable X) (hYm : Measurable Y)
    (hX : ∀ ω, (X ω).generated ∧ (X ω).toDrive.frozen w ∧ (X ω).W 0=0 ∧ 0<(X ω).life)
    (hY : ∀ ω, (Y ω).generated ∧ (Y ω).toDrive.frozen v ∧ (Y ω).W 0=0 ∧ 0<(Y ω).life)
    (hXl : ∀ ω, (σ ω:ℝ≥0∞)≤(X ω).life)
    (hYl : ∀ ω, (s (σ ω) ω:ℝ≥0∞)≤(Y ω).life)
    (p : ∀ ω, ProtectedChartGeometry (Ito.rpath (X ω).W) (σ ω) a₁ l r K φ)
    (hl : l<0) (hr : 0<r) (hra : r<a₁) (hK : IsHPHull K) (hφ : IsMapOut K φ) (d₀ : ℝ)
    (hclock : ∀ ω t, t≤σ ω → (s t ω:ℝ)=(p ω).s ((p ω).C t))
    (hYp : ∀ ω u, u ≤ s (σ ω) ω → (Y ω).W u=(p ω).U u-d₀)
    (hD : ∀ ω t, t≤σ ω → D t ω=(deriv (canonicalChart a₁ K (X ω).W t) ((X ω).W t)).re)
    {a₀ : ℂ → ℝ} (ξ ξ' : HTest) {M₀ : Ω → ℝ}
    (hOld : TendstoInMeasure P (predSum (stoppedProcess β (stopE σ)) (ambientTestedPoisson (drvW X) σ ξ))
      atTop (fun ω => against (w.mean q) ξ-M₀ ω)) :
    let J := H∩(Sec7.targetChange a₁) ⁻¹' Kᶜ
    let ψ := fun z => φ (Sec7.targetChange a₁ z)-(d₀:ℂ)
    let d := ambientPointTarget q w v (drvW X) (drvW Y) (drvL w X) (drvR w X) (drvL v Y) (drvR v Y)
      σ (fun ω => s (σ ω) ω) J ψ a₀
    MeasurableSet J → ContinuousOn ψ J → MapsTo ψ J H → ContinuousOn a₀ J → tsupport ξ⊆J →
    (∀ f, against f ξ'=against (f ∘ ψ) ξ) →
    (∀ z∈J, ∀ᵐ ω ∂Q, z∈fwdHull (rpath (X ω).W) (σ ω) →
      Tendsto (fun t =>
        ((X ω).reword w t.toNNReal).mean q (fwdMap (rpath (X ω).W) t z)-
          chi q*(logDerivFwd (rpath (X ω).W) t z).im-
        (((Y ω).reword v (s t.toNNReal ω)).mean q (fwdMap (rpath (Y ω).W) (s t.toNNReal ω) (ψ z))-
          chi q*((logDerivFwd (rpath (Y ω).W) (s t.toNNReal ω) (ψ z)).im+a₀ z)))
        (𝓝[<] (swallowTime (rpath (X ω).W) z).toReal) (𝓝 0)) →
    ∃ Jref : Ω → ℝ, MemLp Jref 2 Q ∧
      TendstoInMeasure Q (predSum (stoppedProcess B (stopE (fun ω => s (σ ω) ω)))
        (ambientTestedPoisson (drvW Y) (fun ω => s (σ ω) ω) ξ')) atTop Jref ∧
      (∀ᵐ ω ∂Q, Integrable (fun z => d (ω,z)*ξ z)) ∧
      M₀=ᵐ[Q] fun ω => against (v.mean q) ξ'-chi q*against a₀ ξ-Jref ω-against (fun z => d (ω,z)) ξ := by
  intro J ψ d hJm hψc hψH ha₀c hξ hpush hLost
  let F' := samplingFiltration ha ham
  haveI : F'.IsRightContinuous := ambient_sampling_right_continuous ha ham hs hInv
  let S (ω : Ω) := s (σ ω) ω
  have hS : IsStoppingTime F' (stopE S) := ambient_clock_stop_image ha ham hs hInv hσ
  have hσm : Measurable σ := ENNReal.measurable_toNNReal.comp hσ.measurable'
  have hSm : Measurable S := ENNReal.measurable_toNNReal.comp hS.measurable'
  have hWc (ω : Ω) : Continuous (X ω).W := (hX ω).2.1.1
  have hVc (ω : Ω) : Continuous (Y ω).W := (hY ω).2.1.1
  have hW := ambient_frozen_adapted hF hE.2.1 (fun t => (N4_1Stage.measurable_W_at t).comp hXm)
    (ae_of_all _ fun ω => ⟨(hX ω).2.2.2,hWc ω,fun t ht => ((hX ω).2.1.2.2.2 t ht).1⟩)
  have hV := ambient_frozen_adapted hF' hE'.2.1 (fun t => (N4_1Stage.measurable_W_at t).comp hYm)
    (ae_of_all _ fun ω => ⟨(hY ω).2.2.2,hVc ω,fun t ht => ((hY ω).2.1.2.2.2 t ht).1⟩)
  have hFc : ∀ᵐ ω ∂Q, (∀ i, Continuous ((X ω).toDrive.left w i)) ∧
      (∀ i, Continuous ((X ω).toDrive.right w i)) ∧ (∀ i, Continuous ((Y ω).toDrive.left v i)) ∧
      (∀ i, Continuous ((Y ω).toDrive.right v i)) := ae_of_all _ fun ω => ⟨
    fun i => (hX ω).2.1.2.1 .left i,fun i => (hX ω).2.1.2.1 .right i,
    fun i => (hY ω).2.1.2.1 .left i,fun i => (hY ω).2.1.2.1 .right i⟩
  obtain ⟨τ,hτ,hτm,hτζ,hτle,hτlim⟩ := ambient_cap_announce hE hq hw.2 hF hσ (ae_of_all _ hXl)
  obtain ⟨η,hη,hηm,hηζ,hηle,hηlim⟩ := ambient_cap_announce hE' hq hv.2 hF' hS (ae_of_all _ hYl)
  let ψ₀ := J.piecewise ψ (fun _ => (0:ℂ))
  let a₁₀ := J.piecewise a₀ (fun _ => (0:ℝ))
  have hψ₀ : Measurable ψ₀ := hψc.measurable_piecewise continuousOn_const hJm
  have ha₁₀ : Measurable a₁₀ := ha₀c.measurable_piecewise continuousOn_const hJm
  have hpush₀ (f : ℂ → ℝ) : against f ξ'=against (f ∘ ψ₀) ξ := by
    rw [hpush]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      by_cases hz : z∈J
      · simp [Function.comp_def,ψ₀,hz]
      · simp [image_eq_zero_of_notMem_tsupport (fun h => hz (hξ h))]
  let g := fun p : Ω × ℂ => ambientDiscrepancy (drvW X) (drvW Y) D s σ J ψ p.1 p.2
  have hge : g=fun p : Ω × ℂ => ambientDiscrepancy (drvW X) (drvW Y) D s σ J ψ₀ p.1 p.2 := by
    funext p u
    by_cases hz : p.2∈J <;> simp [g,ambientDiscrepancy,ψ₀,hz]
  have hgs := ambient_discrepancy_slab ha ham hs hInv hs0 hsm hsc hW hWc hV hVc hDm hDc hσ hJm hψ₀
  have hgs' : ∀ t : ℝ≥0, @Measurable (ℝ × (Ω × ℂ)) ℝ
      ((borel ℝ).prod (WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 (borel ℂ)) t)) _
      (fun p => g p.2 (min p.1 (t:ℝ))) := by
    rw [hge]
    exact hgs
  have hgm := (ambient_spatial_clip_data (g:=g) (ambient_discrepancy_cut hT hs) hgs' (L:=0) le_rfl).2.2.2.2
  have hbound (ω : Ω) : ∃ R : ℝ, ∀ z u, |g (ω,z) u|≤R := by
    obtain ⟨R,_,hR⟩ := ambient_actual_coeff_bound (W:=drvW X) (V:=drvW Y) (D:=D) ω
      (hWc ω) (hX ω).2.2.1 (hVc ω) (hs ω) (hs0 ω) (p ω) hl hr hra hK hφ d₀
      (hclock ω) (hYp ω) (hD ω)
    exact ⟨R,hR⟩
  have hde : d=ambientPointTarget q w v (drvW X) (drvW Y) (drvL w X) (drvR w X)
      (drvL v Y) (drvR v Y) σ S J ψ₀ a₁₀ := by
    funext p
    by_cases hz : p.2∈J <;> simp [d,ambientPointTarget,ψ₀,a₁₀,S,hz]
  have hdm : Measurable d := by
    rw [hde]
    exact ambient_point_target_measurable (fun t => (hW t).mono (F.le t) le_rfl) hWc
      (fun t => (hV t).mono (F'.le t) le_rfl) hVc
      (fun i t => (N4_1Stage.measurable_V_at .left i.val t).comp hXm) (fun i ω => (hX ω).2.1.2.1 .left i)
      (fun i t => (N4_1Stage.measurable_V_at .right i.val t).comp hXm) (fun i ω => (hX ω).2.1.2.1 .right i)
      (fun i t => (N4_1Stage.measurable_V_at .left i.val t).comp hYm) (fun i ω => (hY ω).2.1.2.1 .left i)
      (fun i t => (N4_1Stage.measurable_V_at .right i.val t).comp hYm) (fun i ω => (hY ω).2.1.2.1 .right i)
      hσm hSm hJm hψ₀ ha₁₀
  have hVm := ambient_point_drift_measurable hW hWc hCm hCc hσ hσm
  obtain ⟨μ,b,hμ,hbm,⟨Lφ,hLφ,hbL⟩,hμH,hheight,hbJ,hb0,hread,htransfer⟩ := exists_ambient_domain_weight_data ξ hξ
  letI := hμ
  obtain ⟨hmm,hm⟩ := ambient_initial_point_data (q:=q) (Q:=μ) w v hJm inter_subset_left hψc hψH ha₀c ξ hξ hbm hLφ hbL hb0
  have hpoint := ambient_one_launch_point_family hQP hF ha ham hs hInv hInv' hs0 hsc hac hsm hSb
    hT hSN hU hσ hM hMc hG hGc hGB hDm hDc hcross hIe hsi hKₘ hL hε hKc hMK hDK hDpos
    hMβ hCm hCc hCK hE hE' hF' hq hβc hBc hW hV hWc hVc hFc p hφ d₀ hclock hYp
    hτ hη hτm hηm hτζ hηζ hτle hηle hτlim hηlim (a₀:=a₀) (μ:=μ) hgm hgs' hLost
  let drift (p : Ω × ℂ) := J.indicator (fun z => ambientPointDrift (drvW X) C σ (p.1,z)) p.2
  have hdriftm : Measurable drift := hVm.indicator (hJm.preimage measurable_snd)
  have hVi (ω : Ω) : Integrable (fun z => drift (ω,z)*b z) μ := by
    have hM := hdriftm.comp (measurable_const.prodMk measurable_id : Measurable (fun z : ℂ => (ω,z)))
    refine (hheight.const_mul (Kc*Lφ)).mono' (hM.mul hbm).aestronglyMeasurable ?_
    filter_upwards [hμH] with z hz
    rw [Real.norm_eq_abs,abs_mul]
    by_cases hzJ : z∈J
    · rw [show drift (ω,z)=ambientPointDrift (drvW X) C σ (ω,z) from indicator_of_mem hzJ _]
      have h := mul_le_mul (ambient_point_drift_bound (W:=drvW X) (σ:=σ) ω (hWc ω) hKc (hCc ω) (hCK ω) hz)
        (hbL z) (abs_nonneg _) (mul_nonneg hKc (show 0≤z.im from (show 0<z.im from hz).le))
      exact h.trans_eq (by ring)
    · rw [show drift (ω,z)=0 from indicator_of_notMem hzJ _,abs_zero,zero_mul]
      exact mul_nonneg (mul_nonneg hKc hLφ) (show 0≤z.im from (show 0<z.im from hz).le)
  have hDint := ambient_tested_target_integrable
    (g:=g) (ambient_continuous_brownian_sqMart hM hMc hσ) hσm hgm hgs'
    (fun p u hu => ambient_discrepancy_cut hT hs p.1 p.2 u hu) hbound hLφ hbm hbL hm hmm hdriftm hdm
    (ae_of_all _ hVi) hpoint
  have hInt : ∀ᵐ ω ∂Q, Integrable (fun z => d (ω,z)*ξ z) := hDint.mono fun ω h => htransfer _ h
  have hp := ambient_tested_poisson_data hW hWc (fun ω => (hX ω).2.2.1)
    (fun ω => (hX ω).1.1) hσ hXl ξ
  have hb := ambient_tested_poisson_data hV hVc (fun ω => (hY ω).2.2.1)
    (fun ω => (hY ω).1.1) hS hYl ξ'
  have hm₀ : against (J.indicator (fun z => v.mean q (ψ z)-w.mean q z-chi q*a₀ z)) ξ=
      against (v.mean q) ξ'-against (w.mean q) ξ-chi q*against a₀ ξ :=
    ambient_initial_pairing (μ:=μ) w v hJm inter_subset_left hψc hψH ha₀c ξ ξ' hξ hpush hbm hLφ hbL hb0 hread
  have hm₁ : J.indicator (fun z => v.mean q (ψ₀ z)-w.mean q z-chi q*a₀ z)=
      J.indicator (fun z => v.mean q (ψ z)-w.mean q z-chi q*a₀ z) := by
    funext z
    by_cases hz : z∈J <;> simp [ψ₀,hz]
  have hpoint' : ∀ n : ℕ, ∀ᵐ z ∂μ, TendstoInMeasure (Q.restrict (ambientCoeffEvent μ g n))
      (predSum (stoppedProcess M (stopE σ)) (fun ω u => ambientClip n (g (ω,z) u))) atTop
      (fun ω => d (ω,z)-(J.indicator (fun z => v.mean q (ψ z)-w.mean q z-chi q*a₀ z)) z+
        J.indicator (fun z => ambientPointDrift (drvW X) C σ (ω,z)) z) := hpoint
  rw [hge] at hgm hgs' hbound hpoint'
  obtain ⟨Jref,hJref,hRef,hEq⟩ := ambient_one_launch_tested_mean (W:=drvW X) (V:=drvW Y)
    (mNew:=against (v.mean q) ξ') hQP ha ham hs hInv hInv' hs0 hsc hac hsm hSb
    hT hSN hU hσ hM hMc hE.1 hβc hE'.1 hBc hG hGc hGB hDm hDc hcross hIe hsi
    hKₘ hε hKc hMK hDpos hMβ hCc (fun ω t _ => hCK ω t) hV hVc ξ ξ' hψ₀ hpush₀ hp hb hOld
    hσm hWc hJm hgm hgs'
    hbound hμH hheight hbm hLφ hbL hbJ hread hCK hm hmm hdm hVm
    hpoint'
  refine ⟨Jref,hJref,hRef,hInt,?_⟩
  filter_upwards [hEq] with ω he
  rw [hm₀] at he
  linarith

set_option maxHeartbeats 2000000 in
theorem ambient_local_tested_mean
    (hQP : Q ≪ P) (hF : usualAugmentation F P=F)
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω:WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω)) (hs : ∀ ω, StrictMono (s · ω))
    (hInv : ∀ u ω, s (a u ω) ω=u) (hInv' : ∀ t ω, a (s t ω) ω=t)
    (hs0 : ∀ ω, s 0 ω=0) (hsc : ∀ ω, Continuous (s · ω)) (hac : ∀ ω, Continuous (a · ω))
    (hsm : ∀ t, Measurable[F t] (s t)) (hSb : ∀ u, ∃ R, ∀ ω, a u ω≤R)
    {T U N : ℝ≥0} (hT : ∀ ω, σ ω≤T) (hSN : ∀ ω, T≤a N ω) (hU : ∀ ω, s (σ ω) ω≤U)
    (hσ : IsStoppingTime F (stopE σ))
    (hM : IsFilteredBrownianReal F M Q) (hMc : ∀ ω, Continuous (M · ω))
    (hG : Martingale G F Q) (hGc : ∀ ω, Continuous (G · ω))
    (hGB : ∀ ω t, t≤σ ω → G t ω=B (s t ω) ω)
    (hDm : ∀ t, Measurable[F t] (D t)) (hDc : ∀ ω, Continuous (D · ω))
    (hcross : Martingale (fun t ω => G t ω*M (min t (σ ω)) ω-
      ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),D u.toNNReal ω) F Q)
    (hIe : ∀ ω t, t≤σ ω → I t ω=∫ u in (0:ℝ)..t,D u.toNNReal ω^2)
    (hsi : ∀ ω t, t≤σ ω → (s t ω:ℝ)=I t ω)
    {Kₘ L ε Kc : ℝ} (hKₘ : 0≤Kₘ) (hL : 0≤L) (hε : 0<ε) (hKc : 0≤Kc)
    (hMK : ∀ ω t, |M (min t (σ ω)) ω|≤Kₘ) (hDK : ∀ ω t, |D t ω|≤L)
    (hDpos : ∀ ω t, t≤σ ω → ε≤D t ω)
    (hMβ : ∀ ω t, t≤σ ω → M t ω=β t ω+∫ u in (0:ℝ)..t,C u.toNNReal ω)
    (hCm : ∀ t, Measurable (C t)) (hCc : ∀ ω, Continuous (C · ω)) (hCK : ∀ ω t, |C t ω|≤Kc)
    (hE : IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P F (drvW X) (drvL w X) (drvR w X) β (drvζ X))
    (hE' : IsIntegratedSLEEvolution q v.xL v.xR v.ρL v.ρR Q (samplingFiltration ha ham) (drvW Y) (drvL v Y) (drvR v Y) B (drvζ Y))
    (hF' : usualAugmentation (samplingFiltration ha ham) Q=samplingFiltration ha ham)

    (hq : 0<q) (hw : w.ready) (hv : v.ready)
    (hβc : ∀ ω, Continuous (β · ω)) (hBc : ∀ ω, Continuous (B · ω))
    (hXm : Measurable X) (hYm : Measurable Y)
    (hX : ∀ ω, (X ω).generated ∧ (X ω).toDrive.frozen w ∧ (X ω).W 0=0 ∧ 0<(X ω).life)
    (hY : ∀ ω, (Y ω).generated ∧ (Y ω).toDrive.frozen v ∧ (Y ω).W 0=0 ∧ 0<(Y ω).life)
    (hXl : ∀ ω, (σ ω:ℝ≥0∞)≤(X ω).life)
    (hYl : ∀ ω, (s (σ ω) ω:ℝ≥0∞)≤(Y ω).life)
    (p : ∀ ω, ProtectedChartGeometry (Ito.rpath (X ω).W) (σ ω) a₁ l r K φ)
    (hl : l<0) (hr : 0<r) (hra : r<a₁) (hK : IsHPHull K) (hφ : IsMapOut K φ) (d₀ : ℝ)
    (hclock : ∀ ω t, t≤σ ω → (s t ω:ℝ)=(p ω).s ((p ω).C t))
    (hYp : ∀ ω u, u ≤ s (σ ω) ω → (Y ω).W u=(p ω).U u-d₀)
    (hD : ∀ ω t, t≤σ ω → D t ω=(deriv (canonicalChart a₁ K (X ω).W t) ((X ω).W t)).re)
    {a₀ : ℂ → ℝ} (ξ ξ' : HTest) {M₀ : Ω → ℝ}
    (hOld : TendstoInMeasure P (predSum (stoppedProcess β (stopE σ)) (ambientTestedPoisson (drvW X) σ ξ))
      atTop (fun ω => against (w.mean q) ξ-M₀ ω)) :
    let J := H∩(Sec7.targetChange a₁) ⁻¹' Kᶜ
    let ψ := fun z => φ (Sec7.targetChange a₁ z)-(d₀:ℂ)
    let d := ambientPointTarget q w v (drvW X) (drvW Y) (drvL w X) (drvR w X) (drvL v Y) (drvR v Y)
      σ (fun ω => s (σ ω) ω) J ψ a₀
    MeasurableSet J → ContinuousOn ψ J → MapsTo ψ J H → ContinuousOn a₀ J → tsupport ξ⊆J →
    (∀ f, against f ξ'=against (f ∘ ψ) ξ) →
    (∀ z∈J, ∀ᵐ ω ∂Q, z∈fwdHull (rpath (X ω).W) (σ ω) →
      Tendsto (fun t =>
        ((X ω).reword w t.toNNReal).mean q (fwdMap (rpath (X ω).W) t z)-
          chi q*(logDerivFwd (rpath (X ω).W) t z).im-
        (((Y ω).reword v (s t.toNNReal ω)).mean q (fwdMap (rpath (Y ω).W) (s t.toNNReal ω) (ψ z))-
          chi q*((logDerivFwd (rpath (Y ω).W) (s t.toNNReal ω) (ψ z)).im+a₀ z)))
        (𝓝[<] (swallowTime (rpath (X ω).W) z).toReal) (𝓝 0)) →
    ∃ Jref : Ω → ℝ, MemLp Jref 2 Q ∧
      TendstoInMeasure Q (predSum (stoppedProcess B (stopE (fun ω => s (σ ω) ω)))
        (ambientTestedPoisson (drvW Y) (fun ω => s (σ ω) ω) ξ')) atTop Jref ∧
      M₀=ᵐ[Q] fun ω => against (v.mean q) ξ'-chi q*against a₀ ξ-Jref ω-against (fun z => d (ω,z)) ξ := by
  intro J ψ d hJm hψc hψH ha₀c hξ hpush hLost
  obtain ⟨Jref,hJref,hRef,_,hEq⟩ := ambient_local_tested_mean_data hQP hF ha ham hs hInv hInv' hs0 hsc hac hsm hSb
    hT hSN hU hσ hM hMc hG hGc hGB hDm hDc hcross hIe hsi hKₘ hL hε hKc hMK hDK hDpos
    hMβ hCm hCc hCK hE hE' hF' hq hw hv hβc hBc hXm hYm hX hY hXl hYl p hl hr hra hK hφ d₀
    hclock hYp hD ξ ξ' hOld hJm hψc hψH ha₀c hξ hpush hLost
  exact ⟨Jref,hJref,hRef,hEq⟩

end IGBlueprint.Lib.N4_1
