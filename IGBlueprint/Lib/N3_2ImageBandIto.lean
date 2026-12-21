import IGBlueprint.Lib.N3_2TiltedImageDriver
import InteractingSLE.Spec.ZhanGT4.DualSeedGlobalExhaust

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 InteractingSLE.Girsanov

/-- The unrestricted-generator positive-time identity survives
exhaustion by genuine positive seed-gap bands. The bounded first
jet is the original-clock noise coefficient throughout. -/
theorem image_band_ito {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B D : ℝ≥0→Ω→ℝ}
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω,Continuous (B · ω))
    {σ : ℝ} (hσ : 0<σ) {T : Ω→ℝ≥0} (hT : IsStoppingTime 𝓕 fun ω=>(T ω:WithTop ℝ≥0))
    {ε t : ℝ≥0} (hε : 0<ε) (hεt : ε≤t)
    {b : Ω→ℝ→ℝ} {F Fx Fxx Fxxx Ft : Ω→ℝ→ℝ}
    {E : ℕ→Set Ω} {S : ℕ→Ω→ℝ≥0} {ρ K : ℕ→ℝ}
    (hρ : ∀ n,0<ρ n)
    (hS : ∀ n,IsStoppingTime 𝓕 fun ω=>(onEvS (E n) ε (S n) ω:WithTop ℝ≥0))
    (hST : ∀ n ω,ω∈E n→S n ω≤T ω)
    (hex : ∀ ω,ε≤T ω→∀ᶠ n in atTop,ω∈E n ∧ S n ω=T ω)
    (hF : ∀ n,IsSeedDriftField σ (ρ n) (K n) B D (onEvB (E n) b) ε
      (onEvS (E n) ε (S n)) (onEv (E n) F) (onEv (E n) Fx)
      (onEv (E n) Fxx) (onEv (E n) Fxxx) (onEv (E n) Ft))
    (hm₀ : ∀ n (u : ℝ≥0),ε≤u→Measurable[𝓕 u]
      ({ω|u≤onEvS (E n) ε (S n) ω}.indicator fun ω=>onEv (E n) F ω u (driftDriver σ B D ω u)))
    (hm₁ : ∀ n (u : ℝ≥0),ε≤u→Measurable[𝓕 u]
      ({ω|u≤onEvS (E n) ε (S n) ω}.indicator fun ω=>onEv (E n) Fx ω u (driftDriver σ B D ω u)))
    (hm₂ : ∀ n (u : ℝ≥0),ε≤u→Measurable[𝓕 u]
      ({ω|u≤onEvS (E n) ε (S n) ω}.indicator fun ω=>onEv (E n) Fxx ω u (driftDriver σ B D ω u)))
    (hmG : ∀ n (u : ℝ≥0),ε≤u→Measurable[𝓕 u]
      ({ω|u≤onEvS (E n) ε (S n) ω}.indicator fun ω=>
        seedDriftGenerator (onEv (E n) Fx) (onEv (E n) Fxx) (onEv (E n) Ft)
          (onEvB (E n) b) σ B D ω u))
    {C : ℝ} (hC : 0≤C)
    (hm : ∀ u : ℝ≥0,Measurable[𝓕 u] ({ω|u≤T ω}.indicator fun ω=>σ*Fx ω u (driftDriver σ B D ω u)))
    (hc : ∀ ω,ContinuousOn (fun u : ℝ≥0=>σ*Fx ω u (driftDriver σ B D ω u)) (Ioc 0 (T ω)))
    (hb : ∀ u ω,0<u→u≤T ω→|σ*Fx ω u (driftDriver σ B D ω u)|≤C) :
    let v := positiveStopped (fun u ω=>σ*Fx ω u (driftDriver σ B D ω u)) T
    let A ω u := F ω u (driftDriver σ B D ω u)
    let g := seedDriftGenerator Fx Fxx Ft b σ B D
    (fun ω=>A ω (min t (T ω))-A ω (min ε (T ω))-
      ∫ u in (min ε (T ω):ℝ≥0)..(min t (T ω):ℝ≥0),g ω u)=ᵐ[P]
      fun ω=>stochIntegral P 𝓕 B v t ω-stochIntegral P 𝓕 B v ε ω := by
  intro v A g
  have hpre := isFilteredPreBrownian_of_isFilteredBrownianReal hB
  haveI : IsProbabilityMeasure P := hB.isProbabilityMeasure'
  let EStop n := onEvS (E n) ε (S n)
  let X n := onEv (E n) Fx
  let wk n := seedEndCoef ε (Ito.stopCoef (seedRestartDeriv 1 (X n) σ B D ε)
    (shiftBM B ε) (fun ω=>EStop n ω-ε))
  let fk n ω := onEv (E n) F ω (min t (EStop n ω)) (driftDriver σ B D ω (min t (EStop n ω)))-
    onEv (E n) F ω ε (driftDriver σ B D ω ε)-
    ∫ u in (ε:ℝ)..(min t (EStop n ω):ℝ≥0),
      seedDriftGenerator (X n) (onEv (E n) Fxx) (onEv (E n) Ft) (onEvB (E n) b) σ B D ω u
  let w := seedEndWindow ε (seedFin2Endpoint T v)
  have hf n := (hF n).seed_original_coef_facts (P:=P) hBc hσ (hρ n) (hS n) (hm₁ n)
  choose Ck hCk hbk using fun n=>(hf n).2.2
  have hIto n : fk n=ᵐ[P] fun ω=>stochIntegral P 𝓕 B (wk n) t ω-stochIntegral P 𝓕 B (wk n) 0 ω :=
    (hF n).seed_original_fieldIto hB hBc hσ (hρ n) (hS n) (hm₀ n) (hm₁ n) (hm₂ n) (hmG n) hεt
  have hp := isStronglyPredictable_positiveStopped 𝓕 hm hc
  have hrv : IsRiemannRegular P v := isRiemannRegular_positiveStopped P hc
  have hbv : ∀ u ω,|v u ω|≤C := by
    intro u ω; by_cases hu : 0<u ∧ u≤T ω
    · simpa [v,positiveStopped,hu] using hb u ω hu.1 hu.2
    · simpa [v,positiveStopped,hu] using hC
  have hw := seedEndWindow_adapted (seedFin2Endpoint_adapted hT hp.stronglyAdapted)
  have hrw := seedEndWindow_isRiemannRegular (seedFin2Endpoint_regular hrv)
  have hbw : ∀ u ω,|w u ω|≤C := by
    intro u ω; unfold w seedEndWindow; split_ifs
    · exact abs_seedFin2Endpoint_le hC hbv u ω
    · simpa using hC
  have hlim := seed_stochIntegral_sub_eq_of_eventual_band hpre hw hbw hrw
    (fun n=>(hf n).1) hbk (fun n=>(hf n).2.1) (ε:=0) (t:=t) bot_le hIto
    (f:=fun ω=>A ω (min t (T ω))-A ω (min ε (T ω))-
      ∫ u in (min ε (T ω):ℝ≥0)..(min t (T ω):ℝ≥0),g ω u) (by
    apply ae_of_all
    intro ω
    by_cases he : ε≤T ω
    · filter_upwards [hex ω he] with n hn
      have hle : ε≤S n ω := by rw [hn.2];exact he
      refine ⟨fun u _=>seed_band_coef_agreement (ℓx:=Fx) (σ:=σ) (B:=B) (D:=D)
        hn.1 hε hle hn.2 u,?_⟩
      simp only [fk,EStop,X,onEvS_of_mem hn.1,onEv_of_mem hn.1,onEvB_of_mem hn.1,hn.2,
        min_eq_left he,A,g]
    · apply Eventually.of_forall
      intro n
      have hn : ω∉E n := by
        intro h
        have hle := (hF n).le ω
        rw [onEvS_of_mem h] at hle
        exact he (hle.trans (hST n ω h))
      have hlt := lt_of_not_ge he
      refine ⟨?_,?_⟩
      · intro u _
        dsimp only [wk,X,EStop]
        rw [seed_restart_coef_eq _ _ _ _ _ _ _ (by rw [onEvS_of_notMem hn]),onEvS_of_notMem hn,onEv_of_notMem hn]
        by_cases hu : ε≤u
        · have hnT : ¬u≤T ω := not_le_of_gt (hlt.trans_le hu)
          simp [w,seedEndWindow,seedFin2Endpoint,v,positiveStopped,hu,hnT]
        · simp [w,seedEndWindow,hu]
      · simp [fk,EStop,X,onEvS_of_notMem hn,onEv_of_notMem hn,onEvB_of_notMem hn,
          min_eq_right hlt.le,min_eq_right (hlt.le.trans hεt)])
  have hwin := seed_stochIntegral_window hpre hBc (seedFin2Endpoint_adapted hT hp.stronglyAdapted)
    (abs_seedFin2Endpoint_le hC hbv) (seedFin2Endpoint_regular hrv) hεt
  have het := seed_stochIntegral_endpoint hpre hBc hT hp.stronglyAdapted hC hbv hrv t
  have hee := seed_stochIntegral_endpoint hpre hBc hT hp.stronglyAdapted hC hbv hrv ε
  have hz := seedStochIntegral_zero_ae hpre hw hbw hrw
  filter_upwards [hlim,hwin,het,hee,hz] with ω hl hw' ht' he' hz'
  change _ = stochIntegral P 𝓕 B w t ω-stochIntegral P 𝓕 B w 0 ω at hl
  rw [hz',sub_zero,hw',ht',he'] at hl
  exact hl

end IGBlueprint.Lib.N3_2
