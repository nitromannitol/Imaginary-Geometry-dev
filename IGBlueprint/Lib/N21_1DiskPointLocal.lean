import IGBlueprint.Lib.N21_1DiskPointStop
import IGBlueprint.Lib.N21_1DiskPointIntegrand
import IGBlueprint.Lib.N21_1DiskCoordPastEarlier
import IGBlueprint.Lib.N21_1DiskLocalBrackets
import IGBlueprint.Lib.N21_1DiskBracketIntegral
import IGBlueprint.Lib.N21_1DiskPointInitial

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Ito
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.RadSew

/-- The protected clock is zero on the null exceptional set. -/
def diskPointClock {Ω : Type} (G : Set Ω) (a : CircleWord) (q b : ℝ) (X : Ω → Radial)
    (B : ℝ≥0 → Ω → ℝ) (z : ℂ) (ρ n : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  if ω∈G then diskPointStop a q b (X ω) (B · ω) z ρ n T else 0

/-- On a full good event, the actual protected point mean difference is
the probability limit of the stopped point stochastic integrals. -/
theorem diskPoint_local_limit {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω,Continuous (B · ω))
    (hB0 : ∀ ω,B 0 ω=0)
    (hnull : ∀ t (N : Set Ω),MeasurableSet N → P N=0 → MeasurableSet[F t] N)
    {X : Ω → Radial} (hX : Measurable X) (had : Adapted F (fun t ω => (X ω).past t))
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    {q b C : ℝ} (hq : 0<q) (a : CircleWord) {G : Set Ω} (hG : MeasurableSet[F 0] G)
    (hSol : ∀ ω ∈ G,(X ω).solves q (b/Real.sqrt q) a (B · ω))
    {z : ℂ} (hz : z∈D) {ρ n : ℝ} (hρ : ρ<1) (hzn : ‖z‖≤ρ) (hn : 0≤n) (T : ℝ≥0) :
    let σ := diskPointClock G a q b X B z ρ n T
    TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (σ ω:ℝ≥0∞))) (diskPointIntegrand X σ z)) atTop
      (fun ω => if ω∈G then (X ω).survivorMean a q b C (σ ω) z-a.harmonic q C z else 0) := by
  letI : IsProbabilityMeasure P := hB.isProbabilityMeasure'
  let σ₀ (ω : Ω) := diskPointStop a q b (X ω) (B · ω) z ρ n T
  let σ := diskPointClock G a q b X B z ρ n T
  have hσ₀ := isStoppingTime_diskPointStop had hB.2.1 hc a q b z ρ n T
  have hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)) := by
    intro t
    have he : {ω | (σ ω:WithTop ℝ≥0)≤t}=Gᶜ∪(G∩{ω | (σ₀ ω:WithTop ℝ≥0)≤t}) := by
      ext ω
      by_cases h : ω∈G
      · simp [σ,diskPointClock,σ₀,h]
      · simp [σ,diskPointClock,σ₀,h]
        change ((0:ℝ≥0):WithTop ℝ≥0)≤(t:WithTop ℝ≥0)
        exact_mod_cast (zero_le : (0:ℝ≥0)≤t)
    rw [he]
    have hGt := F.mono (zero_le (a := t)) G hG
    exact hGt.compl.union (hGt.inter (hσ₀ t))
  have hσT (ω : Ω) : σ ω≤T := by
    by_cases h : ω∈G
    · simpa [σ,diskPointClock,h,diskPointStop] using diskDyadStop_le T (diskPointBad a q b (X ω) (B · ω) z ρ n)
    · simp [σ,diskPointClock,h]
  have hSafe (ω : Ω) : (σ ω:ℝ≥0∞)≤(X ω).life ∧ z∈(X ω).dom (σ ω) ∧ ‖(X ω).g (σ ω) z‖≤ρ := by
    by_cases h : ω∈G
    · simpa [σ,diskPointClock,h] using diskPointStop_survives (q := q) (b := b) (n := n) a (X ω) (B · ω) (hc ω).1 hz hρ hzn T
    · have hz0 := radialDomain_of_bounded_before (T := 0) (hc ω).1 hz (ρ := 0) (by norm_num) (fun s h => (not_lt_of_ge zero_le h).elim)
      have hg := radial_image_eq_integral (hc ω).1 hz0
      simp only [NNReal.coe_zero,intervalIntegral.integral_same,add_zero] at hg
      have hz0' : z∈(X ω).dom 0 := hz0
      simp only [σ,diskPointClock,h,if_false,ENNReal.coe_zero,zero_le,hz0',hg,hzn,and_self]
  have hSafeAll (ω : Ω) (t : ℝ≥0) (ht : t≤σ ω) : z∈(X ω).dom t ∧ ‖(X ω).g t z‖≤ρ := by
    have hz' := radial_dom_subset_before ht (hSafe ω).2.1
    obtain ⟨y,hy⟩ := (hSafe ω).2.1
    have he : (X ω).g t z=y t := by
      change radialMap (X ω).W t z=y (t:ℝ)
      have hh := IGBlueprint.Lib.N21_3.radialMap_toNNReal hy (u := (t:ℝ)) ⟨t.2,by exact_mod_cast ht⟩
      simpa only [Real.toNNReal_coe] using hh
    refine ⟨hz',?_⟩
    rw [he]
    exact (IGBlueprint.Lib.N21_3.norm_diskSol_le hy ⟨t.2,by exact_mod_cast ht⟩).trans (radialMap_eq hy ▸ (hSafe ω).2.2)
  let init := diskInitialCoord a z
  let Λ (t : ℝ≥0) (ω : Ω) := if ω∈G then diskCoordAt a q (X ω) (B · ω) z t else init
  let lam (u : ℝ) (ω : Ω) := if ω∈G then diskCoordDensity a q b (X ω) z u else 0
  have hInit (ω : Ω) : Λ 0 ω=init := by
    by_cases h : ω∈G
    · exact (if_pos h).trans (diskCoordAt_zero (hSol ω h) hz)
    · exact if_neg h
  have hVar (ω : Ω) : ∫ u in (0:ℝ)..σ ω,‖lam u ω‖≤n := by
    by_cases h : ω∈G
    · simpa [σ,diskPointClock,lam,h] using diskPointStop_variation hq (hSol ω h) hz hρ hzn hn T
    · simp [σ,diskPointClock,lam,h,hn]
  have hAC (ω : Ω) (t : ℝ≥0) (ht : t≤σ ω) :
      IntervalIntegrable (lam · ω) volume 0 t ∧ Λ t ω=Λ 0 ω+∫ u in (0:ℝ)..t,lam u ω := by
    by_cases h : ω∈G
    · simpa [lam,Λ,h] using diskCoordAt_eq_integral hq (hSol ω h) ((ENNReal.coe_le_coe.2 ht).trans (hSafe ω).1) (hSafeAll ω t ht).1
    · simp [lam,Λ,h]
  have hVR (ω : Ω) (t : ℝ≥0) (ht : t≤σ ω) : ‖Λ t ω‖≤‖init‖+n := by
    rw [(hAC ω t ht).2,hInit]
    apply (norm_add_le _ _).trans
    apply add_le_add le_rfl
    apply (intervalIntegral.norm_integral_le_integral_norm t.2).trans
    apply le_trans _ (hVar ω)
    exact intervalIntegral.integral_mono_interval le_rfl t.2 (by exact_mod_cast ht)
      (ae_of_all _ fun _ => norm_nonneg _) ((hAC ω (σ ω) le_rfl).1.norm)
  have hBR (ω : Ω) (t : ℝ≥0) (ht : t≤σ ω) : |B t ω|≤n := by
    by_cases h : ω∈G
    · exact diskPointStop_brownian a q b (X ω) (B · ω) (hBc ω) (z := z) (ρ := ρ) (n := n) (by simp [hB0,hn]) T t
        (by simpa [σ,diskPointClock,h] using ht)
    · have ht0 : t=0 := le_zero_iff.1 (by simpa [σ,diskPointClock,h] using ht)
      simp [ht0,hB0,hn]
  let U : Set (DiskCoord a × ℝ) := {p | ‖diskCoordZ p‖<1}
  let K : Set (DiskCoord a × ℝ) := closedBall 0 (‖init‖+n)∩{p | ‖diskCoordZ p‖≤ρ}
  have hcZ : Continuous (diskCoordZ (a := a)) := by unfold diskCoordZ;fun_prop
  have hU : IsOpen U := isOpen_lt hcZ.norm continuous_const
  have hK : IsCompact K := (isCompact_closedBall (0 : DiskCoord a × ℝ) (‖init‖+n)).inter_right (isClosed_le hcZ.norm continuous_const)
  have hKU : K⊆U := fun p hp => hp.2.trans_lt hρ
  have hState (ω : Ω) (t : ℝ≥0) (ht : t≤σ ω) : (Λ t ω,B t ω)∈K := by
    refine ⟨?_,?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
      exact max_le (hVR ω t ht) ((hBR ω t ht).trans (by simp))
    · by_cases h : ω∈G
      · simp only [Λ,if_pos h]
        exact (hSafeAll ω t ht).2
      · simpa [Λ,h,init,diskInitialCoord,diskCoordZ] using hzn
  have hΛm (t : ℝ≥0) : Measurable[F t] fun ω => Λ (min t (σ ω)) ω := by
    have hp := adapted_encodePast had t
    have hmin : Measurable[F t] (fun ω => min t (σ ω)) := by
      refine measurable_of_Iic (mδ := F t) fun x => ?_
      by_cases hx : t≤x
      · have he : (fun ω => min t (σ ω)) ⁻¹' Iic x=univ := by
          ext ω; simp only [mem_preimage,mem_Iic,mem_univ,iff_true]; exact (min_le_left _ _).trans hx
        rw [he]
        exact @MeasurableSet.univ _ (F t)
      · have he : (fun ω => min t (σ ω)) ⁻¹' Iic x={ω | (σ ω:WithTop ℝ≥0)≤x} := by
          ext ω
          simp only [mem_preimage,mem_Iic,min_le_iff,mem_setOf_eq,WithTop.coe_le_coe]
          exact ⟨fun h => h.resolve_left hx,Or.inr⟩
        rw [he]
        exact F.mono (le_of_not_ge hx) _ (hσ x)
    have hBstop := ((hB.2.1.stronglyAdapted.isStronglyProgressive_of_continuous hBc).stronglyAdapted_stoppedProcess hσ t).measurable
    letI : MeasurableSpace Ω := F t
    let Kread (ω : Ω) := if ω∈G then diskCoordRead a q z ((encodePast (X ω) t,min t (σ ω)),B (min t (σ ω)) ω) else init
    have hKread : Measurable Kread := Measurable.ite (F.mono (zero_le (a := t)) _ hG)
      ((measurable_diskCoordRead a q z).comp ((hp.prodMk hmin).prodMk hBstop)) measurable_const
    have he : (fun ω => Λ (min t (σ ω)) ω)=Kread := by
      funext ω
      by_cases h : ω∈G
      · simp only [Λ,Kread,if_pos h]
        exact (diskCoordRead_past_of_le a q (hc ω) (B · ω) z (min_le_left _ _) (hSafeAll ω _ (min_le_right _ _)).1).symm
      · simp [Λ,Kread,h]
    rwa [he]
  let C' := C-a.harmonic q C z
  let Φ := diskObservable a q b C'
  have hΦ : ContDiffOn ℝ 3 Φ U := fun p hp => (diskObservable_contDiffAt a q b C' hp).contDiffWithinAt
  have hGen (ω : Ω) : ∀ᵐ u ∂volume.restrict (Icc 0 (σ ω:ℝ)),itoGen Φ (Λ u.toNNReal ω,B u.toNNReal ω) (lam u ω)=0 := by
    by_cases h : ω∈G
    · simpa only [Φ,Λ,lam,if_pos h] using ae_diskObservable_itoGen_zero (C := C') hq (hSol ω h) (hSafe ω).1 (hSafe ω).2.1
    · have he : σ ω=0 := if_neg h
      rw [he]
      simp
  obtain ⟨hM,hM2,hCross⟩ := localObservable_brackets hB hBc hU hΦ hK hKU hσ hΛm
    (fun ω => (hAC ω _ le_rfl).1) (fun ω t ht => (hAC ω t ht).2) hVar hState hGen
  let M (t : ℝ≥0) (ω : Ω) := Φ (Λ (min t (σ ω)) ω,B (min t (σ ω)) ω)
  let Y := stoppedProcess B (fun ω => (σ ω:ℝ≥0∞))
  let g := diskPointIntegrand X σ z
  let θ (u : ℝ) (ω : Ω) := partialSnd Φ (Λ u.toNNReal ω,B u.toNNReal ω)
  have hθ (ω : Ω) {u : ℝ} (h0 : 0<u) (hu : u<(σ ω:ℝ)) : θ u ω=g ω u := by
    have h : ω∈G := by by_contra h; have h0' : σ ω=0 := if_neg h;rw [h0'] at hu;exact (not_lt_of_ge h0.le) hu
    have hz' := (hSafeAll ω u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.le)).1
    have hp : ‖diskCoordZ (diskCoordAt a q (X ω) (B · ω) z u.toNNReal,B u.toNNReal ω)‖<1 := mem_ball_zero_iff.1 (radialMap_mem hz')
    simp only [θ,Φ,Λ,if_pos h,diskObservable_partialSnd a hq b C' hp,diskCoordW_at,diskCoordZ_at]
    rw [show g ω u= -((X ω).poisson u.toNNReal z) from diskPointIntegrand_eq z hc ⟨h0,hu⟩ hz']
    unfold Radial.poisson
    rw [if_pos hz']
  -- Align the bracket integrals with the already verified predictable-sum interface.
  have hD (ω : Ω) (t : ℝ≥0) (f : ℝ → ℝ) : driftT (fun ω u => f (g ω u)) (fun ω => (σ ω:ℝ≥0∞)) t ω=
      ∫ u in (0:ℝ)..(min t (σ ω):ℝ≥0),f (θ u ω) := by
    unfold driftT
    rw [intervalIntegral.integral_of_le (min t (σ ω)).coe_nonneg,integral_Ioc_eq_integral_Ioo]
    have he : Ioc (0:ℝ) (t:ℝ)∩below (fun ω => (σ ω:ℝ≥0∞)) ω =ᵐ[volume] Ioo 0 (min t (σ ω):ℝ≥0) := by
      calc _ =ᵐ[volume] Ioo 0 (t:ℝ)∩below (fun ω => (σ ω:ℝ≥0∞)) ω := Ioo_ae_eq_Ioc.symm.inter EventuallyEq.rfl
        _ = _ := by
          ext u
          simp only [below,mem_inter_iff,mem_Ioo,mem_setOf_eq,NNReal.coe_min,lt_min_iff]
          by_cases h : 0<u
          · rw [ENNReal.ofReal_lt_iff_lt_toReal h.le ENNReal.coe_ne_top,ENNReal.coe_toReal]
            tauto
          · simp [h]
    rw [setIntegral_congr_set he]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    exact congrArg f (hθ ω hu.1 (hu.2.trans_le (by exact_mod_cast min_le_right t (σ ω)))).symm
  have hM2' : Martingale (fun t ω => M t ω^2-driftT (fun ω u => g ω u^2) (fun ω => (σ ω:ℝ≥0∞)) t ω) F P := by
    have he (t : ℝ≥0) (ω : Ω) : driftT (fun ω u => g ω u^2) (fun ω => (σ ω:ℝ≥0∞)) t ω=∫ u in (0:ℝ)..(min t (σ ω):ℝ≥0),θ u ω^2 := hD ω t (fun x => x^2)
    simp only [he]
    exact hM2
  have hCross' : Martingale (fun t ω => M t ω*Y t ω-driftT g (fun ω => (σ ω:ℝ≥0∞)) t ω) F P := by
    have he (ω : Ω) (t : ℝ≥0) : driftT g (fun ω => (σ ω:ℝ≥0∞)) t ω=∫ u in (0:ℝ)..(min t (σ ω):ℝ≥0),θ u ω := hD ω t id
    simp only [he]
    exact hCross
  have hY : IsSqMart F P Y (clockA (fun ω => (σ ω:ℝ≥0∞))) := by
    have hh := isSqMart_stoppedNoise hB hnull (G := univ) MeasurableSet.univ (by simp) (fun ω _ => hBc ω) hσ
    have he : WholeField.noiseOn B univ=B := by funext t ω; simp [WholeField.noiseOn]
    rw [he] at hh
    exact hh
  have hσm : Measurable (fun ω => (σ ω:ℝ≥0∞)) := hσ.measurable'
  have hg := isIntegrand_diskPoint hX had hc hσ hσT hρ ((norm_nonneg z).trans hzn) z hSafeAll
  have hMb : ∃ C₀,∀ p∈K,|Φ p|≤C₀ := by
    obtain ⟨C₀,hC₀⟩ := (hK.image_of_continuousOn ((hΦ.continuousOn).mono hKU)).bddAbove
    obtain ⟨D₀,hD₀⟩ := (hK.image_of_continuousOn ((hΦ.continuousOn).mono hKU)).bddBelow
    refine ⟨max |C₀| |D₀|,fun p hp => ?_⟩
    have hC := hC₀ (mem_image_of_mem Φ hp)
    have hD := hD₀ (mem_image_of_mem Φ hp)
    exact abs_le.2 ⟨(neg_le_neg (le_max_right |C₀| |D₀|)).trans ((neg_abs_le D₀).trans hD),hC.trans ((le_abs_self C₀).trans (le_max_left _ _))⟩
  obtain ⟨C₀,hC₀⟩ := hMb
  have hM0 (ω : Ω) : M 0 ω=0 := by
    change Φ (Λ (min 0 (σ ω)) ω,B (min 0 (σ ω)) ω)=0
    rw [zero_min,hInit,hB0]
    exact diskObservable_initial_centered a q b C z
  have hMN (t : ℝ≥0) (ht : T≤t) : M t=ᵐ[P] M T := ae_of_all _ fun ω => by
    simp only [M,min_eq_right (hσT ω),min_eq_right ((hσT ω).trans ht)]
  have hLimit := boundedMartingale_predSum_limit hσm (N := T) (fun ω => ENNReal.coe_le_coe.2 (hσT ω)) hY hg hM
    (fun t ω => hC₀ _ (hState ω _ (min_le_right _ _))) hM0 hMN hM2' hCross'
  apply hLimit.congr_right
  exact ae_of_all _ fun ω => by
    change M T ω=_
    simp only [M,min_eq_right (hσT ω)]
    by_cases h : ω∈G
    · rw [if_pos h]
      simp only [Φ,Λ,if_pos h,diskObservable_at]
      rw [radial_survivorMean_complex,radial_survivorMean_complex]
      dsimp [C']
      ring
    · rw [if_neg h]
      have he : σ ω=0 := if_neg h
      rw [he,hInit,hB0]
      exact diskObservable_initial_centered a q b C z

end IGBlueprint.Lib.N21_1Pair
