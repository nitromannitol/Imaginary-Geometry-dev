import IGBlueprint.Lib.N3_2ImageBandIto
import InteractingSLE.Spec.ZhanGT4.DualSeedGlobalPassage
import InteractingSLE.Spec.ZhanGT4.DualSeedFinalCapacity

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 InteractingSLE.Girsanov

/-- The actual compensated mapped driver extends from positive
restart times to the seed entrance. Splicing the tilted Brownian
after the protected horizon makes its physical capacity change a
strictly increasing full Brownian clock. -/
theorem image_capacity_brownian {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0→Ω→ℝ}
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω,Continuous (B · ω))
    {σ : ℝ} (hσ : 0<σ) {T : Ω→ℝ≥0} (hT : IsStoppingTime 𝓕 fun ω=>(T ω:WithTop ℝ≥0))
    {A J g : Ω→ℝ→ℝ} (hAc : ∀ ω,ContinuousOn (A ω) (Icc 0 (T ω)))
    (hAm : ∀ t : ℝ≥0,Measurable[𝓕 t] ({ω|t≤T ω}.indicator fun ω=>A ω t))
    (hJc : ∀ ω,ContinuousOn (fun u : ℝ≥0=>J ω u) (Ioc 0 (T ω)))
    (hJm : ∀ t : ℝ≥0,Measurable[𝓕 t] ({ω|t≤T ω}.indicator fun ω=>J ω t))
    (hg : ∀ ω,IntervalIntegrable (g ω) volume 0 (T ω))
    (hgm : ∀ t : ℝ≥0,Measurable[𝓕 t] ({ω|t≤T ω}.indicator fun ω=>∫ u in (0:ℝ)..t,g ω u))
    {m M : ℝ} (hm : 0<m) (hM : 0≤M)
    (hJ : ∀ ω (u : ℝ≥0),0<u→u≤T ω→m≤J ω u ∧ J ω u≤M)
    (hpos : ∀ ε t : ℝ≥0,0<ε→ε≤t→
      (fun ω=>A ω (min t (T ω))-A ω (min ε (T ω))-
        ∫ u in (min ε (T ω):ℝ≥0)..(min t (T ω):ℝ≥0),g ω u)=ᵐ[P]
      fun ω=>stochIntegral P 𝓕 B (positiveStopped (fun u ω=>σ*J ω u) T) t ω-
        stochIntegral P 𝓕 B (positiveStopped (fun u ω=>σ*J ω u) T) ε ω) :
    let w := fun u ω=>1+positiveStopped (fun u ω=>J ω u-1) T u ω
    let Y := fun t ω=>(A ω (min t (T ω))-A ω 0-
      ∫ u in (0:ℝ)..(min t (T ω):ℝ≥0),g ω u)/σ+(B t ω-B (min t (T ω)) ω)
    ∃ 𝓗 : Filtration ℝ≥0 mΩ,
      IsFilteredBrownianReal 𝓗 (fun u ω=>Y (invClockT (seedQuadClock w) u ω) ω) P ∧
      ∀ ω,Continuous (fun u=>Y (invClockT (seedQuadClock w) u ω) ω) := by
  intro w Y
  haveI : IsProbabilityMeasure P := hB.isProbabilityMeasure'
  have hpre := isFilteredPreBrownian_of_isFilteredBrownianReal hB
  let v := positiveStopped (fun (u : ℝ≥0) ω=>J ω u) T
  let X := fun (t : ℝ≥0) ω=>A ω (min t (T ω))-∫ u in (0:ℝ)..(min t (T ω):ℝ≥0),g ω u
  have hgC (ω : Ω) : ContinuousOn (fun t : ℝ=>∫ u in (0:ℝ)..t,g ω u) (Icc 0 (T ω)) := by
    simpa only [uIcc_of_le (T ω).coe_nonneg] using
      intervalIntegral.continuousOn_primitive_interval' (hg ω) left_mem_uIcc
  have hXc (ω : Ω) : Continuous (X · ω) :=
    (continuous_stopped_of_continuousOn hAc ω).sub (continuous_stopped_of_continuousOn hgC ω)
  have hp := isStronglyPredictable_positiveStopped 𝓕 hJm hJc
  have hrv : IsRiemannRegular P v := isRiemannRegular_positiveStopped P hJc
  have hbv : ∀ u ω,|v u ω|≤M := by
    intro u ω
    by_cases hu : 0<u ∧ u≤T ω
    · have hh := hJ ω u hu.1 hu.2
      simpa [v,positiveStopped,hu,abs_of_pos (hm.trans_le hh.1)] using hh.2
    · simpa [v,positiveStopped,hu] using hM
  have hvm : ∀ u ω,positiveStopped (fun (u : ℝ≥0) ω=>σ*J ω u) T u ω=σ*v u ω := by
    intro u ω; unfold v positiveStopped; split_ifs <;> ring
  have hvfun : positiveStopped (fun (u : ℝ≥0) ω=>σ*J ω u) T=fun u ω=>σ*v u ω := by funext u ω;exact hvm u ω
  have hcont (ω : Ω) : ContinuousAt (X · ω) 0 := (hXc ω).continuousAt
  have hpos' (ε t : ℝ≥0) (he : 0<ε) (het : ε≤t) :
      (fun ω=>X t ω-X ε ω)=ᵐ[P] fun ω=>stochIntegral P 𝓕 B (fun u ω=>σ*v u ω) t ω-
        stochIntegral P 𝓕 B (fun u ω=>σ*v u ω) ε ω := by
    filter_upwards [hpos ε t he het] with ω hh
    rw [hvfun] at hh
    dsimp [X]
    have hi (u : ℝ≥0) : IntervalIntegrable (g ω) volume 0 (min u (T ω):ℝ≥0) :=
      (hg ω).mono_set (by rw [uIcc_of_le (T ω).coe_nonneg,uIcc_of_le (min u (T ω):ℝ≥0).coe_nonneg];
        exact Icc_subset_Icc_right (by exact_mod_cast min_le_right u (T ω)))
    have hab : IntervalIntegrable (g ω) volume (min ε (T ω):ℝ≥0) (min t (T ω):ℝ≥0) :=
      (hi ε).symm.trans (hi t)
    rw [←intervalIntegral.integral_add_adjacent_intervals (hi ε) hab] at *
    linarith only [hh]
  have hX t := seed_integral_from_positive_times hpre
    (fun u=>(hp.stronglyAdapted u).const_mul σ)
    (fun u ω=>by rw [abs_mul,abs_of_pos hσ];exact mul_le_mul_of_nonneg_left (hbv u ω) hσ.le)
    (hrv.mono fun ω hω=>hω.mono fun _ hu=>hu.const_mul σ) hcont hpos' t
  have hStopped t : (fun ω=>(X t ω-X 0 ω)/σ)=ᵐ[P] stochIntegral P 𝓕 B v t := by
    filter_upwards [hX t,seed_stochIntegral_const_mul hpre hp.stronglyAdapted hbv hrv σ t] with ω h₁ h₂
    rw [h₁,h₂];field_simp [hσ.ne']
  have hm1 (u : ℝ≥0) : Measurable[𝓕 u] ({ω|u≤T ω}.indicator fun ω=>(1:ℝ)) :=
    measurable_const.indicator (by simpa only [WithTop.coe_le_coe] using hT.measurableSet_ge u)
  have hp1 := isStronglyPredictable_positiveStopped 𝓕 hm1 (fun _=>continuousOn_const)
  have hb1 : ∀ u ω,|positiveStopped (fun _ _=> (1:ℝ)) T u ω|≤1 := by
    intro u ω;unfold positiveStopped;split_ifs <;> norm_num
  have hr1 := isRiemannRegular_positiveStopped P (X:=fun _ _=>(1:ℝ)) (S:=T) (fun _=>continuousOn_const)
  obtain ⟨ha,hba,hra⟩ := seed_one_sub_facts hp1.stronglyAdapted hb1 hr1
  have hsplit : w=fun u ω=>v u ω+(1-positiveStopped (fun _ _=>(1:ℝ)) T u ω) := by
    funext u ω;unfold w v positiveStopped;split_ifs <;> ring
  have hYI t : Y t=ᵐ[P] stochIntegral P 𝓕 B w t := by
    have hsum := seed_stochIntegral_add hpre hp.stronglyAdapted ha hbv hba hrv hra t
    rw [←hsplit] at hsum
    filter_upwards [hStopped t,hsum,seed_stochIntegral_after_horizon hpre hBc hT t] with ω hi hs hc
    have hX0 : X 0 ω=A ω 0 := by simp [X]
    rw [hX0] at hi
    dsimp [Y,X] at hi ⊢
    rw [hs,hc,hi]
  have hwm (u : ℝ≥0) : Measurable[𝓕 u] ({ω|u≤T ω}.indicator fun ω=>J ω u-1) := by
    apply ((hJm u).sub (hm1 u)).congr
    intro ω;by_cases h : u≤T ω <;> simp [h]
  have hwp' := isStronglyPredictable_positiveStopped 𝓕 hwm (fun ω=>(hJc ω).sub continuousOn_const)
  have hwp : IsStronglyPredictable 𝓕 w := by
    apply StronglyAdapted.isStronglyPredictable_of_leftContinuous
    · intro u;exact stronglyMeasurable_const.add (hwp'.stronglyAdapted u)
    · intro ω u;exact continuousWithinAt_const.add (continuousWithinAt_positiveStopped (fun ω=>(hJc ω).sub continuousOn_const) ω u)
  have hwr : IsRiemannRegular P w := (isRiemannRegular_positiveStopped P
    (X:=fun u ω=>J ω u-1) (S:=T) (fun ω=>(hJc ω).sub continuousOn_const)).mono
      fun ω hω=>hω.mono fun _ hh=>continuousWithinAt_const.add hh
  have hwB (u : ℝ≥0) (ω : Ω) : |w u ω|≤max M 1 := by
    by_cases hu : 0<u ∧ u≤T ω
    · have he : w u ω=J ω u := by simp [w,positiveStopped,hu];ring
      rw [he,abs_of_pos (hm.trans_le (hJ ω u hu.1 hu.2).1)]
      exact (hJ ω u hu.1 hu.2).2.trans (le_max_left _ _)
    · simp [w,positiveStopped,hu,le_max_right]
  have hwL (u : ℝ≥0) (ω : Ω) : min (m^2) 1≤w u ω^2 := by
    by_cases hu : 0<u ∧ u≤T ω
    · have he : w u ω=J ω u := by simp [w,positiveStopped,hu];ring
      rw [he];exact (min_le_left _ _).trans (pow_le_pow_left₀ hm.le (hJ ω u hu.1 hu.2).1 2)
    · simp [w,positiveStopped,hu,min_le_right]
  have hYc (ω : Ω) : Continuous (Y · ω) := by
    exact (((hXc ω).sub continuous_const).div_const σ).add
      ((hBc ω).sub ((hBc ω).comp (continuous_id.min continuous_const)))
  have hYm (t : ℝ≥0) : Measurable[𝓕 t] (Y t) := by
    have h₀ := measurable_stopped_of_indicator hT hAm hAc t
    have h₁ := measurable_stopped_of_indicator hT hgm hgC t
    have h₂ : Measurable[𝓕 t] (fun ω=>A ω 0) := by
      have h := hAm 0
      simpa using h.mono (𝓕.le 0 t bot_le) le_rfl
    have h₃ := measurable_stopped_of_indicator hT
      (X:=fun ω u=>B u.toNNReal ω) (fun u=>by
        exact ((hB.stronglyAdapted u).measurable.indicator (by simpa only [WithTop.coe_le_coe] using hT.measurableSet_ge u)))
      (fun ω=>((hBc ω).comp Real.continuous_toNNReal).continuousOn) t
    simpa [Y,sub_sub] using (((h₀.sub h₂).sub h₁).div_const σ).add ((hB.stronglyAdapted t).measurable.sub h₃)
  exact exists_seed_capacity_brownian_of_integral hB hwp.isStronglyProgressive hwB
    (lt_min (by positivity) zero_lt_one) hwL hwr hYc hYm (fun ω=>by simp [Y]) hYI

end IGBlueprint.Lib.N3_2
