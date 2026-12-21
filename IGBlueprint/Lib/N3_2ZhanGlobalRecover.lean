import IGBlueprint.Lib.N3_2ZhanGapLaunch
import IGBlueprint.Lib.N3_2ZhanMeasurable
import InteractingSLE.Spec.ZhanGT4.A1AsmG0

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE

/-- In the global two-gap record the two inverse gaps and the
intermediate drift itself are integrable even at a zero-seed entrance:
all are dominated by the nonnegative first-gap drift. -/
theorem IntermediateGapOn.integrable_forces {k ρ T : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hT : 0≤T)
    {B X D : ℝ → ℝ} (h : IntermediateGapOn k ρ T B X D) :
    IntervalIntegrable (fun s=>2/X s) volume 0 T ∧
    IntervalIntegrable (fun s=>2/(X s+D s)) volume 0 T ∧
    IntervalIntegrable (fun s=>intermediateJ k ρ (X s) (X s+D s)) volume 0 T := by
  let J := fun s=>intermediateJ k ρ (X s) (X s+D s)
  let F := fun s=>2/X s-J s
  have hXm : MeasurableOn X (Ioc 0 T) := (h.contX.mono Ioc_subset_Icc_self).measurableOn measurableSet_Ioc
  have hDm : MeasurableOn D (Ioc 0 T) := (h.contD.mono Ioc_subset_Icc_self).measurableOn measurableSet_Ioc
  have hJm : MeasurableOn J (Ioc 0 T) := (measurable_intermediateJ k ρ).comp_measurableOn (hXm.prodMk (hXm.add hDm))
  have hFm : IntegrableOn F (Ioc 0 T) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 h.intX
  have hdom (s : ℝ) (hs : s∈Ioc (0:ℝ) T) : |2/X s|≤‖F s‖ ∧ |2/(X s+D s)|≤‖F s‖ ∧ |J s|≤‖F s‖ := by
    have hx := h.strictX s hs
    have hd := h.posD s (Ioc_subset_Icc_self hs)
    have hJ := intermediateJ_nonpos hk hk4 hρ hx (by linarith)
    have hy := add_pos hx hd
    have hf : 0≤F s := by dsimp [F,J]; linarith [div_nonneg (by norm_num : (0:ℝ)≤2) hx.le]
    have hle := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) hx (by linarith)
    simp only [Real.norm_eq_abs,abs_of_nonneg hf,abs_of_nonneg (div_nonneg (by norm_num : (0:ℝ)≤2) hx.le),
      abs_of_nonneg (div_nonneg (by norm_num : (0:ℝ)≤2) hy.le)]
    rw [abs_of_nonpos hJ]
    change 2/X s≤2/X s-J s ∧ 2/(X s+D s)≤2/X s-J s ∧ -J s≤2/X s-J s
    exact ⟨by linarith,by linarith,by linarith [div_nonneg (by norm_num : (0:ℝ)≤2) hx.le]⟩
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
    exact hFm.mono ((measurableOn_const.div hXm).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs=>by simpa using (hdom s hs).1)
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
    exact hFm.mono ((measurableOn_const.div (hXm.add hDm)).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs=>by simpa using (hdom s hs).2.1)
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
    exact hFm.mono (hJm.aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs=>by simpa using (hdom s hs).2.2)

/-- Recover the original driver and two material force positions from a
global zero-seed gap process, using adapted integrals after taking
continuous versions on the usual augmentation. -/
theorem exists_intermediate_global_zero_evolution {k ρ d : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (V : Fin 2 → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ),
      IsFilteredBrownianReal 𝓕 B Q ∧ (∀ t,Measurable[𝓕 t] (W t)) ∧ (∀ i t,Measurable[𝓕 t] (V i t)) ∧
      ∀ᵐ ω ∂Q,Continuous (W · ω) ∧ (∀ i,Continuous (V i · ω)) ∧ W 0 ω=0 ∧ V 0 0 ω=0 ∧ V 1 0 ω=d ∧
        (∀ t,0<t → W t ω<V 0 t ω ∧ V 0 t ω<V 1 t ω) ∧
        (∀ i t,IntervalIntegrable (fun s : ℝ=>(V i s.toNNReal ω-W s.toNNReal ω)⁻¹) volume 0 t) ∧
        (∀ t,W t ω=Real.sqrt k*B t ω+∫ s in (0:ℝ)..t,
          intermediateJ k ρ (V 0 s.toNNReal ω-W s.toNNReal ω) (V 1 s.toNNReal ω-W s.toNNReal ω)) ∧
        (∀ i t,V i t ω=V i 0 ω+∫ s in (0:ℝ)..t,2/(V i s.toNNReal ω-W s.toNNReal ω)) := by
  classical
  obtain ⟨Ω,mΩ,Q,hQ,𝓕,B,X,D,hB,hBc,hB0,hXm,hDm,hG⟩ := exists_intermediate_global_zero_gaps hk hk4 hρ hd
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure Q := hQ
  let F := usualAugmentation 𝓕 Q
  let N := {ω : Ω | ¬(X 0 ω=0 ∧ D 0 ω=d ∧ ∀ T : ℝ≥0,
    IntermediateGapOn k ρ T (fun t=>B t.toNNReal ω) (fun t=>X t.toNNReal ω) (fun t=>D t.toNNReal ω))}
  let M := toMeasurable Q N
  have hN : Q N=0 := measure_eq_zero_iff_ae_notMem.mpr (hG.mono fun ω hω=>by simp [N,hω])
  have hMm : MeasurableSet M := measurableSet_toMeasurable Q N
  have hM : Q M=0 := (measure_toMeasurable _ _).trans hN
  have hM' : ∀ᵐ ω ∂Q,ω∉M := measure_eq_zero_iff_ae_notMem.mp hM
  let Xc (t : ℝ≥0) (ω : Ω) := if ω∈M then (t:ℝ) else X t ω
  let Dc (t : ℝ≥0) (ω : Ω) := if ω∈M then d else D t ω
  have hXcm (t : ℝ≥0) : Measurable[F t] (Xc t) :=
    Measurable.ite (Ito.measurableSet_usualAugmentation_of_null hMm hM t) measurable_const
      ((hXm t).mono (Ito.le_usualAugmentation 𝓕 Q t) le_rfl)
  have hDcm (t : ℝ≥0) : Measurable[F t] (Dc t) :=
    Measurable.ite (Ito.measurableSet_usualAugmentation_of_null hMm hM t) measurable_const
      ((hDm t).mono (Ito.le_usualAugmentation 𝓕 Q t) le_rfl)
  have hgood (ω : Ω) (hω : ω∉M) : X 0 ω=0 ∧ D 0 ω=d ∧ ∀ T : ℝ≥0,
      IntermediateGapOn k ρ T (fun t=>B t.toNNReal ω) (fun t=>X t.toNNReal ω) (fun t=>D t.toNNReal ω) :=
    not_not.mp (fun h=>hω (subset_toMeasurable Q N h))
  have hXc (ω : Ω) : Continuous (Xc · ω) := by
    by_cases hω : ω∈M
    · simp [Xc,hω,NNReal.continuous_coe]
    · have H := (hgood ω hω).2.2
      apply continuous_iff_continuousAt.2
      intro t
      have hc : ContinuousOn (X · ω) (Iic (t+1)) := by
        apply ((H (t+1)).contX.comp NNReal.continuous_coe.continuousOn
          (fun u hu=>⟨u.2,by exact_mod_cast hu⟩)).congr
        intro u hu
        simp
      simpa [Xc,hω] using hc.continuousAt (Iic_mem_nhds (lt_add_one t))
  have hDc (ω : Ω) : Continuous (Dc · ω) := by
    by_cases hω : ω∈M
    · simp [Dc,hω,continuous_const]
    · have H := (hgood ω hω).2.2
      apply continuous_iff_continuousAt.2
      intro t
      have hc : ContinuousOn (D · ω) (Iic (t+1)) := by
        apply ((H (t+1)).contD.comp NNReal.continuous_coe.continuousOn
          (fun u hu=>⟨u.2,by exact_mod_cast hu⟩)).congr
        intro u hu
        simp
      simpa [Dc,hω] using hc.continuousAt (Iic_mem_nhds (lt_add_one t))
  have hXp : IsStronglyProgressive F Xc :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t=>(hXcm t).stronglyMeasurable) hXc
  have hDp : IsStronglyProgressive F Dc :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t=>(hDcm t).stronglyMeasurable) hDc
  let v₀ (t : ℝ≥0) (ω : Ω) := ∫ s in (0:ℝ)..t,2/Xc s.toNNReal ω
  let v₁ (t : ℝ≥0) (ω : Ω) := d+∫ s in (0:ℝ)..t,2/(Xc s.toNNReal ω+Dc s.toNNReal ω)
  let W (t : ℝ≥0) (ω : Ω) := v₀ t ω-Xc t ω
  let V : Fin 2 → ℝ≥0 → Ω → ℝ := ![v₀,v₁]
  have hv₀ (t : ℝ≥0) : Measurable[F t] (v₀ t) :=
    ZhanGT4.A1Asm.measurable_integral_of_progressive (fun s=>(measurable_const.div (hXp s).measurable).stronglyMeasurable) t
  have hv₁ (t : ℝ≥0) : Measurable[F t] (v₁ t) := measurable_const.add
    (ZhanGT4.A1Asm.measurable_integral_of_progressive
      (fun s=>(measurable_const.div ((hXp s).measurable.add (hDp s).measurable)).stronglyMeasurable) t)
  refine ⟨Ω,mΩ,Q,hQ,F,W,V,B,Ito.isFilteredBrownianReal_usualAugmentation hB,
    fun t=>(hv₀ t).sub (hXcm t),fun i t=>by fin_cases i <;> exact hv₀ t <|> exact hv₁ t,?_⟩
  filter_upwards [hM'] with ω hω
  obtain ⟨hX0,hD0,H⟩ := hgood ω hω
  have heX (t : ℝ≥0) : Xc t ω=X t ω := if_neg hω
  have heD (t : ℝ≥0) : Dc t ω=D t ω := if_neg hω
  have hI (T : ℝ≥0) := (H T).integrable_forces hk hk4 hρ T.2
  have hV0c : Continuous (v₀ · ω) := by
    apply continuous_iff_continuousAt.2
    intro t
    have hh := continuousOn_primitive_interval' (hI (t+1)).1 (by rw [uIcc_of_le (t+1).2]; exact ⟨le_rfl,(t+1).2⟩)
    have hmap : MapsTo (fun s : ℝ≥0=>(s:ℝ)) (Iic (t+1)) (uIcc (0:ℝ) (t+1)) := by
      rw [uIcc_of_le (t+1).2]
      exact fun s hs=>⟨s.2,by exact_mod_cast hs⟩
    have hc := hh.comp NNReal.continuous_coe.continuousOn hmap
    exact (hc.congr (fun s hs=>by simp [v₀,heX])).continuousAt (Iic_mem_nhds (lt_add_one t))
  have hV1c : Continuous (v₁ · ω) := by
    apply continuous_iff_continuousAt.2
    intro t
    have hh := continuousOn_primitive_interval' (hI (t+1)).2.1 (by rw [uIcc_of_le (t+1).2]; exact ⟨le_rfl,(t+1).2⟩)
    have hmap : MapsTo (fun s : ℝ≥0=>(s:ℝ)) (Iic (t+1)) (uIcc (0:ℝ) (t+1)) := by
      rw [uIcc_of_le (t+1).2]
      exact fun s hs=>⟨s.2,by exact_mod_cast hs⟩
    have hc := continuousOn_const.add (hh.comp NNReal.continuous_coe.continuousOn hmap)
    exact (hc.congr (fun s hs=>by simp [v₁,heX,heD])).continuousAt (Iic_mem_nhds (lt_add_one t))
  have hgap (t : ℝ≥0) : v₁ t ω-v₀ t ω=D t ω := by
    have h := (H t).eqD t ⟨t.2,le_rfl⟩
    have hI' := intervalIntegral.integral_sub (hI t).2.1 (hI t).1
    have hE : (∫ s in (0:ℝ)..t,2/(X s.toNNReal ω+D s.toNNReal ω)-2/X s.toNNReal ω)=
        ∫ s in (0:ℝ)..t,-2*D s.toNNReal ω/(X s.toNNReal ω*(X s.toNNReal ω+D s.toNNReal ω)) := by
      apply intervalIntegral.integral_congr_ae
      refine ae_of_all _ fun s hs=>?_
      rw [uIoc_of_le t.2] at hs
      have hp := (H t).strictX s hs
      have hp' := (H t).posD s (Ioc_subset_Icc_self hs)
      field_simp [hp.ne',(add_pos hp hp').ne']
      ring
    simp only [Real.toNNReal_coe,Real.toNNReal_zero,hD0] at h
    rw [h,←hE,hI']
    simp only [v₁,v₀,heX,heD]
    ring
  have hgap0 (t : ℝ≥0) : V 0 t ω-W t ω=X t ω := by simp [V,W,heX]
  have hgap1 (t : ℝ≥0) : V 1 t ω-W t ω=X t ω+D t ω := by
    change v₁ t ω-(v₀ t ω-Xc t ω)=_
    rw [heX,←hgap t]
    ring
  refine ⟨hV0c.sub (hXc ω),fun i=>by fin_cases i <;> exact hV0c <|> exact hV1c,
    by simp [W,v₀,heX,hX0],by simp [V,v₀],by simp [V,v₁],?_,?_,?_,?_⟩
  · intro t ht
    have h0 : 0<X t ω := by simpa using (H t).strictX t ⟨by exact_mod_cast ht,le_rfl⟩
    exact ⟨sub_pos.mp ((hgap0 t).symm ▸ h0),
      sub_pos.mp (by change 0<v₁ t ω-v₀ t ω; rw [hgap]; simpa using (H t).posD t ⟨t.2,le_rfl⟩)⟩
  · intro i t
    fin_cases i
    · simp_rw [hgap0]
      exact ((hI t).1.const_mul (1/2:ℝ)).congr fun s _=>by ring
    · simp_rw [hgap1]
      exact ((hI t).2.1.const_mul (1/2:ℝ)).congr fun s _=>by ring
  · intro t
    simp_rw [hgap0,hgap1]
    have h := (H t).eqX t ⟨t.2,le_rfl⟩
    have hI' := intervalIntegral.integral_sub (hI t).1 (hI t).2.2
    simp only [Real.toNNReal_coe,Real.toNNReal_zero,hX0,zero_sub,hI'] at h
    change v₀ t ω-Xc t ω=_
    rw [heX,h]
    simp only [v₀,heX]
    ring
  · intro i t
    fin_cases i
    · simp [V,v₀,hgap0,heX]
    · simp [V,v₁,hgap1,heX,heD]

end IGBlueprint.Lib.N3_2
