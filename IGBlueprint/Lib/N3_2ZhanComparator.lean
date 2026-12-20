import IGBlueprint.Lib.N3_2ZhanPositive
import InteractingSLE.Spec.Sec2.OneForceLaw
import InteractingSLE.Spec.Sec4.RepulsionNoncollision
import InteractingSLE.Stochastic.Bessel.Comparison

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open InteractingSLE

/-- A strictly positive ordinary repulsive gap driven by the same
Brownian motion exists globally for 0<κ<4 and a separated initial mark.
This is the zero-weight one-force evolution and Aux. lemma 6. -/
theorem exists_positive_gap_reference {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0→Ω→ℝ}
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω,Continuous (B · ω)) (hB0 : ∀ ω,B 0 ω=0)
    {k z : ℝ} (hk : 0<k) (hk4 : k<4) (hz : 0<z) :
    ∃ Z : ℝ≥0→Ω→ℝ,(∀ t,Measurable[𝓕 t] (Z t)) ∧
      ∀ᵐ ω ∂P,Continuous (Z · ω) ∧ (∀ t,0<Z t ω) ∧
        ∀ t : ℝ≥0,Z t ω=z-Real.sqrt k*B t ω+∫ s in (0:ℝ)..t,2/Z s.toNNReal ω := by
  let xL : Fin 0→ℝ := Fin.elim0
  let xR : Fin 1→ℝ := fun _=>z
  let ρL : Fin 0→ℝ := Fin.elim0
  let ρR : Fin 1→ℝ := fun _=>0
  let VL : Fin 0→ℝ≥0→Ω→ℝ := Fin.elim0
  let W := OneForce.rightWProc k z 0 B
  let VR : Fin 1→ℝ≥0→Ω→ℝ := fun _=>OneForce.rightVProc k z 0 B
  let ζ := OneForce.rightζ k z 0 B
  have he : IsIntegratedSLEEvolution k xL xR ρL ρR P 𝓕 W VL VR B ζ := OneForce.isIntegratedSLEEvolution_right hk (by exact hz.le) hB hBc hB0 VL
  have hord : IsOrderedForceWord xL xR := ⟨fun i=>i.elim0,fun i=>i.elim0,fun _ _ _=>le_rfl,fun _=>hz.le⟩
  have ha : Sec4.HasAdmissiblePartialSums k ρL ρR xL xR := by
    refine ⟨fun _ _ ⟨i,_⟩=>i.elim0,fun x hx h=>?_⟩
    simp [ρR]; linarith
  let Z : ℝ≥0→Ω→ℝ := fun t ω=>killedProc ζ (VR 0) t ω-killedProc ζ W t ω
  have hZm (t : ℝ≥0) : Measurable[𝓕 t] (Z t) :=
    (measurable_killedProc (he.adaptedBefore_VR 0) t).sub (measurable_killedProc he.adaptedBefore_W t)
  refine ⟨Z,hZm,?_⟩
  have h6 := Sec4.aux6Statement hk xL xR ρL ρR P 𝓕 W VL VR B ζ hord ha he
  filter_upwards [h6,he.ae_isIntegratedSLEPath] with ω h6 hp
  obtain ⟨htop,hsep⟩ := h6
  have hlt (t : ℝ≥0) : (t:ℝ≥0∞)<ζ ω := by rw [htop]; exact ENNReal.coe_lt_top
  have hZ (t : ℝ≥0) : Z t ω=VR 0 t ω-W t ω := by simp [Z,killedProc,hlt t]
  have hf : Sec2.IsForcePath xL xR ρL ρR (fun t=>W t ω) (fun i t=>VL i t ω) (fun i t=>VR i t ω) (ζ ω) := hp.isForcePath
  have hcont : Continuous (VR 0 · ω) ∧ Continuous (W · ω) := by
    rw [←continuousOn_univ,←continuousOn_univ]
    exact ⟨(hf.continuousOn_vR 0).mono fun t _=>hlt t,(hf.continuousOn_w).mono fun t _=>hlt t⟩
  refine ⟨(hcont.1.sub hcont.2).congr fun t=>(hZ t).symm,fun t=>?_,fun t=>?_⟩
  · rw [hZ]
    rcases eq_or_lt_of_le (show 0≤t from zero_le) with h|h
    · have hw0 : W 0 ω=0 := hp.1
      have hv0 : VR 0 0 ω=z := hp.2.2.1 0
      rw [←h,hw0,hv0,sub_zero]; exact hz
    · exact sub_pos.mpr ((hsep t h).2 0)
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hWeq,_,hVeq,_,_,_,_,_⟩ := hp
    have hW := hWeq t (hlt t)
    have hV := hVeq t (hlt t) 0
    have hW' : W t ω=Real.sqrt k*B t ω := by simpa [ρL,ρR] using hW
    have hV' : VR 0 t ω=z+∫ s in (0:ℝ)..t,2/(VR 0 s.toNNReal ω-W s.toNNReal ω) := hV
    rw [hZ,hW',hV']
    change z+(∫ s in (0:ℝ)..t,2/(VR 0 s.toNNReal ω-W s.toNNReal ω))-Real.sqrt k*B t ω=_
    simp_rw [hZ]
    ring

/-- On each collision-free finite interval, the actual intermediate first
gap dominates any ordinary repulsive reference with the same noise and
initial gap. -/
theorem intermediate_gap_comparison {k ρ T : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {X Y Z B : ℝ→ℝ} (hX : ContinuousOn X (Icc 0 T)) (hZ : ContinuousOn Z (Icc 0 T))
    (hXY : ∀ t∈Icc (0:ℝ) T,0<X t ∧ X t<Y t) (hZpos : ∀ t∈Icc (0:ℝ) T,0<Z t)
    (hXZ : Z 0≤X 0) (hf : IntervalIntegrable (fun s=>2/Z s) volume 0 T)
    (hh : IntervalIntegrable (fun s=>2/X s-intermediateJ k ρ (X s) (Y s)) volume 0 T)
    (hxe : ∀ t∈Icc (0:ℝ) T,X t=X 0-Real.sqrt k*B t+∫ s in (0:ℝ)..t,2/X s-intermediateJ k ρ (X s) (Y s))
    (hze : ∀ t∈Icc (0:ℝ) T,Z t=Z 0-Real.sqrt k*B t+∫ s in (0:ℝ)..t,2/Z s) :
    ∀ t∈Icc (0:ℝ) T,Z t≤X t := by
  apply Bessel.le_of_sub_eq_integral hZ hX hf hh hXZ
  · intro t ht
    rw [hze t ht,hxe t ht,intervalIntegral.integral_sub (hf.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]; exact Icc_subset_Icc_right ht.2))
      (hh.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]; exact Icc_subset_Icc_right ht.2))]
    ring
  · exact Eventually.of_forall fun t ht hlt=>
      (div_le_div_of_nonneg_left (by norm_num) (hXY t ht).1 hlt.le).trans
        (by linarith [intermediateJ_nonpos hk hk4 hρ (hXY t ht).1 (hXY t ht).2])

end IGBlueprint.Lib.N3_2
