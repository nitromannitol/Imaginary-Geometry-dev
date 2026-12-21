import IGBlueprint.Lib.N3_2ZhanLaunchDrift
import InteractingSLE.Spec.Sec2.Assembly2Entr
import InteractingSLE.Spec.Sec2.GirsanovCut
import InteractingSLE.Spec.Sec4.RepulsionNoncollision

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open InteractingSLE

/-- An actual zero-seed intermediate launch, obtained by the bounded
Girsanov correction of the actual reference SLE with the remote zero
weight mark. After launch the two force gaps are strictly separated. -/
theorem exists_intermediate_degenerate_launch_integrable {k ρ d : ℝ} (hk : 0<k) (hk4 : k<4)
    (hρ : 0≤ρ) (hd : 0<d) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (V : Fin 2 → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ),
      IsFilteredBrownianReal 𝓕 B Q ∧ (∀ t,Measurable[𝓕 t] (W t)) ∧
      (∀ i t,Measurable[𝓕 t] (V i t)) ∧
      ∀ᵐ ω ∂Q,Continuous (W · ω) ∧ (∀ i,Continuous (V i · ω)) ∧ W 0 ω=0 ∧
        V 0 0 ω=0 ∧ V 1 0 ω=d ∧
        ∃ T : ℝ≥0,0<T ∧
          (∀ t,0<t → t≤T →  W t ω<V 0 t ω ∧ V 0 t ω<V 1 t ω) ∧
          (∀ t≤T,W t ω=Real.sqrt k*B t ω+∫ s in (0:ℝ)..t,
            intermediateJ k ρ (V 0 s.toNNReal ω-W s.toNNReal ω) (V 1 s.toNNReal ω-W s.toNNReal ω)) ∧
          (∀ i t,t≤T → V i t ω=V i 0 ω+∫ s in (0:ℝ)..t,2/(V i s.toNNReal ω-W s.toNNReal ω)) ∧
          (∀ t≤T,IntervalIntegrable (fun s : ℝ=>intermediateJ k ρ
            (V 0 s.toNNReal ω-W s.toNNReal ω) (V 1 s.toNNReal ω-W s.toNNReal ω)) volume 0 t) ∧
          (∀ i t,t≤T → IntervalIntegrable (fun s : ℝ=>(V i s.toNNReal ω-W s.toNNReal ω)⁻¹) volume 0 t) := by
  let xL : Fin 0 → ℝ := Fin.elim0
  let xR : Fin 2 → ℝ := ![0,d]
  let ρL : Fin 0 → ℝ := Fin.elim0
  let ρR : Fin 2 → ℝ := ![ρ,0]
  have hord : IsOrderedForceWord xL xR := by
    refine ⟨fun i=>i.elim0,fun i=>i.elim0,?_,?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [xR,hd.le]
    · intro i; fin_cases i <;> simp [xR,hd.le]
  obtain ⟨Ω,mΩ,P,hP,𝓕,W,VL,VR,B,ζ,hE⟩ := exists_isIntegratedSLEEvolution_assembled hk
    (ρL:=ρL) (ρR:=ρR) hord
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure P := hP
  have hadm : Sec4.HasAdmissiblePartialSums k ρL ρR xL xR := by
    refine ⟨fun _ _ ⟨i,_⟩=>i.elim0,fun _ _ _=>?_⟩
    exact (by linarith : k/2-2≤0).trans (Finset.sum_nonneg fun i _=>by fin_cases i <;> simp [ρR,hρ])
  have h6 := Sec4.aux6Statement hk xL xR ρL ρR P 𝓕 W VL VR B ζ hord hadm hE
  let F : ℝ → (Fin 2 → ℝ) → ℝ := fun w u=>
    -(intermediateLaunchDrift k ρ (intermediateLaunchClip d (u 0-w,u 1-w)).1
      (intermediateLaunchClip d (u 0-w,u 1-w)).2)/Real.sqrt k
  obtain ⟨hFc,⟨M,hM⟩,hFid⟩ := intermediateLaunchDrift_clipped hk hk4 hρ hd
  have hF : Continuous fun z : ℝ × (Fin 2 → ℝ)=>F z.1 z.2 := by
    have hq : Continuous (fun z : ℝ × (Fin 2 → ℝ)=>(z.2 0-z.1,z.2 1-z.1)) :=
      by fun_prop
    exact ((hFc.comp hq).neg.div_const _)
  have hFb (w : ℝ) (u : Fin 2 → ℝ) : |F w u|≤M/Real.sqrt k := by
    unfold F
    rw [abs_div,abs_neg,abs_of_pos (Real.sqrt_pos.2 hk)]
    exact div_le_div_of_nonneg_right (hM (u 0-w,u 1-w)) (Real.sqrt_nonneg _)
  let τ : Ω → ℝ≥0∞ := fun ω=>min (1:ℝ≥0∞) (ζ ω)
  have hτ (s : ℝ≥0) : MeasurableSet[𝓕 s] {ω | τ ω≤s} := by
    have hZ : MeasurableSet[𝓕 s] {ω | ζ ω≤s} := by
      have h := hE.adaptedBefore_W s univ MeasurableSet.univ
      simpa only [mem_univ,and_true,Set.compl_setOf,not_lt] using h.compl
    by_cases hs : (1:ℝ≥0∞)≤s
    · have he : {ω | τ ω≤s}=(univ:Set Ω) := by ext ω; simp [τ,hs]
      rw [he]; exact MeasurableSet.univ
    · simpa only [τ,min_le_iff,hs,false_or] using hZ
  have hcont : ∀ᵐ ω ∂P,ContinuousOn (W · ω) {s | (s:ℝ≥0∞)<ζ ω} ∧
      ∀ i,ContinuousOn (VR i · ω) {s | (s:ℝ≥0∞)<ζ ω} := by
    filter_upwards [hE.ae_isIntegratedSLEPath] with ω h
    exact ⟨h.2.2.2.1,h.2.2.2.2.2.1⟩
  obtain ⟨hQ,hB,hdrift⟩ := Girsanov.girsanov_cutDrift hE.1 hF hFb hE.adaptedBefore_W
    hE.adaptedBefore_VR hτ (fun ω=>min_le_right _ _) (T:=1)
    (fun ω=>min_le_left _ _) hcont
  let Q := Girsanov.girsanovMeasure P 𝓕 B (Girsanov.cutDrift τ ζ F W VR) ((1:ℝ≥0)+1)
  let B' := Girsanov.girsanovProcess B (Girsanov.cutDrift τ ζ F W VR)
  let W' := killedProc ζ W
  let V' := fun i=>killedProc ζ (VR i)
  letI : IsProbabilityMeasure Q := hQ.isProb
  refine ⟨Ω,mΩ,Q,inferInstance,𝓕,W',V',B',hB,
    fun t=>measurable_killedProc hE.adaptedBefore_W t,
    fun i t=>measurable_killedProc (hE.adaptedBefore_VR i) t,?_⟩
  filter_upwards [hQ.ac.ae_le h6,hQ.ac.ae_le hE.ae_isIntegratedSLEPath,hQ.ac.ae_le hdrift] with ω h6 hp hD
  obtain ⟨htop,hsep⟩ := h6
  have hlt (t : ℝ≥0) : (t:ℝ≥0∞)<ζ ω := by rw [htop]; exact ENNReal.coe_lt_top
  have hW (t : ℝ≥0) : W' t ω=W t ω := by simp [W',killedProc,hlt]
  have hV (i : Fin 2) (t : ℝ≥0) : V' i t ω=VR i t ω := by simp [V',killedProc,hlt]
  have hcW : Continuous (W · ω) := continuousOn_univ.1 (hp.2.2.2.1.mono fun t _=>hlt t)
  have hcV (i : Fin 2) : Continuous (VR i · ω) := continuousOn_univ.1 ((hp.2.2.2.2.2.1 i).mono fun t _=>hlt t)
  have hw0 := hp.1
  have hv0 : VR 0 0 ω=0 := hp.2.2.1 0
  have hv1 : VR 1 0 ω=d := hp.2.2.1 1
  refine ⟨hcW.congr fun t=>(hW t).symm,fun i=>(hcV i).congr fun t=>(hV i t).symm,
    (hW 0).trans hw0,(hV 0 0).trans hv0,(hV 1 0).trans hv1,?_⟩
  let X := fun t : ℝ≥0=>VR 0 t ω-W t ω
  let Y := fun t : ℝ≥0=>VR 1 t ω-W t ω
  have hX0 : X 0=0 := by simp [X,hw0,hv0]
  have hY0 : Y 0=d := by simp [Y,hw0,hv1]
  have hXc : Continuous X := (hcV 0).sub hcW
  have hYc : Continuous Y := (hcV 1).sub hcW
  have hpV0 := hp.2.2.1
  have hpWle := hp.2.2.2.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hInt,hWeq,_,hVeq,_,_,_,_,_⟩ := hp
  have hN : ∀ᶠ t : ℝ≥0 in 𝓝 0,X t<d/4 ∧ d/2<Y t ∧ Y t<2*d := by
    refine ((hXc.continuousAt.eventually_lt continuousAt_const (by rw [hX0]; linarith)).and
      ((continuousAt_const.eventually_lt hYc.continuousAt (by rw [hY0]; linarith)).and
      (hYc.continuousAt.eventually_lt continuousAt_const (by rw [hY0]; linarith))))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.1 hN
  let T : ℝ≥0 := min (1:ℝ≥0) ⟨r/2,by positivity⟩
  have hT : 0<T := lt_min zero_lt_one (by change 0<r/2; linarith)
  have hT1 : T≤1 := min_le_left _ _
  have hcoll (t : ℝ≥0) (ht : t≤T) : 0≤X t ∧ X t<d/4 ∧ d/2<Y t ∧ Y t<2*d := by
    have hballt : t∈Metric.ball (0:ℝ≥0) r := by
      rw [Metric.mem_ball,NNReal.dist_eq,NNReal.coe_zero,sub_zero]
      have ht0 : 0≤(t:ℝ) := t.2
      rw [abs_of_nonneg ht0]
      have hh := ht.trans (min_le_right (1:ℝ≥0) ⟨r/2,by positivity⟩)
      have hh' : (t:ℝ)≤r/2 := NNReal.coe_le_coe.2 hh
      linarith
    exact ⟨sub_nonneg.mpr (hpWle t (hlt t) 0),hball hballt⟩
  have hJ (t : ℝ≥0) (ht : t≤T) :
      W' t ω=Real.sqrt k*B' t ω+∫ s in (0:ℝ)..t,
        intermediateJ k ρ (V' 0 s.toNNReal ω-W' s.toNNReal ω) (V' 1 s.toNNReal ω-W' s.toNNReal ω) ∧
      IntervalIntegrable (fun s : ℝ=>intermediateJ k ρ (V' 0 s.toNNReal ω-W' s.toNNReal ω)
        (V' 1 s.toNNReal ω-W' s.toNNReal ω)) volume 0 t := by
    rw [hW]
    simp_rw [hV,hW]
    have hWe := hWeq t (hlt t)
    have hWe' : W t ω=Real.sqrt k*B t ω+∫ s in (0:ℝ)..t,-ρ/X s.toNNReal := by
      simp only [ρL,ρR,Fin.sum_univ_zero,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,zero_div,add_zero,intervalIntegral.integral_zero] at hWe
      calc W t ω = _ := hWe
           _ = _ := by
            congr 1
            apply intervalIntegral.integral_congr
            intro s _
            change ρ/(W s.toNNReal ω-VR 0 s.toNNReal ω) = -ρ/(VR 0 s.toNNReal ω-W s.toNNReal ω)
            rw [show W s.toNNReal ω-VR 0 s.toNNReal ω=-(VR 0 s.toNNReal ω-W s.toNNReal ω) by ring,div_neg,neg_div]
    have hdt := hD t (by change (t:ℝ≥0∞)≤min 1 (ζ ω); rw [htop,min_eq_left le_top]; exact_mod_cast ht.trans hT1)
    change B' t ω=_ at hdt

    have hI : IntervalIntegrable (fun s : ℝ=>-ρ/X s.toNNReal) volume 0 t := by
      convert (hInt t (hlt t) 0).const_mul ρ using 1
      funext s; dsimp [X]; rw [div_eq_mul_inv,show W s.toNNReal ω-VR 0 s.toNNReal ω=-(VR 0 s.toNNReal ω-W s.toNNReal ω) by ring,inv_neg]; ring
    have hFcont : Continuous (fun s : ℝ=>F (W s.toNNReal ω) (fun j=>VR j s.toNNReal ω)) :=
      hF.comp ((hcW.comp continuous_real_toNNReal).prodMk (continuous_pi fun j=>(hcV j).comp continuous_real_toNNReal))
    have hIF := hFcont.intervalIntegrable (μ:=volume) 0 t
    have hEq : ∀ᵐ s ∂volume, s∈uIoc (0:ℝ) t  → 
        intermediateJ k ρ (X s.toNNReal) (Y s.toNNReal)=
          -ρ/X s.toNNReal-Real.sqrt k*F (W s.toNNReal ω) (fun j=>VR j s.toNNReal ω) := by
      refine ae_of_all _ (fun s hs=>?_ )
      rw [uIoc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)] at hs
      have hst : s.toNNReal≤t := Real.toNNReal_le_iff_le_coe.2 hs.2
      have hpX : 0<X s.toNNReal := sub_pos.mpr ((hsep _ (Real.toNNReal_pos.2 hs.1)).2 0)
      have hh := hcoll s.toNNReal (hst.trans ht)
      have hxy : X s.toNNReal<Y s.toNNReal := by linarith
      have hmem : (X s.toNNReal,Y s.toNNReal)∈Icc (0:ℝ) (d/4)×ˢIcc (d/2) (2*d) :=
        ⟨⟨hh.1,hh.2.1.le⟩,⟨hh.2.2.1.le,hh.2.2.2.le⟩⟩
      change intermediateJ k ρ (X s.toNNReal) (Y s.toNNReal)=_
      dsimp [F]
      rw [show (VR 0 s.toNNReal ω-W s.toNNReal ω,VR 1 s.toNNReal ω-W s.toNNReal ω)=(X s.toNNReal,Y s.toNNReal) by rfl,
        intermediateLaunchClip_eq hmem,intermediateLaunchDrift_eq hpX hxy]
      field_simp [(Real.sqrt_pos.2 hk).ne']; ring
    have hEq' := intervalIntegral.integral_congr_ae hEq
    refine ⟨?_,?_⟩
    · rw [hWe',hdt]
      change _=Real.sqrt k*(B t ω+_)+∫ s in (0:ℝ)..t,intermediateJ k ρ (X s.toNNReal) (Y s.toNNReal)
      rw [hEq',intervalIntegral.integral_sub hI (hIF.const_mul _),intervalIntegral.integral_const_mul]
      ring
    · exact (hI.sub (hIF.const_mul _)).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 (hEq.mono fun s hs hmem=>(hs hmem).symm))
  refine ⟨T,hT,fun t ht htt=>?_,fun t ht=>(hJ t ht).1,?_,fun t ht=>(hJ t ht).2,?_⟩
  · have h := hcoll t htt
    rw [hW,hV,hV]
    exact ⟨(hsep t ht).2 0,by dsimp [X,Y] at h; linarith⟩
  · intro i t ht
    rw [hV,hV]
    simp_rw [hV,hW]
    have hi : VR i 0 ω=xR i := hpV0 i
    rw [hi]
    exact hVeq t (hlt t) i
  · intro i t ht
    simp_rw [hV,hW]
    convert (hInt t (hlt t) i).neg using 1
    funext u
    change (VR i u.toNNReal ω-W u.toNNReal ω)⁻¹= -(W u.toNNReal ω-VR i u.toNNReal ω)⁻¹
    rw [←inv_neg,neg_sub]

theorem exists_intermediate_degenerate_launch {k ρ d : ℝ} (hk : 0<k) (hk4 : k<4)
    (hρ : 0≤ρ) (hd : 0<d) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (V : Fin 2 → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ),
      IsFilteredBrownianReal 𝓕 B Q ∧ (∀ t,Measurable[𝓕 t] (W t)) ∧
      (∀ i t,Measurable[𝓕 t] (V i t)) ∧
      ∀ᵐ ω ∂Q,Continuous (W · ω) ∧ (∀ i,Continuous (V i · ω)) ∧ W 0 ω=0 ∧
        V 0 0 ω=0 ∧ V 1 0 ω=d ∧
        ∃ T : ℝ≥0,0<T ∧
          (∀ t,0<t → t≤T →  W t ω<V 0 t ω ∧ V 0 t ω<V 1 t ω) ∧
          (∀ t≤T,W t ω=Real.sqrt k*B t ω+∫ s in (0:ℝ)..t,
            intermediateJ k ρ (V 0 s.toNNReal ω-W s.toNNReal ω) (V 1 s.toNNReal ω-W s.toNNReal ω)) ∧
          (∀ i t,t≤T → V i t ω=V i 0 ω+∫ s in (0:ℝ)..t,2/(V i s.toNNReal ω-W s.toNNReal ω)) := by
  obtain ⟨Ω,mΩ,Q,hQ,𝓕,W,V,B,hB,hW,hV,h⟩ := exists_intermediate_degenerate_launch_integrable hk hk4 hρ hd
  refine ⟨Ω,mΩ,Q,hQ,𝓕,W,V,B,hB,hW,hV,?_⟩
  filter_upwards [h] with ω ⟨hWc,hVc,hW0,hV0,hV1,T,hT,hsep,hWe,hVe,_,_⟩
  exact ⟨hWc,hVc,hW0,hV0,hV1,T,hT,hsep,hWe,hVe⟩

end IGBlueprint.Lib.N3_2
