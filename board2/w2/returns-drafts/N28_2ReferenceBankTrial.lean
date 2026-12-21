import IGBlueprint.Lib.N28_2ReferenceBankZoom
import IGBlueprint.Lib.N28_2BankTrialAssembly
import IGBlueprint.Lib.N28_2BankApproachCaps
import IGBlueprint.Lib.N21_3Ext
import IGBlueprint.Lib.N4_1Pull

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric ProbabilityTheory
open LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint QuantumZipper N4_1 PlaneTurn N21_2

/-- The radius-three affine trial observation in the normalized
half-plane is read from its actual shifted local window. The
reference mean is included separately from the zero-boundary
noise, which makes the shrinking-cap tail argument applicable. -/
theorem reference_wall_trials (w : Word) (k c x r : ℝ) (hr : 0<r)
    (hWall : ∀ t∈Ioo (x-r) (x+r),t∉w.marks ∧ w.heights k t=c)
    (a y : ℕ→ℝ) (hy : ∀ n,0<y n) (ha : Tendsto a atTop (𝓝 x)) (hyLim : Tendsto y atTop (𝓝 0))
    {Y : Type*} [MeasurableSpace Y] (K : Kernel (Fld (hCap 3)) Y) [IsMarkovKernel K]
    {D : Set Y} (hD : MeasurableSet D)
    (hPos : 0<∫⁻ h,K h D∂(gffLaw hWin (fun _=>c)).map (restrictField (hCap 3))) :
    ∀ᵐ h∂(w.field k).prod (Measure.infinitePi (fun _ : ℕ=>bankCoin)),∀ N : ℕ,∃ n≥N,
      h.2 n<(K (restrictField (hCap 3) (distPullback (bank_zoom_bij (a n) (y n) (hy n)) h.1)) D).toReal := by
  let W := hCap 3
  let m := w.mean k
  let P := gffLaw hWin (fun _=>0)
  let μ := (gffLaw hWin (fun _=>c)).map (restrictField W)
  have hAdm : ZBAdmissible hWin := hWin_adm'
  have hne : (points hWin).Nonempty := ⟨Complex.I,by simp [hWin,H]⟩
  haveI : IsProbabilityMeasure P := N25_2.isProbabilityMeasure_gffLaw hAdm locallyIntegrableOn_zero
  letI : IsProbabilityMeasure (gffLaw hWin (fun _=>c)) := N25_2.isProbabilityMeasure_gffLaw hAdm locallyIntegrableOn_const
  have hW : W≤hWin := fun z hz=>(mem_of_points_hCap hz).1
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (N25_2.measurable_restrictField hW).aemeasurable
  let B (n : ℕ) := bank_zoom_bij (a n) (y n) (hy n)
  let F (n : ℕ) (z : ℂ) := (a n:ℂ)+(y n:ℂ)*z
  let V (n : ℕ) := imgWin W (F n) ((B n).1.mono hW) ((B n).2.injOn.mono hW)
  let B' (n : ℕ) := bij_imgWin ((B n).1.mono hW) ((B n).2.injOn.mono hW)
  have hVpts (n : ℕ) : points (V n)=F n '' points W := rfl
  have hV (n : ℕ) : V n≤hWin := by
    change points (V n)⊆points hWin
    rw [show points (V n)=F n '' points W from hVpts n]
    exact image_subset_iff.2 ((B n).2.mapsTo.mono_left hW)
  have hShrink : ∀ C : Set ℂ,IsCompact C → C⊆points hWin → ∀ᶠ n in atTop,Disjoint C (points (V n)) := by
    apply bank_approach_caps_avoid (F:=id) (x:=x) (p:=(x:ℂ)) (W:=hWin)
      (tendsto_id.mono_left nhdsWithin_le_nhds) (by simp [hWin,H]) a y hy ha hyLim V
    exact Eventually.of_forall fun n=>by
      rw [hVpts]
      apply image_mono
      intro z hz
      exact ⟨(mem_of_points_hCap hz).1,mem_ball_zero_iff.2 ((mem_of_points_hCap hz).2.trans (by norm_num))⟩
  let R (n : ℕ) (h : Fld (V n)) : Fld W := distPullback (B' n) h+regular W (m∘F n)
  have hR (n : ℕ) : Measurable (R n) := (N25_2.measurable_add_fld _).comp (measurable_distPullback (B' n))
  have hm := locInt_mean' k w
  have hMean : ContinuousOn m (points hWin) := fun z hz=>((mean_spec' k w).1 z hz).1.continuousAt.continuousWithinAt
  let addMean := fun h : HField=>h+regular hWin m
  have hAdd : Measurable addMean := N25_2.measurable_add_fld _
  have hAddLaw : P.map addMean=w.field k := by
    symm
    apply map_eq_gffLaw' hm
    refine (N25_2.gff_iff hm).2 ⟨inferInstance,hAdd,?_⟩
    simpa [addMean] using N25_2.isZeroBoundaryGFF_gffLaw_zero hAdm
  have hRead (n : ℕ) (h : HField) : R n (restrictDist (V n) h)=restrictField W (distPullback (B n) (addMean h)) := by
    apply DFunLike.ext
    intro φ
    have hψ : (⇑(confPushTest (B' n) φ):ℂ→ℝ)=confPushTest (B n) (asTest hWin φ) :=
      N21_3.coe_confPushTest_restrict (B n) (B' n) hW (asTest hWin φ) φ (funext (asTest_apply_of_le hW φ))
    have hReg : regular W (m∘F n) φ=regular hWin m (confPushTest (B n) (asTest hWin φ)) := by
      have hmF := (hMean.comp (B n).1.continuousOn (B n).2.mapsTo).locallyIntegrableOn hWin.isOpen.measurableSet
      rw [N25_2.regular_apply (hmF.mono_set hW),N25_2.regular_apply hm,integral_mul_confPushTest]
      congr 1
      funext z
      rw [asTest_apply_of_le hW]
    change distPullback (B' n) (restrictDist (V n) h) φ+regular W (m∘F n) φ=_
    rw [distPullback_apply,←restrictField_eq (hV n),N2_3R.restrictField_apply (hV n),N2_3R.restrictField_apply hW,
      distPullback_apply,hReg]
    have hTest : asTest hWin (confPushTest (B' n) φ)=confPushTest (B n) (asTest hWin φ) := by
      apply DFunLike.ext
      intro z
      rw [asTest_apply_of_le (hV n)]
      exact congrFun hψ z
    rw [hTest]
    rfl
  have hTV : Tendsto (fun n=>tv (P.map (R n∘restrictDist (V n))) μ) atTop (𝓝 0) := by
    have he (n : ℕ) : P.map (R n∘restrictDist (V n))=
        (w.field k).map (fun h=>restrictField W (distPullback (B n) h)) := by
      rw [←hAddLaw,Measure.map_map ((N25_2.measurable_restrictField hW).comp (measurable_distPullback (B n))) hAdd]
      congr 1
      funext h
      exact hRead n h
    simpa only [he,μ,B] using reference_bank_zoom_tv w k c x r hr hWall a y hy ha hyLim
  have hTail := bank_trials_of_local_variation hAdm hne P (N25_2.isZeroBoundaryGFF_gffLaw_zero hAdm)
    V hV hShrink R hR μ K hD hPos hTV
  have hProd : (P.prod (Measure.infinitePi (fun _ : ℕ=>bankCoin))).map (Prod.map addMean id)=
      (w.field k).prod (Measure.infinitePi (fun _ : ℕ=>bankCoin)) := by
    rw [←Measure.map_prod_map _ _ hAdd measurable_id,hAddLaw,Measure.map_id]
  have hEvent : MeasurableSet {h : HField×(ℕ→ℝ)|∀ N : ℕ,∃ n≥N,
      h.2 n<(K (restrictField W (distPullback (B n) h.1)) D).toReal} := by
    rw [show {h : HField×(ℕ→ℝ)|∀ N : ℕ,∃ n≥N,h.2 n<(K (restrictField W (distPullback (B n) h.1)) D).toReal}=
      ⋂ N : ℕ,⋃ n≥N,{h|h.2 n<(K (restrictField W (distPullback (B n) h.1)) D).toReal} by ext h;simp]
    exact MeasurableSet.iInter fun N=>MeasurableSet.iUnion fun n=>MeasurableSet.iUnion fun _=>
      measurableSet_lt ((measurable_pi_apply n).comp measurable_snd)
        (((K.measurable_coe hD).ennreal_toReal).comp ((N25_2.measurable_restrictField hW).comp
          ((measurable_distPullback (B n)).comp measurable_fst)))
  rw [←hProd]
  apply (ae_map_iff (hAdd.prodMap measurable_id).aemeasurable hEvent).2
  filter_upwards [hTail] with h hh N
  obtain ⟨n,hn,hs⟩ := hh N
  exact ⟨n,hn,by rw [←hRead n];exact hs⟩

end IGBlueprint.Lib.N28_2
