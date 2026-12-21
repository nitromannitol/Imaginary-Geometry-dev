import IGBlueprint.Lib.N28_2AffineBankField
import IGBlueprint.Lib.N28_2OddBankVariation

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint QuantumZipper N4_1 PlaneTurn

/-- The actual chordal reference mean is constant on an unmarked
real interval. At shrinking affine trial caps centered at any
approaching sequence of seeds, the joint local field law therefore
converges in variation to the constant-wall reference law. -/
theorem reference_bank_zoom_comparison (w : Word) (k c x r : ℝ) (hr : 0<r)
    (hWall : ∀ t∈Ioo (x-r) (x+r),t∉w.marks ∧ w.heights k t=c)
    (a y : ℕ→ℝ) (hy : ∀ n,0<y n) (ha : Tendsto a atTop (𝓝 x)) (hyLim : Tendsto y atTop (𝓝 0)) :
    let W := hCap 3
    let μ := gffLaw hWin (fun _=>c)
    Tendsto (fun n=>tv ((w.field k).map (fun h=>restrictField W (distPullback (bank_zoom_bij (a n) (y n) (hy n)) h)))
      (μ.map (restrictField W))) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop,Equivalent
      ((w.field k).map (fun h=>restrictField W (distPullback (bank_zoom_bij (a n) (y n) (hy n)) h)))
      (μ.map (restrictField W)) := by
  intro W μ
  let m := w.mean k
  let g := fun z=>m z-c
  have hm := (mean_spec' k w).1
  have hg : Harmonic (H∩ball (x:ℂ) r) g := fun z hz=>(hm z hz.1).sub (InnerProductSpace.harmonicAt_const c)
  have hg0 (t : ℝ) (ht : t∈Ioo (x-r) (x+r)) : Tendsto g (𝓝[H] (t:ℂ)) (𝓝 0) := by
    have h := (mean_spec' k w).2.2 t (hWall t ht).1
    rw [(hWall t ht).2] at h
    simpa [g] using h.sub_const c
  obtain ⟨ρ,hρ,hρr,V,hV,hEq,hzero⟩ := exists_local_reflection hr hg hg0
  obtain ⟨L,hL,hBound⟩ := exists_local_bound hρ hV hzero
  obtain ⟨ψ,B,hB,hψ,hψB,hψK,hψOne⟩ := exists_bank_cutoff
  let ν := gffLaw hWin (fun _=>0)
  haveI : IsProbabilityMeasure ν := N25_2.isProbabilityMeasure_gffLaw hWin_adm' locallyIntegrableOn_zero
  have hShift {m₀ : ℂ→ℝ} (hm₀ : LocallyIntegrableOn m₀ (points hWin)) :
      gffLaw hWin m₀=ν.map (fun T=>T+regular hWin m₀) := by
    symm
    apply map_eq_gffLaw' hm₀
    refine (N25_2.gff_iff hm₀).2 ⟨inferInstance,N25_2.measurable_add_fld _,?_⟩
    simpa only [add_sub_cancel_right] using (N25_2.isZeroBoundaryGFF_gffLaw_zero hWin_adm')
  let G := fun (n : ℕ) (z : ℂ)=>ψ z*V ((a n:ℂ)+y n•z)
  have hTV := scaled_bank_variation (N25_2.isZeroBoundaryGFF_gffLaw_zero hWin_adm') (half_pos hρ) hL hB
    ((contDiffOn_of_harmonic isOpen_ball hV).mono (ball_subset_ball (by linarith))) hBound hψ hψB hψK hψOne a y hy ha hyLim
  let F (n : ℕ) (z : ℂ) := (a n:ℂ)+(y n:ℂ)*z
  have hF (n : ℕ) : MapsTo (F n) (points hWin) (points hWin) := (bank_zoom_bij (a n) (y n) (hy n)).2.mapsTo
  have hmc : ContinuousOn m (points hWin) := fun z hz=>(hm z hz).1.continuousAt.continuousWithinAt
  have hSmall : ∀ᶠ n in atTop,|a n-x|+4*y n<ρ/2 := by
    have ht := ((continuous_abs.tendsto (x-x)).comp (ha.sub_const x)).add (hyLim.const_mul 4)
    simpa using ht.eventually (eventually_lt_nhds (half_pos hρ))
  have hEqMean : ∀ᶠ n in atTop,EqOn (G n) (fun z=>m (F n z)-c) (points W) := by
    filter_upwards [hSmall] with n hn z hz
    have hz' := mem_of_points_hCap hz
    have hB' : z∈ball (0:ℂ) 3 := mem_ball_zero_iff.2 hz'.2
    have him : F n z∈H := hF n (by exact hz'.1)
    have hNear : F n z∈ball (x:ℂ) ρ := by
      rw [mem_ball,Complex.dist_eq,show F n z-(x:ℂ)=((a n:ℂ)-(x:ℂ))+(y n:ℂ)*z by dsimp [F];ring]
      refine (norm_add_le _ _).trans_lt ?_
      rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hy n)]
      nlinarith [hy n,hz'.2]
    change ψ z*V ((a n:ℂ)+y n•z)=_
    rw [hψOne z hB',one_mul,show ((a n:ℂ)+y n•z)=F n z by simp [F,Complex.real_smul],hEq _ ⟨him,hNear⟩]
    rfl
  have hW : W≤hWin := fun z hz=>(mem_of_points_hCap hz).1
  let read (h : HField) := restrictField W (h+regular hWin (fun _=>c))
  have hread : Measurable read := (N25_2.measurable_restrictField hW).comp (N25_2.measurable_add_fld _)
  have hRef : ν.map read=μ.map (restrictField W) := by
    rw [←Measure.map_map (N25_2.measurable_restrictField hW) (N25_2.measurable_add_fld _),←hShift locallyIntegrableOn_const]
  have hComparison : ∀ᶠ n in atTop,
      let Q := (w.field k).map (fun h=>restrictField W (distPullback (bank_zoom_bij (a n) (y n) (hy n)) h))
      tv Q (μ.map (restrictField W))≤tv (ν.map (·+regular hWin (G n))) ν ∧
      Equivalent Q (μ.map (restrictField W)) := by
    filter_upwards [hEqMean,hSmall] with n hn hsmall
    have hGeom := bank_zoom_bij (a n) (y n) (hy n)
    have hMc := hmc.comp hGeom.1.continuousOn hGeom.2.mapsTo
    have hCut := (scaled_wall_cut (half_pos hρ) hL hB
      ((contDiffOn_of_harmonic isOpen_ball hV).mono (ball_subset_ball (by linarith))) hBound hψ hψB hψK hψOne (hy n) hsmall).1
    have hGc := locallyIntegrableOn_half hCut subset_rfl
    letI : IsProbabilityMeasure (ν.map (·+regular hWin (G n))) := Measure.isProbabilityMeasure_map (N25_2.measurable_add_fld _).aemeasurable
    have hLaw : (w.field k).map (fun h=>restrictField W (distPullback hGeom h))=
        (ν.map (·+regular hWin (G n))).map read := by
      rw [←Measure.map_map (N25_2.measurable_restrictField hW) (measurable_distPullback hGeom)]
      change ((gffLaw hWin m).map (distPullback hGeom)).map (restrictField W)=_
      rw [bank_zoom_gffLaw (a n) (y n) (hy n) hmc,hShift (hMc.locallyIntegrableOn hWin.isOpen.measurableSet),
        Measure.map_map (N25_2.measurable_restrictField hW) (N25_2.measurable_add_fld _),
        Measure.map_map hread (N25_2.measurable_add_fld _)]
      congr 1
      funext h
      dsimp [read]
      rw [N4_1.restrictField_add hW,N4_1.restrictField_add hW,N4_1.restrictField_add hW,
        N4_1.restrictField_regular hW hGc,N4_1.restrictField_regular hW locallyIntegrableOn_const,
        N4_1.restrictField_regular hW (hMc.locallyIntegrableOn hWin.isOpen.measurableSet)]
      have hmW := (hMc.mono hW)
      rw [N4_1.regular_congr (hGc.mono_set hW) ((hmW.sub continuousOn_const).locallyIntegrableOn W.isOpen.measurableSet) hn,
        add_assoc,N4_1.regular_add_sub hmW continuousOn_const]
    rw [hLaw,←hRef]
    refine ⟨N25_2.tv_map_le hread,?_⟩
    exact N25_2.equivalent_map hread
      (equivalent_shift_half (W:=hWin) subset_rfl ⟨Complex.I,by simp [hWin,H]⟩
        (N25_2.isZeroBoundaryGFF_gffLaw_zero hWin_adm') hCut)
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTV
    (Eventually.of_forall fun _=>N25_2.tv_nonneg) (hComparison.mono fun n hn=>hn.1),?_⟩
  exact hComparison.mono fun n hn=>hn.2

/-- Variation comparison is the first part of the simultaneous
local equivalence and variation statement. -/
theorem reference_bank_zoom_tv (w : Word) (k c x r : ℝ) (hr : 0<r)
    (hWall : ∀ t∈Ioo (x-r) (x+r),t∉w.marks ∧ w.heights k t=c)
    (a y : ℕ→ℝ) (hy : ∀ n,0<y n) (ha : Tendsto a atTop (𝓝 x)) (hyLim : Tendsto y atTop (𝓝 0)) :
    let W := hCap 3
    let μ := gffLaw hWin (fun _=>c)
    Tendsto (fun n=>tv ((w.field k).map (fun h=>restrictField W (distPullback (bank_zoom_bij (a n) (y n) (hy n)) h)))
      (μ.map (restrictField W))) atTop (𝓝 0) :=
  (reference_bank_zoom_comparison w k c x r hr hWall a y hy ha hyLim).1

end IGBlueprint.Lib.N28_2
