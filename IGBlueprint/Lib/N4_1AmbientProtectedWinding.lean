import IGBlueprint.Lib.N4_1AmbientWindingCollar
import IGBlueprint.Lib.N4_1AmbientPositiveCollar
import IGBlueprint.Lib.N4_1AmbientSwallowCenter

/-! The actual normalized winding discrepancy vanishes at a swallowed
point: the moving derivative has a positive real limit at the driver,
and the branch is calibrated along the surviving real collar. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
open N2_2Green
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 800000 in
theorem ProtectedChartGeometry.ambient_winding_loss (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hT : 0<T) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ)
    {a₀ : ℂ → ℝ} (ha₀c : ContinuousOn a₀ (H ∩ (Sec7.targetChange a) ⁻¹' Kᶜ))
    (ha₀ : ∀ z∈H ∩ (Sec7.targetChange a) ⁻¹' Kᶜ, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange a) z))
    (ha₀lim : Tendsto a₀ (𝓝[H] (l:ℂ)) (𝓝 0))
    {z : ℂ} (hz : z∈H) {σ : ℝ} (hσ : swallowTime W z=ENNReal.ofReal σ) (hσT : σ≤T) :
    Tendsto (fun t => (logDerivFwd p.U (p.s (p.C t)) (φ (Sec7.targetChange a z))).im+a₀ z-
      (logDerivFwd W t z).im) (𝓝[<] σ) (𝓝 0) := by
  have hσpos : 0<σ := by
    have h := swallowTime_pos hW hz
    rw [hσ] at h
    exact ENNReal.ofReal_pos.1 h
  let I := Icc (0:ℝ) (T:ℝ)
  let L := 𝓝[<] σ
  have hσI : σ∈I := ⟨hσpos.le,hσT⟩
  have hσn : σ.toNNReal≤T := Real.toNNReal_le_iff_le_coe.2 hσT
  let E := fun t => obstacle p.V K (p.C t)
  let G := fun t => reflectMapOut (mapOut (E t)) ∘ mobC a (fun u => W u) p.vk t
  have hI : ∀ᶠ t in L, t∈I := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hσpos),self_mem_nhdsWithin] with t ht0 htσ
    exact ⟨ht0.le,htσ.le.trans hσT⟩
  have hGz : Tendsto (fun t => gmap W t z) L (𝓝 (W σ:ℂ)) := by
    have h := (ambient_centered_tendsto_swallow hW hz hσ).add
      ((Complex.continuous_ofReal.comp hW).continuousAt.tendsto.mono_left (show L≤𝓝 σ from nhdsWithin_le_nhds))
    simpa only [gmap,Function.comp_apply,zero_add,L] using h
  obtain ⟨ε,hε,η,hη,hO,hOc,hint,hhol,hGc,hGd,hGdd,hcl⟩ := actual_local_composite_chart
    hW p.Vcont p.Vzero p.Ucont (hl.trans hr) hra p.hTS p.pull p.Veq p.Vhull p.leftFlow p.rightFlow
    p.anchorFlow p.targetLeft p.targetRight hK hφ p.disjoint p.scont p.s_nonneg p.imageHull p.conjugation
    p.δpos p.clearance hσn
  simp only [Real.coe_toNNReal _ hσpos.le] at hO hOc hint hhol hGc hGd hGdd hcl
  let J := I ∩ closedBall σ ε
  let B := Icc (gmap W σ l).re (gmap W σ r).re
  let C := Complex.ofReal '' B
  let O := thickening η C
  have hσJ : σ∈J := ⟨hσI,mem_closedBall_self hε.le⟩
  have hCc : IsCompact C := isCompact_Icc.image Complex.continuous_ofReal
  have hCc' : Convex ℝ C := (convex_Icc _ _).linear_image Complex.ofRealCLM.toLinearMap
  have hwC : (W σ:ℂ)∈C := ⟨W σ,Ioo_subset_Icc_self ((canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 σ hσI),rfl⟩
  have hlC : gmap W σ l∈C := by
    have hreal : (gmap W σ l).im=0 := by
      rw [gmap,fwdMap_eq_of_isForwardSol hW p.leftFlow hσI,add_im,ofReal_im,add_zero]
      exact im_eq_zero_of_isForwardSol_real hW p.leftFlow hσI
    exact ⟨(gmap W σ l).re,⟨le_rfl,((canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 σ hσI).1.le.trans
      ((canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 σ hσI).2.le⟩,
      Complex.ext (by simp) (by simpa using hreal.symm)⟩
  have hpos (q : ℂ) (hq : q∈C) : 0<(deriv (G σ) q).re := by
    obtain ⟨x,hx,rfl⟩ := hq
    have hne := (p.point_clear hW (hl.trans hr) hra hK hφ hσn (q:=x) (by simpa only [Real.coe_toNNReal _ hσpos.le] using hx)).1
    exact (composite_real_deriv_pos p.pull.pos (p.obstacleHull _ (p.clock_mem hσI)) hO (hcl σ hσJ)
      (hint ⟨x,hx,rfl⟩) hne).1
  obtain ⟨A,hAo,hσA,δ,hδ,hδO,hδpos⟩ := ambient_positive_collar hσJ hO hCc hint (d:=fun t => deriv (G t)) hGd hpos
  let O' := thickening δ C
  have hO'o : IsOpen O' := isOpen_thickening
  have hO'c : Convex ℝ O' := hCc'.thickening δ
  have hwO' : (W σ:ℂ)∈O' := self_subset_thickening hδ C hwC
  have hlO' : gmap W σ l∈O' := self_subset_thickening hδ C hlC
  have hgleft : ContinuousOn (fun t => gmap W t l) I := by
    refine (p.leftFlow.1.add (Complex.continuous_ofReal.comp hW).continuousOn).congr fun u hu => ?_
    rw [gmap,fwdMap_eq_of_isForwardSol hW p.leftFlow hu]
    rfl
  have hLwithin : Tendsto (fun t : ℝ => t) L (𝓝[I] σ) := tendsto_nhdsWithin_iff.2 ⟨nhdsWithin_le_nhds,hI⟩
  have hLlim := (show ContinuousWithinAt (fun t => gmap W t l) I σ from hgleft σ hσI).tendsto.comp hLwithin
  have hJ : ∀ᶠ t in L, t∈J := hI.and (nhdsWithin_le_nhds (closedBall_mem_nhds _ hε))
  have hAnchor : ∀ᶠ t in L, gmap W t l∈O' := hLlim.eventually (hO'o.mem_nhds hlO')
  have hPoint : ∀ᶠ t in L, gmap W t z∈O' := hGz.eventually (hO'o.mem_nhds hwO')
  have hA : ∀ᶠ t in L, t∈A := nhdsWithin_le_nhds (hAo.mem_nhds hσA)
  have hder := (show ContinuousWithinAt (fun p : ℝ × ℂ => deriv (G p.1) p.2) (J×ˢO) (σ,(W σ:ℂ)) from
      hGd _ ⟨hσJ,hint hwC⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨
        (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hGz,hJ.and (hPoint.mono fun _ h => hδO h)⟩)
  let b := (deriv (G σ) (W σ:ℂ)).re
  have hb : 0<b := hpos _ hwC
  have hrealder : deriv (G σ) (W σ:ℂ)=(b:ℂ) := (p.driver σ hσI).2.2
  change Tendsto (fun t => deriv (G t) (gmap W t z)) L (𝓝 (deriv (G σ) (W σ:ℂ))) at hder
  rw [hrealder] at hder
  have harg := (continuousAt_arg (ofReal_mem_slitPlane.2 hb)).tendsto.comp hder
  rw [arg_ofReal_of_nonneg hb.le] at harg
  apply harg.congr'
  filter_upwards [hJ,hAnchor,hPoint,hA,self_mem_nhdsWithin] with t htJ htL htz htA htσ
  have htI : t∈I := htJ.1
  have ht : t.toNNReal≤T := Real.toNNReal_le_iff_le_coe.2 htI.2
  have hzlive : z∈H\fwdHull W t := mem_compl_hull hz (by rw [hσ,ENNReal.ofReal_lt_ofReal_iff_of_nonneg htI.1]; exact htσ)
  have h := p.ambient_winding_collar hW hW0 hT hl hr hra hK hφ ha₀c ha₀ ha₀lim ht hO'o hO'c
    (by simpa only [Real.coe_toNNReal _ htI.1] using htL)
    (fun q hq => by simpa only [Real.coe_toNNReal _ htI.1,ProtectedChartGeometry.C] using hcl t htJ q (hδO hq))
    (by simpa only [Real.coe_toNNReal _ htI.1,ProtectedChartGeometry.C,O'] using (hhol t htJ).1.mono hδO)
    (fun q hq => by simpa only [Real.coe_toNNReal _ htI.1] using hδpos t ⟨htJ,htA⟩ q hq)
    z (by simpa only [Real.coe_toNNReal _ htI.1] using hzlive) (by simpa only [Real.coe_toNNReal _ htI.1] using htz)
  rw [p.canonical_eq hW hK ht] at h
  simpa only [Real.coe_toNNReal _ htI.1,G,E,Function.comp_apply] using h.symm

end IGBlueprint.Lib.N4_1
