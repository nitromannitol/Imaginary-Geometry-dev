import IGBlueprint.Lib.N4_1AmbientInitialAnchor
import IGBlueprint.Lib.N4_1AmbientSpatialWinding
import IGBlueprint.Lib.N4_1AmbientCompositeGeometry
import IGBlueprint.Lib.N4_1CompositePoint
import IGBlueprint.Lib.N4_1CompositeRealOrder
import IGBlueprint.Lib.N4_1TargetInverse
import InteractingSLE.Spec.Supplement.RelTransHull

/-! Normalize the actual spatial derivative branch on the protected
upper collar using the surviving original and transported endpoints. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 700000 in
theorem ProtectedChartGeometry.ambient_winding_collar (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hT : 0<T) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ)
    {a₀ : ℂ → ℝ} (ha₀c : ContinuousOn a₀ (H ∩ (Sec7.targetChange a) ⁻¹' Kᶜ))
    (ha₀ : ∀ z∈H ∩ (Sec7.targetChange a) ⁻¹' Kᶜ, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange a) z))
    (ha₀lim : Tendsto a₀ (𝓝[H] (l:ℂ)) (𝓝 0)) {t : ℝ≥0} (ht : t≤T)
    {O : Set ℂ} (hO : IsOpen O) (hOc : Convex ℝ O) (hlO : gmap W t l∈O)
    (hclear : ∀ z∈O, mobC a (fun u => W u) p.vk t z∉obstacle p.V K (p.C t))
    (hhol : DifferentiableOn ℂ (reflectMapOut (mapOut (obstacle p.V K (p.C t))) ∘ mobC a (fun u => W u) p.vk t) O)
    (hpositive : ∀ z∈O, 0<(deriv (reflectMapOut (mapOut (obstacle p.V K (p.C t))) ∘ mobC a (fun u => W u) p.vk t) z).re) :
    ∀ z∈H\fwdHull W t, gmap W t z∈O →
      (logDerivFwd p.U (p.s (p.C t)) (φ (Sec7.targetChange a z))).im+a₀ z-(logDerivFwd W t z).im =
      arg (deriv (canonicalChart a K (fun u => W u) t) (gmap W t z)) := by
  let F := reflectMapOut (mapOut (obstacle p.V K (p.C t))) ∘ mobC a (fun u => W u) p.vk t
  let ψ := φ ∘ Sec7.targetChange a
  let inv := fun z : ℂ => fwdMapInv W t (z-W t)
  let S := inv '' (O∩H)
  have htI : (t:ℝ)∈Icc 0 (T:ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩
  have hC := p.clock_mem htI
  have hs := p.s_nonneg _ hC
  have hsT := p.smono.monotoneOn hC ⟨hC.1.trans hC.2,le_rfl⟩ hC.2
  have hinv : ContinuousOn inv (O∩H) := by
    intro z hz
    have hH : z-(W t:ℂ)∈H := by
      change 0<(z-(W t:ℂ)).im
      rw [sub_im,ofReal_im,sub_zero]
      exact hz.2
    have hsub : ContinuousAt (fun q : ℂ => q-(W t:ℂ)) z := by fun_prop
    have hc : ContinuousAt (fun q : ℂ => fwdMapInv W t (q-(W t:ℂ))) z :=
      (RS.continuousAt_fwdMapInv hW hW0 t.coe_nonneg hH).comp (f:=fun q : ℂ => q-(W t:ℂ)) hsub
    exact hc.continuousWithinAt
  have hS : IsPreconnected S := (hOc.inter (convex_halfSpace_im_gt 0)).isPreconnected.image _ hinv
  have hpoint (z : ℂ) (hz : z∈O∩H) := actual_composite_point hW p.Vcont p.hTS p.pull p.Veq p.Vhull hφ
      (p.disjoint.mono subset_closure subset_closure) p.imageHull p.conjugation ht hz.2 (hclear z hz.1)
  have hSdom (z : ℂ) (hz : z∈S) : z∈H\fwdHull W t ∧ gmap W t z∈O ∧ Sec7.targetChange a z∉K ∧ ψ z∈H\fwdHull p.U (p.s (p.C t)) := by
    obtain ⟨q,hq,rfl⟩ := hz
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hpoint q hq
    exact ⟨h₁,h₂.symm ▸ hq.1,h₃,h₄⟩
  have hSinc : S⊆H ∩ (Sec7.targetChange a) ⁻¹' Kᶜ := fun z hz => ⟨(hSdom z hz).1.1,(hSdom z hz).2.2.1⟩
  have hψd (z : ℂ) (hz : z∈S) : DifferentiableAt ℂ ψ z := by
    have hH := (hSdom z hz).1.1
    have hzN : z≠(a:ℂ) := fun he => by have h : 0<z.im := hH; rw [he,ofReal_im] at h; exact (lt_irrefl _ h).elim
    exact (hφ.1.1.differentiableAt (hK.isOpen.mem_nhds ⟨Sec7.targetChange_mem_H p.pull.pos hH,(hSdom z hz).2.2.1⟩)).comp z
      (targetChange_differentiableAt hzN)
  have hgmap (z : ℂ) (hz : z∈S) : ContinuousAt (gmap W t) z :=
    (FwdHolo.hasDerivAt_fwdMap hW t.coe_nonneg (hSdom z hz).1).continuousAt.add continuousAt_const
  have hd (z : ℂ) (hz : z∈S) : ContinuousAt (fun z => deriv F (gmap W t z)) z :=
    ((hhol.deriv hO).continuousOn.continuousAt (hO.mem_nhds (hSdom z hz).2.1)).comp (hgmap z hz)
  have hchain (z : ℂ) (hz : z∈S) : deriv (fwdMap p.U (p.s (p.C t))) (ψ z)*deriv ψ z=deriv F (gmap W t z)*deriv (fwdMap W t) z := by
    have hH := (hSdom z hz).1.1
    have hzN : z≠(a:ℂ) := fun he => by have h : 0<z.im := hH; rw [he,ofReal_im] at h; exact (lt_irrefl _ h).elim
    have hnear : ∀ᶠ q in 𝓝 z, Sec7.targetChange a q∈H\K := (targetChange_differentiableAt hzN).continuousAt (hK.isOpen.mem_nhds ⟨Sec7.targetChange_mem_H p.pull.pos hH,(hSdom z hz).2.2.1⟩)
    exact p.ambient_deriv_read hW hφ ht (hSdom z hz).1 (hSdom z hz).2.2.1
      (hnear.mono fun _ h => h.2) (hψd z hz).hasDerivAt (hhol.differentiableAt (hO.mem_nhds (hSdom z hz).2.1)).hasDerivAt
  have hOld := isForwardSol_restrict p.leftFlow t.coe_nonneg htI.2
  have hlim : Tendsto (gmap W t) (𝓝[H] (l:ℂ)) (𝓝 (gmap W t l)) := by
    have h := (tendsto_fwdMap_of_isForwardSol_real hW hW0 t.coe_nonneg hOld).add (tendsto_const_nhds (x:=(W t:ℂ)))
    rw [←fwdMap_eq_of_isForwardSol hW hOld ⟨t.coe_nonneg,le_rfl⟩] at h
    exact h
  have hnearH : ∀ᶠ z in 𝓝[H] (l:ℂ), z∈H\fwdHull W t := by
    have hn := Supp8.RelTrans.notMem_closure_fwdHull_of_isForwardSol hW t.coe_nonneg hOld
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isClosed_closure.isOpen_compl.mem_nhds hn)] with z hz hn
    exact ⟨hz,fun he => hn (subset_closure he)⟩
  have hSnear : S∈𝓝[H] (l:ℂ) := by
    filter_upwards [hnearH,hlim.eventually (hO.mem_nhds hlO)] with z hz hzO
    have hzg : gmap W t z∈H := by change 0<(fwdMap W t z+(W t:ℂ)).im; rw [add_im,ofReal_im,add_zero]; exact FwdHolo.mapsTo_fwdMap hW t.coe_nonneg hz
    refine ⟨gmap W t z,⟨hzO,hzg⟩,?_⟩
    change fwdMapInv W t (fwdMap W t z+(W t:ℂ)-(W t:ℂ))=z
    rw [add_sub_cancel_right,RS.fwdMapInv_fwdMap hW hW0 t.coe_nonneg hz]
  obtain ⟨v,hNew⟩ := p.ambient_image_left_flow hW hW0 hT hl hr hra hK hφ
  simp only [Real.toNNReal_zero] at hNew
  have hNew' := isForwardSol_restrict hNew hs hsT
  have hψlim := (p.ambient_initial_left_limit hW hW0 hl hr hra hK hφ).1
  let b := (deriv F (gmap W t l)).re
  have hb : 0<b := hpositive _ hlO
  have hrealder : deriv F (gmap W t l)=(b:ℂ) := by
    have hreal : (gmap W t l).im=0 := by
      rw [gmap,fwdMap_eq_of_isForwardSol hW hOld ⟨t.coe_nonneg,le_rfl⟩,add_im,ofReal_im,add_zero]
      exact im_eq_zero_of_isForwardSol_real hW hOld ⟨t.coe_nonneg,le_rfl⟩
    have hbase : ((gmap W t l).re:ℂ)=gmap W t l := Complex.ext (by simp) (by simpa using hreal.symm)
    have hpole := (p.point_clear hW (hl.trans hr) hra hK hφ ht (q:=(gmap W t l).re)
      ⟨le_rfl,((canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 t htI).1.le.trans
        ((canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 t htI).2.le⟩).1
    have hpos := composite_real_deriv_pos p.pull.pos (p.obstacleHull _ hC) hO hclear (by rw [hbase]; exact hlO)
      (by rw [Real.toNNReal_coe]; exact hpole)
    simpa only [hbase,F,b] using hpos.2
  have hdlim := ((hhol.deriv hO).continuousOn.continuousAt (hO.mem_nhds hlO)).tendsto.comp hlim
  rw [hrealder] at hdlim
  have h := ambient_winding_spatial hW p.Ucont t.coe_nonneg hs hS
    (fun z hz => (hψd z hz).continuousAt.continuousWithinAt)
    (fun z hz => ⟨(hSdom z hz).1,(hSdom z hz).2.2.2⟩)
    (ha₀c.mono hSinc) (fun z hz => ha₀ z (hSinc hz)) (fun z hz => (hd z hz).continuousWithinAt)
    (fun z hz => mem_slitPlane_iff.2 (Or.inl (hpositive _ (hSdom z hz).2.1))) hchain hOld hNew' hSnear hψlim ha₀lim hb hdlim
  intro z hz hzO
  have hzg : gmap W t z∈H := by change 0<(fwdMap W t z+(W t:ℂ)).im; rw [add_im,ofReal_im,add_zero]; exact FwdHolo.mapsTo_fwdMap hW t.coe_nonneg hz
  have hzS : z∈S := by
    refine ⟨gmap W t z,⟨hzO,hzg⟩,?_⟩
    change fwdMapInv W t (fwdMap W t z+(W t:ℂ)-(W t:ℂ))=z
    rw [add_sub_cancel_right,RS.fwdMapInv_fwdMap hW hW0 t.coe_nonneg hz]
  rw [p.canonical_eq hW hK ht]
  exact h z hzS

end IGBlueprint.Lib.N4_1
