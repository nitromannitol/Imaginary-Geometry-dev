import IGBlueprint.Lib.N4_1AmbientProtectedWinding
import IGBlueprint.Lib.N4_1AmbientProtectedJump
import IGBlueprint.Lib.N4_1AmbientCompositeGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 900000 in
/-- At the closed protected stop the actual uncentered transition has
positive real derivative on a single collar of the entire protected
real interval, with the calibrated winding and all shared jump limits. -/
theorem ProtectedChartGeometry.terminal_collar_data {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ}
    {K : Set ℂ} {φ : ℂ → ℂ} (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hT : 0<T) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ)
    {a₀ : ℂ → ℝ} (ha₀c : ContinuousOn a₀ (H∩(Sec7.targetChange a)⁻¹' Kᶜ))
    (ha₀ : ∀ z∈H∩(Sec7.targetChange a)⁻¹' Kᶜ, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange a) z))
    (ha₀lim : Tendsto a₀ (𝓝[H] (l:ℂ)) (𝓝 0)) :
    let B := Icc (gmap W T l).re (gmap W T r).re
    let G := canonicalChart a K (fun u => W u) T
    let F := fun z : ℂ => fwdMapInv W T (z-W T)
    (∀ v∈B, (G (v:ℂ)).im=0) ∧
    (∀ x∈B, ∀ᶠ y in 𝓝[H] (x:ℂ), F y∈H\fwdHull W T ∧
      gmap W T (F y)=y ∧ Sec7.targetChange a (F y)∉K ∧ G y∈H) ∧
    (∀ x∈B, Tendsto (fun y =>
      (logDerivFwd p.U (p.s (p.C T)) (φ (Sec7.targetChange a (F y)))).im+
        a₀ (F y)-(logDerivFwd W T (F y)).im) (𝓝[H] (x:ℂ)) (𝓝 0)) ∧
    ∀ x∈B, ∀ v∈B, Tendsto (fun y => arg (G y-G (v:ℂ))-arg (y-v)) (𝓝[H] (x:ℂ)) (𝓝 0) := by
  intro B G F
  let I := Icc (0:ℝ) (T:ℝ)
  let E := fun t => obstacle p.V K (p.C t)
  let Q := fun t => reflectMapOut (mapOut (E t)) ∘ mobC a (fun u => W u) p.vk t
  have hTI : (T:ℝ)∈I := ⟨T.coe_nonneg,le_rfl⟩
  obtain ⟨ε,hε,η,hη,hO,hOc,hint,hhol,hQc,hQd,hQdd,hcl⟩ := actual_local_composite_chart
    hW p.Vcont p.Vzero p.Ucont (hl.trans hr) hra p.hTS p.pull p.Veq p.Vhull p.leftFlow p.rightFlow
    p.anchorFlow p.targetLeft p.targetRight hK hφ p.disjoint p.scont p.s_nonneg p.imageHull p.conjugation
    p.δpos p.clearance (t:=T) le_rfl
  let J := I∩closedBall (T:ℝ) ε
  let C := Complex.ofReal '' B
  let O := thickening η C
  have hTJ : (T:ℝ)∈J := ⟨hTI,mem_closedBall_self hε.le⟩
  have hCc : IsCompact C := isCompact_Icc.image Complex.continuous_ofReal
  have hCc' : Convex ℝ C := (convex_Icc _ _).linear_image Complex.ofRealCLM.toLinearMap
  have heq : G=Q T := p.canonical_eq hW hK le_rfl
  have hpole (x : ℝ) (hx : x∈B) : x≠p.vk T := (p.point_clear hW (hl.trans hr) hra hK hφ le_rfl hx).1
  have hEH := p.obstacleHull _ (p.clock_mem hTI)
  have hreal (x : ℝ) (hx : x∈B) : Q T (x:ℂ)=((Q T (x:ℂ)).re:ℂ) := by
    have h := composite_real_point p.pull.pos hEH hO (hcl T hTJ) (hint ⟨x,hx,rfl⟩) (by simpa only [Real.toNNReal_coe] using hpole x hx)
    change (Q T (x:ℂ)).im=0 at h
    exact Complex.ext (by simp) (by rw [h,ofReal_im])
  have hmono : StrictMonoOn (fun x : ℝ => (Q T (x:ℂ)).re) B :=
    composite_real_strictMonoOn p.pull.pos hEH hO (hcl T hTJ) (fun x hx => hint ⟨x,hx,rfl⟩) (fun x hx => by simpa only [Real.toNNReal_coe] using hpole x hx) (hhol T hTJ).1
  have hder (x : ℝ) (hx : x∈B) := composite_real_deriv_pos p.pull.pos hEH hO (hcl T hTJ)
    (hint ⟨x,hx,rfl⟩) (by simpa only [Real.toNNReal_coe] using hpole x hx)
  have hpos (y : ℂ) (hy : y∈C) : 0<(deriv (Q T) y).re := by
    obtain ⟨x,hx,rfl⟩ := hy
    exact (hder x hx).1
  obtain ⟨A,hAo,hTA,δ,hδ,hδO,hδpos⟩ := ambient_positive_collar hTJ hO hCc hint (d:=fun t => deriv (Q t)) hQd hpos
  let O' := thickening δ C
  have hO'o : IsOpen O' := isOpen_thickening
  have hO'c : Convex ℝ O' := hCc'.thickening δ
  have hleftB : gmap W T l∈C := by
    have hr₀ : (gmap W T l).im=0 := by
      rw [gmap,fwdMap_eq_of_isForwardSol hW p.leftFlow hTI,add_im,ofReal_im,add_zero]
      exact im_eq_zero_of_isForwardSol_real hW p.leftFlow hTI
    exact ⟨(gmap W T l).re,⟨le_rfl,((canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 T hTI).1.le.trans
      ((canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 T hTI).2.le⟩,
      Complex.ext (by simp) (by simpa using hr₀.symm)⟩
  have hpoint (z : ℂ) (hz : z∈O∩H) := actual_composite_point hW p.Vcont p.hTS p.pull p.Veq p.Vhull hφ
    (p.disjoint.mono subset_closure subset_closure) p.imageHull p.conjugation (t:=T) le_rfl hz.2 (hcl T hTJ z hz.1)
  have hnear (x : ℝ) (hx : x∈B) : ∀ᶠ z in 𝓝[H] (x:ℂ), z∈O'∩H := by
    filter_upwards [nhdsWithin_le_nhds (hO'o.mem_nhds (self_subset_thickening hδ C ⟨x,hx,rfl⟩)),self_mem_nhdsWithin] with z hz hH
    exact ⟨hz,hH⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv
    rw [heq,hreal v hv,ofReal_im]
  · intro x hx
    filter_upwards [hnear x hx] with y hy
    obtain ⟨hFy,hgy,hK',hU,hG'⟩ := hpoint y ⟨hδO hy.1,hy.2⟩
    have hGy := (ambient_composite_upper p.pull.pos hEH).1 ⟨hy.2,hcl T hTJ y (hδO hy.1)⟩
    exact ⟨hFy,hgy,hK',by rw [heq]; exact hGy⟩
  · intro x hx
    have he : Tendsto (fun z => deriv (Q T) z) (𝓝[H] (x:ℂ)) (𝓝 (deriv (Q T) (x:ℂ))) := by
      have hc := ((hhol T hTJ).1.deriv hO).continuousOn.continuousAt (hO.mem_nhds (hint ⟨x,hx,rfl⟩))
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have harg := (continuousAt_arg (mem_slitPlane_iff.2 (Or.inl (hder x hx).1))).tendsto.comp he
    rw [(hder x hx).2,arg_ofReal_of_nonneg (hder x hx).1.le] at harg
    apply harg.congr'
    filter_upwards [hnear x hx] with z hz
    obtain ⟨hzlive,hzg,_,_,_⟩ := hpoint z ⟨hδO hz.1,hz.2⟩
    have h := p.ambient_winding_collar hW hW0 hT hl hr hra hK hφ ha₀c ha₀ ha₀lim
      (t:=T) le_rfl hO'o hO'c (self_subset_thickening hδ C hleftB)
      (fun z hz => hcl T hTJ z (hδO hz))
      ((hhol T hTJ).1.mono hδO) (fun z hz => hδpos T ⟨hTJ,hTA⟩ z hz)
      (F z) hzlive (by rw [hzg]; exact hz.1)
    change (logDerivFwd p.U (p.s (p.C T)) (φ (Sec7.targetChange a (F z)))).im+
      a₀ (F z)-(logDerivFwd W T (F z)).im=arg (deriv G (gmap W T (F z))) at h
    rw [heq,hzg] at h
    exact h.symm
  · intro x hx v hv
    obtain ⟨b,hb,he⟩ := positive_wall_slope hreal hmono hv hx ⟨_,(hder v hv).1,(hder v hv).2⟩
    have hdc := ambient_dslope_continuousOn hO hOc (f:=Q) (fun t ht => (hhol t ht).1) hQd
    have hcv := hdc (T,((v:ℂ),(x:ℂ))) ⟨hTJ,hint ⟨v,hv,rfl⟩,hint ⟨x,hx,rfl⟩⟩
    have hprod : Tendsto (fun z : ℂ => ((T:ℝ),((v:ℂ),z))) (𝓝[H] (x:ℂ)) (𝓝 (T,((v:ℂ),(x:ℂ)))) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
    have hmaps : ∀ᶠ z in 𝓝[H] (x:ℂ), ((T:ℝ),((v:ℂ),z))∈J×ˢ(O×ˢO) :=
      (hnear x hx).mono fun z hz => ⟨hTJ,hint ⟨v,hv,rfl⟩,hδO hz.1⟩
    have hlim := hcv.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hprod,hmaps⟩)
    change Tendsto (fun z => dslope (Q T) (v:ℂ) z) (𝓝[H] (x:ℂ)) (𝓝 (dslope (Q T) (v:ℂ) x)) at hlim
    rw [he] at hlim
    have hupper : ∀ᶠ z in 𝓝[H] (x:ℂ), (v:ℂ).im<z.im ∧ (Q T (v:ℂ)).im<(Q T z).im := by
      filter_upwards [hnear x hx] with z hz
      have hU := (ambient_composite_upper p.pull.pos hEH).1 ⟨hz.2,hcl T hTJ z (hδO hz.1)⟩
      rw [ofReal_im,hreal v hv,ofReal_im]
      exact ⟨hz.2,hU⟩
    rw [heq]
    exact ambient_shared_jump_limit (f:=fun _ => Q T) (v:=fun _ => (v:ℂ)) (z:=id) hb hlim hupper


set_option maxHeartbeats 900000 in
/-- At the closed protected stop the actual uncentered transition has
positive real derivative on a single collar of the entire protected
real interval, with the calibrated winding and all shared jump limits. -/
theorem ProtectedChartGeometry.terminal_collar_limits {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ}
    {K : Set ℂ} {φ : ℂ → ℂ} (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hT : 0<T) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ)
    {a₀ : ℂ → ℝ} (ha₀c : ContinuousOn a₀ (H∩(Sec7.targetChange a)⁻¹' Kᶜ))
    (ha₀ : ∀ z∈H∩(Sec7.targetChange a)⁻¹' Kᶜ, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange a) z))
    (ha₀lim : Tendsto a₀ (𝓝[H] (l:ℂ)) (𝓝 0)) :
    let B := Icc (gmap W T l).re (gmap W T r).re
    let G := canonicalChart a K (fun u => W u) T
    let F := fun z : ℂ => fwdMapInv W T (z-W T)
    (∀ x∈B, Tendsto (fun y =>
      (logDerivFwd p.U (p.s (p.C T)) (φ (Sec7.targetChange a (F y)))).im+
        a₀ (F y)-(logDerivFwd W T (F y)).im) (𝓝[H] (x:ℂ)) (𝓝 0)) ∧
    ∀ x∈B, ∀ v∈B, Tendsto (fun y => arg (G y-G (v:ℂ))-arg (y-v)) (𝓝[H] (x:ℂ)) (𝓝 0) := by
  intro B G F
  exact (p.terminal_collar_data hW hW0 hT hl hr hra hK hφ ha₀c ha₀ ha₀lim).2.2

end IGBlueprint.Lib.N4_1
