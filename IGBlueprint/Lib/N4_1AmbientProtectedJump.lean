import IGBlueprint.Lib.N4_1AmbientProtectedPoint
import IGBlueprint.Lib.N4_1AmbientSwallowCenter
import IGBlueprint.Lib.N4_1AmbientJumpLimit
import IGBlueprint.Lib.N4_1RealBranch
import IGBlueprint.Lib.N4_1CompositeRealOrder
import IGBlueprint.Lib.N4_1ProtectedChartContact

/-! Every retained real mark has the same vanishing jump discrepancy
at a swallowed point, including when the mark meets the driver. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
open N2_2Green
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 700000 in
theorem ProtectedChartGeometry.ambient_shared_jump (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ) {X : ℝ → ℝ} (hXc : Continuous X)
    (hX : ∀ t∈Icc 0 (T:ℝ), X t∈Icc (gmap W t l).re (gmap W t r).re)
    {z : ℂ} (hz : z∈H) (hzK : Sec7.targetChange a z∉K) {σ : ℝ}
    (hσ : swallowTime W z=ENNReal.ofReal σ) (hσT : σ≤T) :
    let F := fun t : ℝ => canonicalChart a K (fun u => W u) t.toNNReal
    Tendsto (fun t => arg (F t (gmap W t z)-F t (X t:ℂ))-arg (gmap W t z-(X t:ℂ))) (𝓝[<] σ) (𝓝 0) := by
  intro F
  have hσpos : 0<σ := by
    have h := swallowTime_pos hW hz
    rw [hσ] at h
    exact ENNReal.ofReal_pos.1 h
  have hσI : σ∈Icc 0 (T:ℝ) := ⟨hσpos.le,hσT⟩
  let E := fun t => obstacle p.V K (p.C t)
  let G := fun t => reflectMapOut (mapOut (E t)) ∘ mobC a (fun u => W u) p.vk t
  let A := fun t => gmap W t z
  let I := Icc (0:ℝ) (T:ℝ)
  let L := 𝓝[<] σ
  have hG (t : ℝ) (ht : t∈I) : F t=G t := by
    simpa only [F,G,E,Real.coe_toNNReal _ ht.1] using p.canonical_eq hW hK (Real.toNNReal_le_iff_le_coe.2 ht.2)
  have hI : ∀ᶠ t in L, t∈I := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hσpos),self_mem_nhdsWithin] with t ht0 htσ
    exact ⟨ht0.le,htσ.le.trans hσT⟩
  have hA : Tendsto A L (𝓝 (W σ:ℂ)) := by
    have h := (ambient_centered_tendsto_swallow hW hz hσ).add
      ((Complex.continuous_ofReal.comp hW).continuousAt.tendsto.mono_left (show L≤𝓝 σ from nhdsWithin_le_nhds))
    simpa only [A,gmap,Function.comp_apply,zero_add,L] using h
  have hXlim : Tendsto (fun t => (X t:ℂ)) L (𝓝 (X σ:ℂ)) :=
    (Complex.continuous_ofReal.comp hXc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hσn : σ.toNNReal≤T := Real.toNNReal_le_iff_le_coe.2 hσT
  obtain ⟨ε,hε,η,hη,hO,hOc,hint,hhol,hGc,hGd,hGdd,hcl⟩ := actual_local_composite_chart
    hW p.Vcont p.Vzero p.Ucont (hl.trans hr) hra p.hTS p.pull p.Veq p.Vhull p.leftFlow p.rightFlow
    p.anchorFlow p.targetLeft p.targetRight hK hφ p.disjoint p.scont p.s_nonneg p.imageHull p.conjugation
    p.δpos p.clearance hσn
  simp only [Real.coe_toNNReal _ hσpos.le] at hO hOc hint hhol hGc hGd hGdd hcl
  let J := I ∩ closedBall σ ε
  let O := thickening η (Complex.ofReal '' Icc (gmap W σ l).re (gmap W σ r).re)
  let B := Icc (gmap W σ l).re (gmap W σ r).re
  have hσJ : σ∈J := ⟨hσI,mem_closedBall_self hε.le⟩
  have hWσ : W σ∈B := Ioo_subset_Icc_self ((canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 σ hσI)
  have hXσ : X σ∈B := hX σ hσI
  have hWO : (W σ:ℂ)∈O := hint ⟨W σ,hWσ,rfl⟩
  have hXO : (X σ:ℂ)∈O := hint ⟨X σ,hXσ,rfl⟩
  have hpole (x : ℝ) (hx : x∈B) : x≠p.vk σ.toNNReal := by
    have he := (p.point_clear hW (hl.trans hr) hra hK hφ hσn (q:=x) (by simpa only [Real.coe_toNNReal _ hσpos.le] using hx)).1
    exact he
  have hclear := hcl σ hσJ
  have hEH := p.obstacleHull _ (p.clock_mem hσI)
  have hreal (x : ℝ) (hx : x∈B) : G σ (x:ℂ)=((G σ (x:ℂ)).re:ℂ) := by
    have h := composite_real_point p.pull.pos hEH hO hclear (hint ⟨x,hx,rfl⟩) (hpole x hx)
    change (G σ (x:ℂ)).im=0 at h
    exact Complex.ext (by simp) (by simpa only [ofReal_im] using h)
  have hmono : StrictMonoOn (fun x : ℝ => (G σ (x:ℂ)).re) B :=
    composite_real_strictMonoOn p.pull.pos hEH hO hclear (fun x hx => hint ⟨x,hx,rfl⟩) hpole (hhol σ hσJ).1
  have hder := composite_real_deriv_pos p.pull.pos hEH hO hclear hXO (hpole _ hXσ)
  obtain ⟨b,hb,he⟩ := positive_wall_slope hreal hmono hXσ hWσ ⟨_,hder.1,hder.2⟩
  have hJ : ∀ᶠ t in L, t∈J := hI.and (nhdsWithin_le_nhds (closedBall_mem_nhds _ hε))
  have hO1 := hXlim.eventually (hO.mem_nhds hXO)
  have hO2 := hA.eventually (hO.mem_nhds hWO)
  have hd := ambient_dslope_continuousOn hO hOc (f:=G) (fun u hu => (hhol u hu).1) hGd
  have hprod : Tendsto (fun t => (t,(X t:ℂ),A t)) L (𝓝 (σ,(X σ:ℂ),(W σ:ℂ))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (hXlim.prodMk_nhds hA)
  have hdc : ContinuousWithinAt (fun p : ℝ × (ℂ × ℂ) => dslope (G p.1) p.2.1 p.2.2) (J ×ˢ (O ×ˢ O)) (σ,(X σ:ℂ),(W σ:ℂ)) := hd _ ⟨hσJ,hXO,hWO⟩
  have hdslope := hdc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hprod,hJ.and (hO1.and hO2)⟩)
  change Tendsto (fun t => dslope (G t) (X t:ℂ) (A t)) L (𝓝 (dslope (G σ) (X σ:ℂ) (W σ:ℂ))) at hdslope
  rw [he] at hdslope
  have hcontact := p.contact hW hW0 hl hr hra hK hφ hXc hX
  have hupper : ∀ᶠ t in L, (X t:ℂ).im<(A t).im ∧ (G t (X t:ℂ)).im<(G t (A t)).im := by
    filter_upwards [hI,self_mem_nhdsWithin] with t ht htσ
    have hzlive : z∈H\fwdHull W t := mem_compl_hull hz (by rw [hσ,ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1]; exact htσ)
    have htn : t.toNNReal≤T := Real.toNNReal_le_iff_le_coe.2 ht.2
    have hD := p.ambient_point_domain hW hK htn (by simpa only [Real.coe_toNNReal _ ht.1] using hzlive) hzK
    simp only [Real.coe_toNNReal _ ht.1] at hD
    have hU := (ambient_composite_upper p.pull.pos (p.obstacleHull _ (p.clock_mem ht))).1 hD
    have hR := hcontact.2.2.1 t ht
    change (F t (X t:ℂ)).im=0 at hR
    rw [hG t ht] at hR
    exact ⟨by rw [ofReal_im]; exact hD.1,by rw [hR]; exact hU⟩
  apply (ambient_shared_jump_limit hb hdslope hupper).congr'
  filter_upwards [hI] with t ht
  rw [hG t ht]

end IGBlueprint.Lib.N4_1
