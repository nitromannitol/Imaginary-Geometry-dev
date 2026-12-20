import IGBlueprint.Lib.N4_1ProtectedForceTransport
import IGBlueprint.Lib.N4_1RealEndpointFlow

/-! Transporting a surviving endpoint of the protected real interval
produces an actual surviving real solution in the image evolution.
It serves as the normalization point for the derivative argument. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

theorem ambient_real_forward_of_primitive {U V : ℝ → ℝ} {S : ℝ} (hS : 0≤S)
    (hU : Continuous U) (hi : IntervalIntegrable (fun u => 2/(V u-U u)) volume 0 S)
    (he : ∀ u∈Icc 0 S, V u=V 0+∫ x in (0:ℝ)..u,2/(V x-U x))
    (hne : ∀ u∈Icc 0 S, U u≠V u) :
    IsForwardSol U (V 0:ℂ) S (fun u => ((V u-U u:ℝ):ℂ)) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le hS] at hc
  have hV : ContinuousOn V (Icc 0 S) := (continuousOn_const.add hc).congr (fun u hu => he u hu)
  refine ⟨Complex.continuous_ofReal.comp_continuousOn (hV.sub hU.continuousOn),?_⟩
  intro u hu
  refine ⟨Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (hne u hu).symm),?_⟩
  have hint : (∫ x in (0:ℝ)..u, (2:ℂ)/((V x-U x:ℝ):ℂ)) = ((∫ x in (0:ℝ)..u,2/(V x-U x):ℝ):ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun x hx => by push_cast; rfl
  change ((V u-U u:ℝ):ℂ) = _
  rw [hint,←ofReal_sub,←ofReal_add,he u hu]
  push_cast
  ring

set_option maxHeartbeats 700000 in
theorem ProtectedChartGeometry.ambient_image_left_flow (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hT : 0<T) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ) :
    let F := fun t : ℝ => canonicalChart a K (fun u => W u) t.toNNReal
    ∃ u, IsForwardSol p.U ((F 0 (l:ℂ)).re:ℂ) (p.s (p.C T)) u := by
  intro F
  let I := Icc (0:ℝ) (T:ℝ)
  let X := fun t : ℝ => (gmap W (min t.toNNReal T:ℝ≥0) l).re
  let X₀ := fun t : ℝ => (gmap W t l).re
  obtain ⟨hXc,hn,hint,he⟩ := real_endpoint_flow hW T.coe_nonneg p.leftFlow
  have hXeq : ∀ t∈I, X t=X₀ t := fun t ht => by
    simp only [X,X₀,min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2),Real.coe_toNNReal _ ht.1]
  have hXcont : Continuous X := hXc.comp_continuous
    (NNReal.continuous_coe.comp (continuous_real_toNNReal.min continuous_const))
    (fun t => ⟨NNReal.coe_nonneg _,NNReal.coe_le_coe.2 (min_le_right _ _)⟩)
  have hX0 : X 0=l := by
    rw [hXeq 0 ⟨le_rfl,T.coe_nonneg⟩]
    change (fwdMap W 0 (l:ℂ)+(W 0:ℂ)).re=l
    rw [fwdMap_eq_of_isForwardSol hW p.leftFlow ⟨le_rfl,T.coe_nonneg⟩]
    have h := (p.leftFlow.2 0 ⟨le_rfl,T.coe_nonneg⟩).2
    simp only [intervalIntegral.integral_same,add_zero] at h
    rw [h]
    simp
  have hXbounds : ∀ t∈I, X t∈Icc (gmap W t l).re (gmap W t r).re := by
    intro t ht
    rw [hXeq t ht]
    exact ⟨le_rfl,((canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 t ht).1.le.trans
      ((canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 t ht).2.le⟩
  have hXleft : ∀ t∈I, X t<W t := fun t ht => by
    rw [hXeq t ht]
    exact ((canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 t ht).1
  have hXi : IntervalIntegrable (fun u => 2/(X u-W u)) volume 0 T := hint.congr fun u hu => by
    rw [uIoc_of_le T.coe_nonneg] at hu
    rw [hXeq u ⟨hu.1.le,hu.2⟩]
  have hXe : ∀ t∈I, X t=X 0+∫ u in (0:ℝ)..t,2/(X u-W u) := by
    intro t ht
    rw [hXeq t ht,hX0]
    change (gmap W t l).re = _
    have he₀ := he t ht
    dsimp only at he₀
    rw [he₀]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    change 2/(X₀ u-W u)=2/(X u-W u)
    rw [hXeq u ⟨hu.1,hu.2.trans ht.2⟩]
  have hforce : ClosedForce W X T := closed_force (NNReal.coe_pos.2 hT) hXcont.continuousOn
    (fun t ht => hXi.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le T.coe_nonneg]; exact Icc_subset_Icc_right ht.2.le))
    (fun t ht => hXe t (Ico_subset_Icc_self ht))
    (Or.inl fun t ht => (hXleft t (Ico_subset_Icc_self ht)).le)
    (Eventually.of_forall fun t ht => (hXleft t (Ioo_subset_Icc_self ht)).ne')
  obtain ⟨hread,hint',he',_⟩ := p.transport_mark hW hW0 hl hr hra hK hφ hXcont hXbounds hforce
  let s := p.s ∘ p.C
  let V := fun u => chartImageForces T s F (fun t (_ : Unit) => X t) u ()
  have hs0 : s 0=0 := by change p.s (p.C 0)=0; rw [show p.C 0=0 from clk_zero _,p.szero]
  have hsc : ContinuousOn s I := p.scont.comp ((p.pull.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 p.hTS)).isRate p.pull.pos).continuousOn_clk
    (fun t ht => p.clock_mem ht)
  have hsT : (0:ℝ) ≤ s (T:ℝ) := by
    change 0 ≤ p.s (p.C T)
    exact p.s_nonneg _ (p.clock_mem (t:=(T:ℝ)) ⟨T.coe_nonneg,le_rfl⟩)
  have hVne : ∀ u∈Icc 0 (s T), p.U u≠V u := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc T.coe_nonneg hsc (by rwa [hs0] : u∈Icc (s 0) (s T))
    have hdriver := (p.clock_read hW hW0 hl hr hra hK hφ).2.2.2.1 t ht
    have hne := (p.contact hW hW0 hl hr hra hK hφ hXcont hXbounds).2.1 t ht (hXleft t ht).ne'
    intro heq
    exact hne (by rw [hdriver.1,hread t ht]; exact congrArg Complex.ofReal heq)
  have hV0 : V 0=(F 0 (l:ℂ)).re := by
    have h := congrArg Complex.re (hread 0 ⟨le_rfl,T.coe_nonneg⟩)
    change (F 0 (X 0:ℂ)).re=V (s 0) at h
    rw [hs0,hX0] at h
    exact h.symm
  refine ⟨fun u => ((V u-p.U u:ℝ):ℂ),?_⟩
  rw [← hV0]
  exact ambient_real_forward_of_primitive hsT p.Ucont hint' he' hVne

end IGBlueprint.Lib.N4_1
