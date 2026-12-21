import IGBlueprint.Lib.N4_1Mean
import IGBlueprint.Lib.N4_1RealForwardClosed
import IGBlueprint.Lib.N4_1SurvivingRewordHeights

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open IGBlueprint InteractingSLE QuantumZipper
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand

/-- At a surviving real point away from the original marks, the actual
restarted mean minus the Loewner winding tends to its original height. -/
theorem surviving_real_mean_limit (q : ℝ) (a : Stage) (w : Word) {s : ℝ≥0}
    (hs : 0<s) (hW : Continuous a.W) (hW0 : a.W 0=0)
    (hLc : ∀ i, Continuous (a.toDrive.left w i)) (hRc : ∀ j, Continuous (a.toDrive.right w j))
    (hL : ∀ i, ClosedForce (fun r : ℝ => a.W r.toNNReal) (fun r => a.toDrive.left w i r.toNNReal) s)
    (hR : ∀ i, ClosedForce (fun r : ℝ => a.W r.toNNReal) (fun r => a.toDrive.right w i r.toNNReal) s)
    (hL0 : ∀ i, a.toDrive.left w i 0=w.xL i) (hR0 : ∀ i, a.toDrive.right w i 0=w.xR i)
    {x : ℝ} (hx : x∉w.marks) {u : ℝ → ℂ}
    (hu : IsForwardSol (fun r : ℝ => a.W r.toNNReal) x s u) :
    let W := fun r : ℝ => a.W r.toNNReal
    Tendsto (fun z => (a.reword w s).mean q (fwdMap W s z)-chi q*(logDerivFwd W s z).im)
      (𝓝[H] (x:ℂ)) (𝓝 (w.heights q x)) := by
  intro W
  let V := fun r => (u r).re+W r
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hWz : W 0=0 := by simpa [W] using hW0
  have hx₀ : x≠0 := fun h => hx (by rw [h]; exact mem_insert _ _)
  obtain ⟨hVc,hV,hV0,hSafe,hSide⟩ := real_forward_closed hWc hWz (NNReal.coe_pos.2 hs) hx₀ hu
  change V 0=x at hV0
  have hLne (i : Fin w.left.length) : V 0≠a.toDrive.left w i ((0:ℝ).toNNReal) := by
    rw [hV0,Real.toNNReal_zero,hL0]
    intro h
    exact hx (Or.inr (Or.inl ⟨i,h.symm⟩))
  have hRne (i : Fin w.right.length) : V 0≠a.toDrive.right w i ((0:ℝ).toNNReal) := by
    rw [hV0,Real.toNNReal_zero,hR0]
    intro h
    exact hx (Or.inr (Or.inr ⟨i,h.symm⟩))
  have hsg : V s-W s<0 ↔ V 0<0 := by rw [hV0]; exact hSide s ⟨s.coe_nonneg,le_rfl⟩
  obtain ⟨hheight,hmark⟩ := surviving_force_heights hWc hVc hV hSafe
    (fun i => ((hLc i).comp continuous_real_toNNReal).continuousOn)
    (fun i => ((hRc i).comp continuous_real_toNNReal).continuousOn)
    hL hR hLne hRne w.ρL w.ρR q (r:=(s:ℝ)) ⟨s.coe_nonneg,le_rfl⟩ hWz hsg
  have hVs : V s-W s=(u s).re := add_sub_cancel_right _ _
  change forceBoundaryData q w.ρL w.ρR
    (fun i => a.toDrive.left w i (s:ℝ).toNNReal-W s) (fun i => a.toDrive.right w i (s:ℝ).toNNReal-W s) (V s-W s)=
    forceBoundaryData q w.ρL w.ρR (fun i => a.toDrive.left w i (0:ℝ).toNNReal) (fun i => a.toDrive.right w i (0:ℝ).toNNReal) (V 0) at hheight
  rw [hVs,hV0] at hheight
  rw [hVs] at hmark
  simp only [Function.comp_apply,Real.toNNReal_coe,Real.toNNReal_zero,hL0,hR0,W] at hheight hmark
  have hheight' : (a.reword w s).heights q (u s).re=w.heights q x := by
    rw [reword_boundary_data]
    exact hheight
  have hmark' : (u s).re∉(a.reword w s).marks := by rw [reword_boundary_marks]; exact hmark
  have hU : Tendsto (fwdMap W s) (𝓝[H] (x:ℂ)) (𝓝[H] ((u s).re:ℂ)) := by
    have h := tendsto_fwdMap_of_isForwardSol_real hWc hWz s.coe_nonneg hu
    have hre : ((u s).re:ℂ)=u s :=
      Complex.ext (by simp) (by simpa using (im_isForwardSol_real hWc s.coe_nonneg hu s ⟨s.coe_nonneg,le_rfl⟩).symm)
    rw [←hre] at h
    have hclear := Supp8.RelTrans.notMem_closure_fwdHull_of_isForwardSol hWc s.coe_nonneg hu
    refine tendsto_nhdsWithin_iff.2 ⟨h,?_⟩
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isClosed_closure.isOpen_compl.mem_nhds hclear)] with z hz hzc
    exact FwdHolo.mapsTo_fwdMap hWc s.coe_nonneg ⟨hz,fun h => hzc (subset_closure h)⟩
  have hmu := ((mean_ext (a.reword w s) q).2.2 _ hmark').comp hU
  change Tendsto ((a.reword w s).mean q ∘ fwdMap W s) (𝓝[H] (x:ℂ)) (𝓝 ((a.reword w s).heights q (u s).re)) at hmu
  rw [hheight'] at hmu
  have hw := (Sec6.tendsto_im_logDerivFwd_of_isForwardSol_real hWc s.coe_nonneg hu).const_mul (chi q)
  simpa only [Function.comp_apply,mul_zero,sub_zero] using hmu.sub hw

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.surviving_real_mean_limit
