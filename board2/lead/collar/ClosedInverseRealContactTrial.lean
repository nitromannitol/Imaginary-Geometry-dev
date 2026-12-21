import IGBlueprint.Lib.N4_1ActiveImageBuffer
import InteractingSLE.Spec.Supplement.Aux10FullLocal

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open IGBlueprint InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

/-- The closed inverse at the image of a surviving real point has that
real point as its boundary value. -/
theorem closed_inverse_at_surviving_real {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0=0)
    {T : ℝ} (hT : 0≤T) {F : ℂ → ℂ} (hFe : EqOn F (fwdMapInv W T) H) (hFc : ContinuousOn F Hbar)
    {x y : ℝ} {u : ℝ → ℂ} (hu : IsForwardSol W x T u) (hy : fwdMap W T x=y) :
    F y=x := by
  have hyB : (y:ℂ)∈Hbar := by simp [Hbar]
  have hxcl : (x:ℂ)∈closure H := closure_H.symm ▸ mem_Hbar_of_im_eq_zero (ofReal_im x)
  haveI : NeBot (𝓝[H] (x:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 hxcl
  have hF : Tendsto F (𝓝[H] (y:ℂ)) (𝓝 (F y)) := (hFc _ hyB).mono QuantumZipper.H_subset_Hbar
  have hf := tendsto_fwdMap_of_isForwardSol_real hW hW0 hT hu
  rw [←fwdMap_eq_of_isForwardSol hW hu ⟨hT,le_rfl⟩,hy] at hf
  have hclear := Supp8.RelTrans.notMem_closure_fwdHull_of_isForwardSol hW hT hu
  have hnear : ∀ᶠ z in 𝓝[H] (x:ℂ), z∈H\fwdHull W T := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isClosed_closure.isOpen_compl.mem_nhds hclear)] with z hz hc
    exact ⟨hz,fun h => hc (subset_closure h)⟩
  have hf' : Tendsto (fwdMap W T) (𝓝[H] (x:ℂ)) (𝓝[H] (y:ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hf,hnear.mono fun _ h => FwdHolo.mapsTo_fwdMap hW hT h⟩
  have h := hF.comp hf'
  have hid : Tendsto id (𝓝[H] (x:ℂ)) (𝓝 (F y)) := by
    refine h.congr' ?_
    filter_upwards [hnear] with z hz
    change F (fwdMap W T z)=z
    rw [hFe (FwdHolo.mapsTo_fwdMap hW hT hz),RS.fwdMapInv_fwdMap hW hW0 hT hz]
  exact tendsto_nhds_unique hid (tendsto_id.mono_left nhdsWithin_le_nhds)

theorem inverse_real_anchor_interval {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0=0)
    {T : ℝ} (hT : 0≤T) {F : ℂ → ℂ} (hFe : EqOn F (fwdMapInv W T) H) (hFc : ContinuousOn F Hbar)
    {l r y : ℝ} (hl : l<0) (hr : 0<r)
    (hleft : ∀ z≤l, (z:ℂ)∉closure (fwdHull W T))
    (hright : ∀ z≥r, (z:ℂ)∉closure (fwdHull W T)) :
    (¬∃ z≤l, F y=(z:ℂ)) → (¬∃ z≥r,F y=(z:ℂ)) →
      y∈Ioo (fwdMap W T l).re (fwdMap W T r).re := by
  intro hL hR
  constructor
  · by_contra! h
    obtain ⟨z,hz,⟨u,hu⟩,he⟩ := Aux10.exists_eq_of_le hW hW0 hT hl hleft h
    exact hL ⟨z,hz,closed_inverse_at_surviving_real hW hW0 hT hFe hFc hu he⟩
  · by_contra! h
    obtain ⟨z,hz,⟨u,hu⟩,he⟩ := Aux10.exists_eq_of_ge hW hW0 hT hr hright h
    exact hR ⟨z,hz,closed_inverse_at_surviving_real hW hW0 hT hFe hFc hu he⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.closed_inverse_at_surviving_real
#print axioms IGBlueprint.Lib.N4_1.inverse_real_anchor_interval
