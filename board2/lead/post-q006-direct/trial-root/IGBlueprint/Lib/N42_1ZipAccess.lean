import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N4_6PrefixGeom

/-! At every positive closed horizon the selected inverse chart maps
the interior injectively into the actual surviving component. No point
of that image lies in the complete recorded local trace, even at the
natural lifetime. -/

set_option autoImplicit false
noncomputable section
open Set Topology QuantumZipper InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ZipAccess

/-- Rewrite the actual closed track in real capacity coordinates. -/
theorem track_eq_real_image (a : Stage) (T : ℝ≥0) :
    (fun t : ℝ=>a.η t.toNNReal) '' Icc 0 (T:ℝ)=a.track T := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t.toNNReal,⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨(t:ℝ),⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩,by simp⟩

/-- All interior points of the selected closed inverse are fresh in its
own actual local chart, and its interior is injective. -/
theorem zip_access {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0=0)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life) :
    MapsTo (a.zipChart T) half half ∧ InjOn (a.zipChart T) half ∧
      ∀ p∈half,a.zipChart T p∉(a.segment T).trace := by
  let W := a.toDrive.realDriver
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hz : W 0=0 := by simpa [W,Drive.realDriver] using h0
  have hchart := N42_1ClosedChart.zipChart_closed hg hW h0 hT hTl
  have hη := GB7a.isLoewnerTraceLT_of_agree hg.1 hTl (U:=W) fun _ _ _=>rfl
  have hηc : ContinuousOn (fun t : ℝ=>a.η t.toNNReal) (Icc 0 (T:ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun t ht=>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 ht.2)).trans hTl
  have hfill := TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT hη hWc hz (NNReal.coe_pos.2 hT) hηc
  rw [track_eq_real_image] at hfill
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨z,hzH,rfl⟩
    rw [hchart.2.2.1 z hzH]
    exact ⟨_,QuantumZipper.RS.fwdMapInv_mem_H hWc hz T.coe_nonneg hzH,rfl⟩
  · rintro _ ⟨z,hzH,rfl⟩ _ ⟨w,hwH,rfl⟩ h
    rw [hchart.2.2.1 z hzH,hchart.2.2.1 w hwH] at h
    have he := congrArg (fun X=>fwdMap W T (value X)) h
    change fwdMap W T (fwdMapInv W T z)=fwdMap W T (fwdMapInv W T w) at he
    rw [QuantumZipper.RS.fwdMap_fwdMapInv hWc hz T.coe_nonneg hzH,
      QuantumZipper.RS.fwdMap_fwdMapInv hWc hz T.coe_nonneg hwH] at he
    exact congrArg pt he
  · rintro _ ⟨z,hzH,rfl⟩ h
    rw [hchart.2.2.1 z hzH,N4_6PrefixGeom.trace_segment_generated hg] at h
    obtain ⟨y,hy,he⟩ := h
    have hyEq : y=a.unzip T z := by
      exact congrArg value he
    rw [hyEq] at hy
    have hfree := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hWc hz T.coe_nonneg hzH
    change a.unzip T z∈H \ fwdHull W T at hfree
    apply hfree.2
    rw [hfill]
    exact ⟨hfree.1,Or.inl (subset_closure hy)⟩

end IGBlueprint.Lib.N42_1ZipAccess

#print axioms IGBlueprint.Lib.N42_1ZipAccess.track_eq_real_image
#print axioms IGBlueprint.Lib.N42_1ZipAccess.zip_access
