import IGBlueprint.Lib.N4_6PostPhys
import IGBlueprint.Lib.N62_4ActiveComponent

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar fwdMap fwdMapInv fwdHull)

/-- The actual finite stopped inverse chart, in complex coordinates on
the full closed upper half-plane. -/
def zipComplex (a : Stage) (t : ℝ≥0) := localCoord (a.zipChart t)

theorem zipComplex_geom {a : Stage} (hg : a.generated)
    (hW : Continuous a.W) (h0 : a.W 0=0) {t : ℝ≥0}
    (ht0 : 0<t) (ht : (t:ℝ≥0∞)<a.life) :
    ContinuousOn (zipComplex a t) Hbar ∧
    (∀ z∈Hbar,pt (zipComplex a t z)=a.zipChart t (pt z)) ∧
    EqOn (zipComplex a t) (a.unzip t) H ∧
    DifferentiableOn ℂ (zipComplex a t) H ∧
    InjOn (zipComplex a t) H ∧
    MapsTo (zipComplex a t) H (H \ fwdHull a.toDrive.realDriver t) ∧
    zipComplex a t 0=a.η t := by
  obtain ⟨r,V,γ,hr,hV,hV0,hγ,hVE,hγE⟩ := N4_6Zip.exists_global_prefix hg hW h0 ht
  have hZ := N4_6PostPhys.zipChart_geom hg hW h0 ht0 ht
  have hZg := N4_6Zip.zipChart_of_global ht0 hγ hV hV0 hr hVE
  have hno (z : ℂ) (hz : z∈Hbar) : a.zipChart t (pt z)≠pole := by
    rw [hZg.2 (N1_1.pt_mem_cl hz),N4_6Zip.uzChart_coe_of_mem hz]
    exact OnePoint.coe_ne_infty _
  have he (z : ℂ) (hz : z∈Hbar) : pt (zipComplex a t z)=a.zipChart t (pt z) :=
    N4_5.pt_value' (hno z hz)
  have hpc : ContinuousOn (a.zipChart t ∘ pt) Hbar :=
    hZ.1.comp OnePoint.continuous_coe.continuousOn (fun z hz=>N1_1.pt_mem_cl hz)
  have hcont : ContinuousOn (zipComplex a t) Hbar := fun z hz=>
    ContinuousAt.comp_continuousWithinAt (g:=value)
      (N4_5.continuousAt_value (hno z hz)) (hpc z hz)
  have hEq : EqOn (zipComplex a t) (a.unzip t) H := by
    intro z hz
    exact OnePoint.coe_injective ((he z (le_of_lt (show 0<z.im from hz))).trans (hZ.2.2.1 z hz))
  have hW' : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have h0' : a.toDrive.realDriver 0=0 := by simpa [Drive.realDriver] using h0
  have hD := QuantumZipper.RS.differentiableOn_fwdMapInv hW' h0' t.coe_nonneg
  have hi : InjOn (zipComplex a t) H := by
    intro z hz w hw he
    have hh := congrArg (fwdMap a.toDrive.realDriver t) ((hEq hz).symm.trans (he.trans (hEq hw)))
    change fwdMap a.toDrive.realDriver t (fwdMapInv a.toDrive.realDriver t z)=
      fwdMap a.toDrive.realDriver t (fwdMapInv a.toDrive.realDriver t w) at hh
    rwa [QuantumZipper.RS.fwdMap_fwdMapInv hW' h0' t.coe_nonneg hz,
      QuantumZipper.RS.fwdMap_fwdMapInv hW' h0' t.coe_nonneg hw] at hh
  refine ⟨hcont,he,hEq,hD.congr hEq,hi,?_,?_⟩
  · intro z hz
    rw [hEq hz]
    exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW' h0' t.coe_nonneg hz
  · exact OnePoint.coe_injective ((he 0 (by simp [Hbar])).trans hZ.2.2.2)

end IGBlueprint.Lib.N62_4
