import IGBlueprint.Lib.N21_1DiskCovariance
import IGBlueprint.Lib.N21_1DiskCovTransport

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RadSew
open SupercriticalConformalCovariance

/-- In an open planar set the other components are open and avoid the
closure of the component of the target. -/
theorem open_complement_component {R : Set ℂ} (hR : IsOpen R) (a : ℂ) :
    IsOpen (R \ connectedComponentIn R a) ∧ Disjoint (R \ connectedComponentIn R a) (closure (connectedComponentIn R a)) := by
  have hsub (z : ℂ) (hz : z∈R \ connectedComponentIn R a) : connectedComponentIn R z ⊆ R \ connectedComponentIn R a := by
    intro y hy
    refine ⟨connectedComponentIn_subset _ _ hy,?_⟩
    intro hy'
    have he := (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm
    exact hz.2 (he ▸ mem_connectedComponentIn hz.1)
  have hopen : IsOpen (R \ connectedComponentIn R a) := isOpen_iff_mem_nhds.2 fun z hz =>
    mem_of_superset ((hR.connectedComponentIn : IsOpen (connectedComponentIn R z)).mem_nhds (mem_connectedComponentIn hz.1)) (hsub z hz)
  refine ⟨hopen,Set.disjoint_left.2 fun z hz hcl => ?_⟩
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.1 hcl _ (hopen.mem_nhds hz)
  exact hy.2 hy'

/-- Residual disks and sealed components are open throughout the
actual pre-lifetime trace. -/
theorem radial_residual_open {r : Radial} (hv : r.valid) {s : ℝ≥0} (hs : (s:ℝ≥0∞)<r.life) :
    IsOpen (r.residual s) ∧ IsOpen (r.residual s \ r.dom s) ∧ Disjoint (r.residual s \ r.dom s) (closure (r.dom s)) := by
  have ht : ContinuousOn r.tip (Icc 0 s) := hv.1.mono fun t ht => lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht.2) hs
  have ho : IsOpen (r.residual s) := RadGen.isOpen_D.sdiff (isCompact_Icc.image_of_continuousOn ht).isClosed
  have he : r.dom s=connectedComponentIn (r.residual s) 0 := (hv.2 s hs).2.2.2.2.2
  exact ⟨ho,by rw [he];exact open_complement_component ho 0⟩

/-- Sewing a radial continuation leaves every previously sealed pocket
untouched, and carries the complete new residual via the old inverse map. -/
theorem radial_residual_sew {r : Radial} (hc : Continuous r.W) (hv : r.valid) {s t : ℝ≥0}
    (hs : (s:ℝ≥0∞)<r.life) (hst : ((s+t:ℝ≥0):ℝ≥0∞)<r.life) (hvr : (r.rest s).valid) :
    r.residual (s+t) = (r.residual s \ r.dom s) ∪ r.inv s '' (r.rest s).residual t := by
  have ht : (t:ℝ≥0∞)<(r.rest s).life := by
    change (t:ℝ≥0∞)<r.life-(s:ℝ≥0∞)
    rw [lt_tsub_iff_left,← ENNReal.coe_add]
    exact hst
  have hgen : ∀ v≤t,diskGenerated (shiftW r.W s) v := fun v hv =>
    hvr.2 v (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hv) ht)
  have hInv := (hv.2 s hs).1
  have htip : r.trace (s+t)=r.trace s ∪ r.inv s '' (r.rest s).trace t := tip_image_add hc hgen hInv
  have hbij := RadGen.bijOn_radialInv (contW hc s)
  have hUs : r.dom s⊆r.residual s := by
    change radialDomain r.W s⊆D\radialTip r.W '' Icc 0 s
    rw [(hv.2 s hs).2.2.2.2.2]
    exact connectedComponentIn_subset _ _
  have hK : (r.rest s).trace t⊆closure D := by
    rintro _ ⟨v,hv',rfl⟩
    exact tip_mem_closure (continuous_shiftW hc s) (hgen v hv'.2)
  have hI : r.inv s '' (r.rest s).trace t⊆closure (r.dom s) := by
    rintro _ ⟨z,hz,rfl⟩
    have hh := (hInv z (hK hz)).mono subset_closure |>.mem_closure_image (hK hz)
    rwa [hbij.image_eq] at hh
  have hP := (radial_residual_open hv hs).2.2
  change D \ r.trace (s+t) = _
  rw [htip]
  ext z
  constructor
  · intro hz
    have hzR : z∈r.residual s := ⟨hz.1,fun h => hz.2 (Or.inl h)⟩
    by_cases hzU : z∈r.dom s
    · right
      obtain ⟨x,hx,he⟩ := hbij.surjOn hzU
      exact ⟨x,⟨hx,fun h => hz.2 (Or.inr ⟨x,h,he⟩)⟩,he⟩
    · exact Or.inl ⟨hzR,hzU⟩
  · rintro (hz | ⟨x,hx,rfl⟩)
    · exact ⟨hz.1.1,fun hh => hh.elim hz.1.2 (fun h => Set.disjoint_left.1 hP hz (hI h))⟩
    · have hxD : x∈D := hx.1
      have hzU : r.inv s x∈r.dom s := hbij.mapsTo hxD
      have hzR := hUs hzU
      refine ⟨hzR.1,?_⟩
      rintro (h | ⟨y,hy,he⟩)
      · exact hzR.2 h
      · by_cases hyD : y∈D
        · exact hx.2 ((hbij.injOn hyD hxD he) ▸ hy)
        · have hFopen : ∀ S⊆D,IsOpen S → IsOpen (r.inv s '' S) := fun S hS hSo =>
            RadGen.isOpen_image_radialInv (contW hc s) hSo hS
          exact not_mem_image_of_frontier hInv hbij.injOn hFopen (hK hy) hyD ⟨x,hxD,he.symm⟩

/-- The survivor chart sends the new active residual exactly to its
continuation residual, and previous pockets cancel from covariance loss. -/
theorem radial_covariance_sew {r : Radial} (hc : Continuous r.W) (hv : r.valid) {s t : ℝ≥0}
    (hs : (s:ℝ≥0∞)<r.life) (hst : ((s+t:ℝ≥0):ℝ≥0∞)<r.life) (hvr : (r.rest s).valid) (φ ψ : DiskTest) :
    greenCov (r.residual s) φ ψ-greenCov (r.residual (s+t)) φ ψ =
      greenCov (r.dom s) φ ψ-greenCov (r.inv s '' (r.rest s).residual t) φ ψ := by
  have hout := radial_residual_open hv hs
  have ht : (t:ℝ≥0∞)<(r.rest s).life := by
    change (t:ℝ≥0∞)<r.life-(s:ℝ≥0∞)
    rw [lt_tsub_iff_left,← ENNReal.coe_add]
    exact hst
  have hR := radial_residual_sew hc hv hs hst hvr
  have hUs : r.dom s⊆r.residual s := by
    change radialDomain r.W s⊆D\radialTip r.W '' Icc 0 s
    rw [(hv.2 s hs).2.2.2.2.2]; exact connectedComponentIn_subset _ _
  have hUopen := RadGen.isOpen_radialDomain (contW hc s)
  have hUsub : r.dom s⊆D := fun _ h => radialDomain_subset_D h
  have hPsub : r.residual s\r.dom s⊆D := fun _ h => h.1.1
  have hQsub : r.inv s '' (r.rest s).residual t⊆r.dom s :=
    image_subset_iff.2 fun _ h => (RadGen.bijOn_radialInv (contW hc s)).mapsTo h.1
  have hQopen := RadGen.isOpen_image_radialInv (contW hc s) (radial_residual_open hvr ht).1 (sdiff_subset : (r.rest s).residual t⊆D)
  have hdis : Disjoint (r.residual s\r.dom s) (r.dom s) := disjoint_sdiff_left
  have he : (r.residual s\r.dom s) ∪ r.dom s=r.residual s := sdiff_union_of_subset hUs
  have h₀ := diskCovariance_union hout.2.1 hUopen hPsub hUsub hdis φ ψ
  change greenCov ((r.residual s\r.dom s)∪r.dom s) φ ψ=greenCov (r.residual s\r.dom s) φ ψ+greenCov (r.dom s) φ ψ at h₀
  rw [he] at h₀
  have h₁ := diskCovariance_union hout.2.1 hQopen hPsub (hQsub.trans hUsub) (hdis.mono_right hQsub) φ ψ
  change greenCov ((r.residual s\r.dom s)∪r.inv s '' (r.rest s).residual t) φ ψ=
    greenCov (r.residual s\r.dom s) φ ψ+greenCov (r.inv s '' (r.rest s).residual t) φ ψ at h₁
  rw [← hR] at h₁
  linarith

end IGBlueprint.Lib.N21_1Pair
