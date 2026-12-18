import IGBlueprint.Lib.N30_1LocalFlattenings
import IGBlueprint.Lib.N30_1ArcSphereChart

/-! A coincident local segment has no opposite-side switches in an
actual flattening, regardless of what happens beyond its two ends. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1CommonContact

/-- Interior contacts along a common local interval satisfy the exact
pairwise geometric test. -/
theorem contact_test_of_eventually_common {c d : Curve} (hc : c.Simple) (hd : d.Simple)
    (hcfin : c.trace ⊆ pt '' (univ : Set ℂ)) (hdfin : d.trace ⊆ pt '' (univ : Set ℂ))
    {r q : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1)
    (he : value (c.run r) = value (d.run q))
    (hcommon : ∀ᶠ u in 𝓝 r, value (c.run u) ∈ d.finiteTrace) :
    ∃ (F : ℂ ≃ₜ ℂ) (N : Set ℂ), F 0 = value (c.run r) ∧ IsOpen N ∧ F 0 ∈ N ∧
      (∀ z ∈ N, z ∈ d.finiteTrace ↔ (F.symm z).im = 0) ∧
      ¬ ((∃ᶠ v in 𝓝[<] r, 0 < (F.symm (value (c.run v))).im) ∧
          ∃ᶠ v in 𝓝[>] r, (F.symm (value (c.run v))).im < 0) ∧
      ¬ ((∃ᶠ v in 𝓝[<] r, (F.symm (value (c.run v))).im < 0) ∧
          ∃ᶠ v in 𝓝[>] r, 0 < (F.symm (value (c.run v))).im) := by
  obtain ⟨-,hwc,hwi,-,-,hrecord⟩ := N30_1DiskExceptions.planar_record_data hd hdfin
  obtain ⟨F,hF0,hFb⟩ := N30_1ArcSphereChart.exists_straighten_simple_arc hwc hwi
    (show value (d.run q) ∈ arcInt (value ∘ d.run) from ⟨q,hq,rfl⟩)
  have hpart := (hrecord 0 1 le_rfl zero_lt_one le_rfl).2
  have hsub : N30_1Disk.sub (value ∘ d.run) 0 1 = value ∘ d.run := by
    funext t
    simp [N30_1Disk.sub]
  rw [hsub] at hpart
  obtain ⟨N,hNo,hN,hNe⟩ := N30_1LocalFlattenings.exists_local_real_bank hd hdfin F
    le_rfl zero_lt_one le_rfl (hFb.trans hpart.symm)
  obtain ⟨-,hvc,-,-,-,-⟩ := N30_1DiskExceptions.planar_record_data hc hcfin
  have hv : ContinuousAt (value ∘ c.run) r := (hvc r (Ioo_subset_Icc_self hr)).continuousAt
    (mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Icc_self)
  have hF0' : F 0 = value (c.run r) := hF0.trans he.symm
  have hnear : ∀ᶠ u in 𝓝 r, (F.symm (value (c.run u))).im = 0 := by
    have hpN : value (c.run r) ∈ N := hF0' ▸ hN
    filter_upwards [hv.tendsto.eventually (hNo.mem_nhds hpN),hcommon] with u hu huc
    exact (hNe _ hu).1 huc
  refine ⟨F,N,hF0',hNo,hN,hNe,?_ ,?_⟩
  · rintro ⟨h,-⟩
    obtain ⟨u,hu,hu0⟩ := (h.and_eventually (hnear.filter_mono nhdsWithin_le_nhds)).exists
    rw [hu0] at hu
    exact (lt_irrefl _ hu)
  · rintro ⟨h,-⟩
    obtain ⟨u,hu,hu0⟩ := (h.and_eventually (hnear.filter_mono nhdsWithin_le_nhds)).exists
    rw [hu0] at hu
    exact (lt_irrefl _ hu)

end IGBlueprint.Lib.N30_1CommonContact
