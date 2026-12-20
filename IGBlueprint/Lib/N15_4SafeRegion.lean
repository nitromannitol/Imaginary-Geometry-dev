import IGBlueprint.Lib.N15_4SurvivingBank
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N1_1Access

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N15_4
open IGBlueprint InteractingSLE
open QuantumZipper (H Hbar fwdMap fwdMapInv fwdHull)

/-- The active upper domain together with the untouched left bank is open
relative to the closed half-plane. This is the region in which physical
comparison nests can be chosen using one fixed countable family. -/
theorem safe_region_open {W : ℝ→ℝ} (hW : Continuous W) {t s x : ℝ} (ht : 0 ≤ t)
    (hclear : ∀ y≤ -s,(y:ℂ)∉closure (fwdHull W t)) :
    let D := (H\fwdHull W t)∪Complex.ofReal '' Iio (-s)
    let V : Set (closure half) := {z | ∃ u : ℂ,u-x∈D ∧ z.val=pt u}
    IsOpen V := by
  intro D V
  let O : Set ℂ := {u : ℂ | u-x∈(H∪{z : ℂ | z.re< -s})\closure (fwdHull W t)}
  have hO : IsOpen O := ((QuantumZipper.isOpen_H.union (isOpen_lt continuous_re continuous_const)).sdiff isClosed_closure).preimage (continuous_id.sub continuous_const)
  have hE : V=Subtype.val ⁻¹' (pt '' O) := by
    ext z
    constructor
    · rintro ⟨u,hu,he⟩
      refine ⟨u,?_,he.symm⟩
      rcases hu with hu|⟨y,hy,hyu⟩
      · exact ⟨Or.inl hu.1,fun h=>hu.2 ((isHPHull_fwdHull hW ht).mem_of_mem_closure hu.1 h)⟩
      · change u-x∈(H∪{z : ℂ | z.re< -s})\closure (fwdHull W t)
        rw [←hyu]
        exact ⟨Or.inr (by simpa using hy),hclear y hy.le⟩
    · rintro ⟨u,hu,he⟩
      have huH : 0≤(u-x:ℂ).im := by
        have hh : pt u∈closure half := he.symm ▸ z.property
        have hucl : u∈closure H := by
          rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
          exact hh
        change u∈closure QuantumZipper.H at hucl
        rw [InteractingSLE.closure_H] at hucl
        change 0≤u.im at hucl
        simpa using hucl
      refine ⟨u,?_,he.symm⟩
      rcases huH.lt_or_eq with hpos|hzero
      · exact Or.inl ⟨hpos,fun h=>hu.2 (subset_closure h)⟩
      · have hreal : u-x=(((u-x:ℂ).re:ℝ):ℂ) := Complex.ext rfl (by simp [←hzero])
        refine Or.inr ⟨(u-x:ℂ).re,?_,hreal.symm⟩
        exact hu.1.resolve_left (by change ¬0<(u-x:ℂ).im; simp [←hzero])
  rw [hE]
  exact (OnePoint.isOpenMap_coe _ hO).preimage continuous_subtype_val

end IGBlueprint.Lib.N15_4
