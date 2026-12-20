import IGBlueprint.Lib.N4_1RecordForceGeometry
import InteractingSLE.Spec.Sec7.SideHeightGeom

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE N4_1 Sec7.SideHeight Sec7.Lemma71B

/-- Before its lifetime, every force coordinate is a geometric read from
just the driver and its own initial position. -/
theorem force_record_reads {k : ℝ} {nL nR : ℕ} {xL ρL : Fin nL → ℝ}
    {xR ρR : Fin nR → ℝ} {W B : ℝ≥0 → ℝ}
    {VL : Fin nL → ℝ≥0 → ℝ} {VR : Fin nR → ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (hp : IsIntegratedSLEPath k xL xR ρL ρR W VL VR B ζ)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞)<ζ) :
    (∀ i, VL i t=recordLeft (xL i) W t) ∧ (∀ j, VR j t=recordRight (xR j) W t) := by
  obtain ⟨T,hT,hTL⟩ := exists_real_btwn_of_lt ht
  have hc := continuous_frozenDrive_of_lt hp.2.2.2.1 hTL
  have he : EqOn (Ito.rpath W) (frozenDrive W T) (Icc (0 : ℝ) t) := by
    intro u hu
    exact (frozenDrive_eq ⟨hu.1,hu.2.trans hT.le⟩).symm
  constructor
  · intro i
    rw [vL_eq_neg_rightImg_frozenDrive hp hTL hT.le i,recordLeft]
    congr 1
    exact (rightImg_congr hc.neg t.coe_nonneg (fun u hu=>congrArg Neg.neg (he hu)) _).symm
  · intro j
    rw [vR_eq_rightImg_frozenDrive hp hTL hT.le j,recordRight]
    exact (rightImg_congr hc t.coe_nonneg he _).symm

end IGBlueprint.Lib.N62_4
