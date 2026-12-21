import IGBlueprint.Lib.N4_6Zip
import InteractingSLE.Spec.Supplement.GB7aCmpPath
import InteractingSLE.Foundations.Loewner.TraceClose

/-! The inverse chart at a closed positive horizon, including the natural
lifetime. Its continuous extension reads the actual terminal trace tip. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1ClosedChart

open InteractingSLE N6_3Inv
open QuantumZipper (Hbar fwdMapInv)

/-- Boundary limits and the bounded displacement of the inverse map give
continuity of the same spherical chart used at strictly alive times. -/
theorem continuous_uzChart_of_bdry {W : ℝ → ℝ} {t : ℝ}
    (hW : Continuous W) (h0 : W 0 = 0) (ht : 0 ≤ t)
    (hb : InteractingSLE.HasBdryLimits (fwdMapInv W t)) : Continuous (uzChart W t) := by
  let F := extendFrom QuantumZipper.H (fwdMapInv W t)
  have hFc : ContinuousOn F Hbar := hb.continuousOn
  obtain ⟨C,hC⟩ := InteractingSLE.exists_norm_fwdMapInv_sub_le hW h0 ht
  have hbound (z : ℂ) (hz : z ∈ Hbar) : ‖F z-z‖ ≤ C := by
    have hzc : z ∈ closure QuantumZipper.H := by rw [InteractingSLE.closure_H]; exact hz
    haveI : (𝓝[QuantumZipper.H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzc
    refine le_of_tendsto (((hb.tendsto hz).sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm) ?_
    exact eventually_nhdsWithin_of_forall fun u hu => hC u hu
  refine OnePoint.continuous_map (hFc.comp_continuous continuous_foldI foldI_mem) ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
  refine tendsto_comap_iff.2 ?_
  have hlow : Tendsto (fun z : ℂ => ‖z‖ - C) (comap norm atTop) atTop :=
    tendsto_atTop_add_const_right _ (-C) tendsto_comap
  refine tendsto_atTop_mono (fun z => ?_) hlow
  show ‖z‖ - C ≤ ‖F (foldI z)‖
  have h1 := hbound (foldI z) (foldI_mem z)
  have h2 := norm_sub_norm_le (foldI z) (F (foldI z))
  rw [norm_sub_rev,norm_foldI] at h2
  linarith

/-- At a finite closed positive horizon the actual stage has the same
selected chart, including the terminal tip and the pole. -/
theorem zipChart_closed {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) {t : ℝ≥0} (ht : 0 < t) (hl : (t:ℝ≥0∞) ≤ a.life) :
    ContinuousOn (a.zipChart t) (closure half) ∧
    MapsTo (a.zipChart t) (closure half) (closure half) ∧
    (∀ z ∈ H, a.zipChart t (pt z) = pt (a.unzip t z)) ∧
    a.zipChart t (pt 0) = pt (a.η t) ∧ a.zipChart t pole = pole ∧
    EqOn (a.zipChart t) (uzChart a.toDrive.realDriver t) (closure half) := by
  let W := a.toDrive.realDriver
  have hc : Continuous W := hW.comp continuous_real_toNNReal
  have hz : W 0 = 0 := by simpa [W,Drive.realDriver] using h0
  have hη := GB7a.isLoewnerTraceLT_of_agree hg.1 hl (U := W) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun s : ℝ => a.η s.toNNReal) (Icc 0 (t:ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun s hs =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans hl
  have htp : 0 < (t:ℝ) := NNReal.coe_pos.2 ht
  have hb := TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hc hz htp hηc
  have hcontinuous := continuous_uzChart_of_bdry hc hz htp.le hb
  have he : ∃ f : SphereMap, ContinuousOn f (closure half) ∧
      ∀ z ∈ H, f (pt z) = pt (a.unzip t z) :=
    ⟨uzChart W t,hcontinuous.continuousOn,fun z hz' => uzChart_pt hc hz htp.le hz'⟩
  have hh : ContinuousOn (a.zipChart t) (closure half) ∧
      ∀ z ∈ H, a.zipChart t (pt z) = pt (a.unzip t z) := Classical.epsilon_spec he
  have hEq : EqOn (a.zipChart t) (uzChart W t) (closure half) := by
    refine EqOn.of_subset_closure (s := half) ?_ hh.1 hcontinuous.continuousOn subset_closure le_rfl
    rintro _ ⟨z,hz',rfl⟩
    rw [hh.2 z hz',uzChart_pt hc hz htp.le hz']
    rfl
  have hm : MapsTo (a.zipChart t) half half := by
    rintro _ ⟨z,hz',rfl⟩
    rw [hh.2 z hz']
    exact ⟨_,QuantumZipper.RS.fwdMapInv_mem_H hc hz htp.le hz',rfl⟩
  have hzero : pt (0:ℂ) ∈ closure half := N1_1.pt_mem_cl (by simp)
  refine ⟨hh.1,hm.closure_of_continuousOn hh.1,hh.2,?_,?_,hEq⟩
  · rw [hEq hzero,N4_6Zip.uzChart_coe_of_mem (by simp [Hbar] : (0:ℂ) ∈ Hbar),
      TraceClose.extendFrom_zero_eq hη hc hz htp hηc]
    simp only [Real.toNNReal_coe]
  · rw [hEq N1_1.pole_mem_closure_half]
    rfl

end IGBlueprint.Lib.N42_1ClosedChart

#print axioms IGBlueprint.Lib.N42_1ClosedChart.continuous_uzChart_of_bdry
#print axioms IGBlueprint.Lib.N42_1ClosedChart.zipChart_closed
