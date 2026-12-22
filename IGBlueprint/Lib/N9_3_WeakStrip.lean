import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.PlaneCover

/-! 9.3/11. Weak derivatives on the open strip. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem isOpen_Sopen : IsOpen Sopen :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

theorem points_SWin : points SWin = Sopen := isOpen_Sopen.interior_eq

theorem WeakStrip {u : ℂ → ℝ} (hu : ContDiffOn ℝ 1 u Sopen) (w : ℂ)
    (hi : IntegrableOn (fun z => (fderiv ℝ u z w)^2) Sopen) :
    WeakPartial SWin u (fun z => fderiv ℝ u z w) w := by
  refine ⟨by rw [points_SWin]; exact hi, fun φ => ?_⟩
  set K := tsupport (⇑φ) with hK
  have hKc : IsCompact K := φ.hasCompactSupport
  have hKS : K ⊆ Sopen := fun z hz => by
    rw [← points_SWin]; exact φ.tsupport_subset hz
  obtain ⟨δ, hδ, hδS⟩ := hKc.exists_cthickening_subset_open isOpen_Sopen hKS
  have hδ2 : (0 : ℝ) < δ/2 := by linarith
  have hdisj : Disjoint (Metric.thickening (δ/2) K)ᶜ K :=
    disjoint_compl_left_iff_subset.2 (Metric.self_subset_thickening hδ2 K)
  obtain ⟨θ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (n := 1) (modelWithCornersSelf ℝ ℂ) Metric.isOpen_thickening.isClosed_compl
    hKc.isClosed hdisj
  have hθ : ContDiff ℝ 1 (⇑θ) := contMDiff_iff_contDiff.1 θ.contMDiff
  have hsupp : tsupport (⇑θ) ⊆ Metric.cthickening (δ/2) K := by
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_cthickening
    refine Metric.thickening_subset_cthickening _ _ ?_
    by_contra h
    exact hz (h0.self_of_nhdsSet z h)
  have hθc : HasCompactSupport (⇑θ) :=
    (hKc.cthickening).of_isClosed_subset (isClosed_tsupport _) hsupp
  have hθS : tsupport (⇑θ) ⊆ Sopen :=
    hsupp.trans ((Metric.cthickening_mono (by linarith) K).trans hδS)
  set g : ℂ → ℝ := fun z => θ z * u z with hg
  have hgd : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport (⇑θ)
    · exact hθ.contDiffAt.mul (hu.contDiffAt (isOpen_Sopen.mem_nhds (hθS hz)))
    · have e : g =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
        simp only [hg, hy, Pi.zero_apply, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq e
  have hgc : HasCompactSupport g := hθc.mul_right
  have hgu : ∀ z ∈ K, g =ᶠ[𝓝 z] u := by
    intro z hz
    filter_upwards [h1.filter_mono (nhds_le_nhdsSet hz)] with y hy
    simp only [hg, hy, one_mul]
  have key := (PlaneCover.weak_of_smooth hgd hgc w).2 ⟨⇑φ, φ.contDiff, φ.hasCompactSupport,
    by simp⟩
  have e1 : (fun z => u z * fderiv ℝ (⇑φ) z w) = fun z => g z * fderiv ℝ (⇑φ) z w := by
    funext z
    by_cases hz : z ∈ K
    · rw [(hgu z hz).self_of_nhds]
    · simp [fderiv_of_notMem_tsupport ℝ hz]
  have e2 : (fun z => fderiv ℝ u z w * φ z) = fun z => fderiv ℝ g z w * φ z := by
    funext z
    by_cases hz : z ∈ K
    · rw [(hgu z hz).fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [e1, e2]
  exact key

end IGBlueprint.Lib.N9_3
