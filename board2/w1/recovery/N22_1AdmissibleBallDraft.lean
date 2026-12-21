import IGBlueprint.Lib.N22_1PlaneSplit
import LQGMetric.Field.ZeroBoundaryAffine

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace Metric
open scoped ENNReal
open QuantumZipper LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- An arbitrary omitted open ball is sufficient for the canonical
zero-boundary energy and covariance, including unbounded windows. -/
theorem zbAdmissible_of_disjoint_ball {V : Window} {c : ℂ} {R : ℝ} (hR : 0<R)
    (hV : Disjoint (points V) (ball c R)) : ZBAdmissible V := by
  let r := 2/R
  let z : ℂ := -(r • c)
  have hr : 0<r := by dsimp [r]; positivity
  have hdisj : Disjoint ((affOpens r z V):Set ℂ) (sphere 0 1) := by
    apply Set.disjoint_left.2
    intro x hx hs
    have hxe : affMap r z x∈points V := hx
    have hnorm : ‖x‖=1 := by simpa [mem_sphere_iff_norm] using hs
    have he : affMap r z x-c=r⁻¹ • x := by
      simp [affMap,z,smul_add,smul_smul,hr.ne']
    have hxd : affMap r z x∈ball c R := by
      rw [mem_ball,dist_eq_norm,he,norm_smul,hnorm,mul_one,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr)]
      dsimp [r]
      rw [inv_div]
      linarith
    exact Set.disjoint_left.1 hV hxe hxd
  have hadm := MarkovAdm.zbAdmissible_of_disjoint_sphere hdisj
  intro φ
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport.isCompact
  have hKU : tsupport φ ⊆ closure (V : Set ℂ) := φ.tsupport_subset.trans subset_closure
  have hpos := (K3.isGoodMeas_withDensity φ.continuous φ.hasCompactSupport).1
  have hneg := (K3.isGoodMeas_withDensity φ.continuous.neg φ.hasCompactSupport.neg).1
  have fin : ∀ {μ' μ : Measure ℂ}, AffRel r z V μ' μ →
      dualNormSq (affOpens r z V) (zeroSpace (affOpens r z V)) μ' < ⊤ →
      dualNormSq V (zeroSpace V) μ < ⊤ := fun h hlt => by
    rw [dualNormSq_affine hr.ne' h] at hlt
    have hp : ENNReal.ofReal ((r^2)^2)≠0 := ENNReal.ofReal_ne_zero_iff.2 (sq_pos_of_pos (sq_pos_of_pos hr))
    rcases ENNReal.mul_lt_top_iff.1 hlt with hfin | hzero | hzero
    · exact hfin.2
    · exact (hp hzero).elim
    · rw [hzero]; exact ENNReal.zero_lt_top
  exact ⟨⟨hpos, ⟨_, hK, hKU, testMeasPos_compl_tsupport φ⟩,
      fin (affRel_testMeasPos hr.ne' φ) (hadm (zbPull r z hr.ne' φ)).1.2.2⟩,
    ⟨hneg, ⟨_, hK, hKU, testMeasNeg_compl_tsupport φ⟩,
      fin (affRel_testMeasNeg hr.ne' φ) (hadm (zbPull r z hr.ne' φ)).2.2.2⟩⟩

end IGBlueprint.Lib.N22_1
