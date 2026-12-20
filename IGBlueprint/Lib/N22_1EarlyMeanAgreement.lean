import IGBlueprint.Lib.N22_1CapacityLower
import IGBlueprint.Lib.N22_1AbsoluteExitLaw

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib QuantumZipper.CA.Koebe LQGMetric

/-- Every compact test supported away from the origin is completely
outside every sufficiently early admissible hull. The mean evaluation
at that cut is therefore fixed by the marked geometry. -/
theorem exists_early_test_cut {V : Window} (hV : 0∈points V)
    (φ : PlaneTest) (hφ : 0∉tsupport φ) (s₀ : ℝ) :
    ∃ s<s₀,∀ e : PlaneRay,e.stoppedAt V→e.admissibleTo (e.exitTime V)→
      s≤e.exitTime V ∧ tsupport φ⊆e.outside s := by
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.1 V.isOpen 0 hV
  obtain ⟨δ,hδ,hδφ⟩ := Metric.isOpen_iff.1 (isClosed_tsupport φ).isOpen_compl 0 hφ
  let s := min (min s₀ (Real.log (r*koebeCovConst))) (Real.log (δ*koebeCovConst))-1
  refine ⟨s,?_,?_⟩
  · dsimp [s]
    linarith [min_le_left (min s₀ (Real.log (r*koebeCovConst))) (Real.log (δ*koebeCovConst)),
      min_le_left s₀ (Real.log (r*koebeCovConst))]
  · intro e he hg
    have hs : s≤e.exitTime V := by
      have hL := capacity_lower_of_exit hr hrV he hg.1
      dsimp [s]
      linarith [min_le_left (min s₀ (Real.log (r*koebeCovConst))) (Real.log (δ*koebeCovConst)),
        min_le_right s₀ (Real.log (r*koebeCovConst))]
    refine ⟨hs,?_⟩
    have hGeo := N30_1PastGeometry.geometricTo_mono hg.1 hs
    have hfit : Real.exp s/koebeCovConst<δ := by
      apply (div_lt_iff₀ koebeCovConst_pos).2
      rw [←Real.exp_log (mul_pos hδ koebeCovConst_pos)]
      apply Real.exp_lt_exp.2
      dsimp [s]
      linarith [min_le_right (min s₀ (Real.log (r*koebeCovConst))) (Real.log (δ*koebeCovConst))]
    intro z hz htrace
    have hz' := trace_norm_le_capacity ((hGeo.2.2.2 _ le_rfl).2.1.1) htrace
    have hball : z∈ball (0:ℂ) δ := by simpa using hz'.trans_lt hfit
    exact hδφ hball hz

theorem early_mean_agreement {e : PlaneRay} {p : Seed} {s : ℝ}
    {M N : PlaneField} (φ : PlaneTest) (hφ : tsupport φ⊆e.outside s)
    (hM : Represents M (e.outside s) (e.mean p s))
    (hN : Represents N (e.outside s) (e.mean p s)) :
    M φ=N φ :=
  (hM φ hφ).trans (hN φ hφ).symm

end IGBlueprint.Lib.N22_1
