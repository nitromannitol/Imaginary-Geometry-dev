import IGBlueprint.S74ReversalData
import IGBlueprint.Lib.N74_1Sep
import IGBlueprint.S77Ordered
import IGBlueprint.Lib.N74_2Of
import IGBlueprint.S53Dual
import IGBlueprint.Lib.N74_3Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
theorem n74_1 (B : Set Curve) (hB : IsCompact B)
    (hs : B ⊆ properCurves ∩ {c | c.Simple}) :
    ∃ C > (1 : ℝ), ∃ N : ℕ, ∀ n : ℕ, ∀ e : PlaneRay,
      e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple →
      e.path.map (dilation (Real.exp n)) ∈ B →
      e.path.map (dilation (Real.exp (-(n : ℝ)))) ∈ B →
      let s : ℝ := -(n : ℝ)
      let t : ℝ := n
      (∀ u ∈ ({s,t} : Set ℝ), C⁻¹ ≤ ‖cis (e.w u)-e.seedAccess u‖) ∧
      (N ≤ n → ∃ R : ℝ, slitCrossRatio e n R ∧
        ∃ φ : ℂ → ℂ, EqOn φ (localCoord (e.j t ∘ e.inv s)) (pt ⁻¹' (e.inv s ⁻¹' e.domain t) ∩ D) ∧
          AnalyticAt ℂ φ (e.seedAccess s) ∧
          C⁻¹*‖deriv φ (e.seedAccess s)‖ ≤ R ∧ R ≤ C*‖deriv φ (e.seedAccess s)‖) := by
  exact Lib.N74_1Scale.n74_1_of_zero B hs (Lib.N74_1Gap.gap_uniform_zero B hB hs)
    (Lib.N74_1Chart.dv_of_unif B hs (Lib.N74_1Collar.unif_of_arcData B hs
      (Lib.N74_1Ubc.arcData_of_geom B hB hs (Lib.N74_1Cut.arcGeom_of_chart B hB hs
        fun d hd => Lib.N74_1Acc.chartAcc_of_sep B hB hs hd (Lib.N74_1Sep.chartSep B hB hs d)))))

theorem n74_2 (q ρ μ : ℝ) (hq : 0 < q ∧ q < 4) (hρ : avoid q ≤ ρ) :
    ordinaryReverse q ρ μ := by
  exact Lib.N74_2.n74_2_of n74_0 q ρ μ hq hρ

theorem n74_3 (K ρ μ : ℝ) (hK : 4 < K ∧ K ≤ 8) :
    (0 ≤ ρ → ordinaryReverse K ρ μ) ∧
    (K < 8 → K/2-4 ≤ ρ → ρ < 0 →
      let r := (ρ+2)*lam K
      ordinaryReverse (dual K) (r/lam (dual K)-2)
        (Real.sqrt K * μ / Real.sqrt (dual K)) → ordinaryReverse K ρ μ) := by
  exact Lib.N74_3Fin.n74_3_of @n53_5 @n74_0 K ρ μ hK

end IGBlueprint
