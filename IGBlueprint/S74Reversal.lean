import IGBlueprint.Lib.N74_1Sep
import IGBlueprint.S73Changes
import IGBlueprint.S53Dual

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def ordinaryReverse (q ρ μ : ℝ) :=
  let P := wpTrace q ρ μ
  P.map invertedReverse = P ∧
    P.map (conjugateCurve ∘ invertedReverse) = wpTrace q ρ (-μ)

def slitCrossRatio (e : PlaneRay) (n : ℕ) (R : ℝ) :=
  let A := e.path
  let p := A.run (A.firstRadius (Real.exp (-(n : ℝ))/8))
  let b := A.run (A.lastRadius (8*Real.exp n))
  ∃ (f : SphereMap) (p₁ p₂ b₁ b₂ : ℂ),
    Extended f disc A.traceᶜ ∧
    (∀ z ∈ ({p₁,p₂,b₁,b₂} : Set ℂ), z ∈ frontier D) ∧
    (∃ θ₁ θ₂ θ₃ θ₄ : ℝ, p₁ = cis θ₁ ∧ p₂ = cis θ₂ ∧ b₁ = cis θ₃ ∧ b₂ = cis θ₄ ∧
      θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < θ₄ ∧ θ₄ < θ₁ + 2 * π) ∧
    f (pt p₁) = p ∧ f (pt p₂) = p ∧ p₁ ≠ p₂ ∧
    f (pt b₁) = b ∧ f (pt b₂) = b ∧ b₁ ≠ b₂ ∧
    R = ‖p₁-p₂‖*‖b₁-b₂‖/(‖p₁-b₁‖*‖p₂-b₂‖)

def PlaneRay.seedAccess (e : PlaneRay) (t : ℝ) :=
  Classical.epsilon fun z : ℂ => z ∈ frontier D ∧ e.inv t (pt z) = pt 0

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
  sorry

theorem n74_3 (K ρ μ : ℝ) (hK : 4 < K ∧ K ≤ 8) :
    (0 ≤ ρ → ordinaryReverse K ρ μ) ∧
    (K < 8 → K/2-4 ≤ ρ → ρ < 0 →
      let r := (ρ+2)*lam K
      ordinaryReverse (dual K) (r/lam (dual K)-2)
        (Real.sqrt K * μ / Real.sqrt (dual K)) → ordinaryReverse K ρ μ) := by
  sorry

end IGBlueprint
