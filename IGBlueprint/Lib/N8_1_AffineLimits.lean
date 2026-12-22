import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N1_1RestartJoin
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

local instance : CompactSpace N42_1ChartRead.K :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact

private theorem d8_le (x y : Sph) : dist x y ≤ Real.pi * CurveBorel.sarg x y :=
  (CurveBorel.dist_le_sdist x y).trans (CurveBorel.sdist_le_pi_mul x y)

private theorem g8_one (z : ℂ) : 1 ≤ Real.sqrt (1 + ‖z‖ ^ 2) :=
  Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))

private theorem d8_trans (a b : ℂ) (c : ℝ) (h : ‖a - b‖ ≤ c) : dist (pt a) (pt b) ≤ Real.pi * c := by
  refine (d8_le _ _).trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
  change ‖a - b‖ / (Real.sqrt (1 + ‖a‖ ^ 2) * Real.sqrt (1 + ‖b‖ ^ 2)) ≤ c
  refine le_trans (div_le_self (norm_nonneg _) ?_) h
  exact one_le_mul_of_one_le_of_one_le (g8_one a) (g8_one b)

theorem AffineLimits {x : ℝ} {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => translateCode (v n)) atTop (𝓝 (translateCode x)) ∧
    Tendsto (fun n => Curve.ofRaw (rawLine (v n))) atTop (𝓝 (Curve.ofRaw (rawLine x))) ∧
    (∀ z : Sph, dist (dilation x z) z ≤ Real.pi * |x - 1|) := by
  refine ⟨?_,?_,?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    have h0 : Tendsto (fun n => Real.pi * |v n - x|) atTop (𝓝 0) := by
      simpa using (hv.sub_const x).abs.const_mul Real.pi
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h0
    apply (ContinuousMap.dist_le (by positivity)).2
    rintro ⟨z,hz⟩
    change dist (translate (v n : ℂ) z) (translate (x : ℂ) z) ≤ _
    induction z using OnePoint.rec with
    | infty =>
      change dist (OnePoint.infty : Sph) OnePoint.infty ≤ _
      rw [dist_self]; positivity
    | coe z =>
      change dist (pt (z + (v n : ℂ))) (pt (z + (x : ℂ))) ≤ _
      apply d8_trans
      rw [add_sub_add_left_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  · have hc : Continuous rawLine := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        ((continuous_subtype_val.comp continuous_snd).mul continuous_fst))
    exact ((CurveBorel.continuous_ofRaw.comp hc).tendsto x).comp hv
  · intro z
    induction z using OnePoint.rec with
    | infty =>
      change dist (OnePoint.infty : Sph) OnePoint.infty ≤ _
      rw [dist_self]; positivity
    | coe z =>
      change dist (pt ((x:ℂ) * z)) (pt z) ≤ _
      refine (d8_le _ _).trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
      change ‖(x:ℂ) * z - z‖ / (Real.sqrt (1 + ‖(x:ℂ) * z‖ ^ 2) * Real.sqrt (1 + ‖z‖ ^ 2)) ≤ _
      have hn : ‖(x:ℂ) * z - z‖ = |x - 1| * ‖z‖ := by
        rw [← sub_one_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
      have hz : ‖z‖ ≤ Real.sqrt (1 + ‖z‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
      have hd : ‖z‖ ≤ Real.sqrt (1 + ‖(x:ℂ) * z‖ ^ 2) * Real.sqrt (1 + ‖z‖ ^ 2) :=
        hz.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (g8_one _))
      have hp : 0 < Real.sqrt (1 + ‖(x:ℂ) * z‖ ^ 2) * Real.sqrt (1 + ‖z‖ ^ 2) :=
        mul_pos (lt_of_lt_of_le one_pos (g8_one _)) (lt_of_lt_of_le one_pos (g8_one _))
      rw [hn, div_le_iff₀ hp]
      exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)

end IGBlueprint.Lib.N8_1StageAlign
