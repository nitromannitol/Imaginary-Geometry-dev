import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.N79_1DkfNstA
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr23
import IGBlueprint.Lib.N79_1Dkr24

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 22547 to 22622. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_P31_rayAnalytic

section Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N20_0
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped NNReal Real
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

namespace IGBlueprint.PieceRay

theorem measurable_rc : Measurable fun p : ℝ × ℂ => rc p.1 p.2 := by
  refine Measurable.prodMk ?_ (measurable_dirS.comp measurable_snd)
  refine continuous_projIcc.measurable.comp (Measurable.div ?_ ?_)
  · exact ((Real.measurable_log.comp measurable_snd.norm)).neg
  · exact Real.measurable_exp.comp measurable_fst

theorem continuousOn_rc (L : ℝ) : ContinuousOn (rc L) {z | z ≠ 0} := by
  refine ContinuousOn.prodMk ?_ continuousOn_dirS
  refine continuous_projIcc.comp_continuousOn (ContinuousOn.div_const ?_ _)
  exact ((continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz)).neg

theorem continuousOn_rc2 {P : Type*} [TopologicalSpace P] {l : P → ℝ} (hl : Continuous l) :
    ContinuousOn (fun p : P × ℂ => rc (l p.1) p.2) {p | p.2 ≠ 0} := by
  refine ContinuousOn.prodMk ?_
    (continuousOn_dirS.comp continuous_snd.continuousOn fun p hp => hp)
  refine continuous_projIcc.comp_continuousOn (ContinuousOn.div ?_ ?_ fun p _ => ?_)
  · exact ((continuous_snd.norm.continuousOn.log fun p hp => norm_ne_zero_iff.2 hp)).neg
  · exact (Real.continuous_exp.comp (hl.comp continuous_fst)).continuousOn
  · exact (Real.exp_pos _).ne'

noncomputable def ringPt (M : ℝ) (p : K2) : ℂ := Real.exp (-M * (p.1 : ℝ)) • (p.2 : ℂ)

theorem continuous_ringPt (M : ℝ) : Continuous (ringPt M) := by
  unfold ringPt
  fun_prop

theorem ringPt_mem {M : ℝ} (hM : 0 < M) (p : K2) : ringPt M p ∈ closedRing M := by
  have h1 : ‖ringPt M p‖ = Real.exp (-M * (p.1 : ℝ)) := by
    unfold ringPt
    rw [norm_smul, mem_sphere_zero_iff_norm.1 p.2.2, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  change Real.exp (-M) ≤ ‖ringPt M p‖ ∧ ‖ringPt M p‖ ≤ 1
  rw [h1]
  refine ⟨Real.exp_le_exp.2 ?_, Real.exp_le_one_iff.2 ?_⟩
  · have := mul_le_mul_of_nonneg_left p.1.2.2 hM.le
    linarith
  · have := mul_nonneg hM.le p.1.2.1
    linarith

theorem ringPt_rc {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : z ∈ closedRing M) :
    ringPt M (rc (Real.log M) z) = z := by
  have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans_le hz.1
  have hzne : z ≠ 0 := norm_pos_iff.1 hz0
  have hlog1 : -M ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le hz0).2 hz.1
  have hlog2 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hz0.le hz.2
  have hr : -Real.log ‖z‖ / M ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hM.le, (div_le_one hM).2 (by linarith)⟩
  unfold ringPt rc
  dsimp only
  rw [Real.exp_log hM, projIcc_of_mem zero_le_one hr]
  change Real.exp (-M * (-Real.log ‖z‖ / M)) • (if z = 0 then (1 : ℂ) else ‖z‖⁻¹ • z) = z
  rw [if_neg hzne, show -M * (-Real.log ‖z‖ / M) = Real.log ‖z‖ by field_simp,
    Real.exp_log hz0, smul_smul, mul_inv_cancel₀ hz0.ne', one_smul]

theorem isClosed_hit (r : ℝ) :
    IsClosed {p : C(K1, Sph) × ℂ × Sph | ∃ w : K1, dist (w : ℂ) p.2.1 ≤ r ∧ p.1 w = p.2.2} := by
  have h : IsClosed {q : (C(K1, Sph) × ℂ × Sph) × K1 |
      dist (q.2 : ℂ) q.1.2.1 ≤ r ∧ q.1.1 q.2 = q.1.2.2} := by
    have h1 : Continuous fun q : (C(K1, Sph) × ℂ × Sph) × K1 => dist (q.2 : ℂ) q.1.2.1 :=
      (continuous_subtype_val.comp continuous_snd).dist
        (continuous_fst.comp (continuous_snd.comp continuous_fst))
    refine IsClosed.inter (isClosed_le h1 continuous_const) (isClosed_eq ?_ ?_)
    · exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    · exact continuous_snd.comp (continuous_snd.comp continuous_fst)
  have e : {p : C(K1, Sph) × ℂ × Sph | ∃ w : K1, dist (w : ℂ) p.2.1 ≤ r ∧ p.1 w = p.2.2} =
      Prod.fst '' {q : (C(K1, Sph) × ℂ × Sph) × K1 |
        dist (q.2 : ℂ) q.1.2.1 ≤ r ∧ q.1.1 q.2 = q.1.2.2} := by
    ext p
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨(p, w), hw, rfl⟩
    · rintro ⟨⟨p', w⟩, hw, rfl⟩
      exact ⟨w, hw⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ h

end IGBlueprint.PieceRay

end Piece

end Part_P31_rayAnalytic

end
