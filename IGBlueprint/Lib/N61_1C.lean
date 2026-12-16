import IGBlueprint.Lib.N61_1S
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N1_2Dil

/-!
# Node 61.1, step (S1): the path of a dilated stage

For a generated stage `a` and `c ≠ 0`, `k = (√c)⁻¹`, the path of the dilated stage `sdil c a` is the
path of `a` mapped by `dilation k` (`path_sdil`). The clock of the dilated stage is the clock of
`a` changed by the order isomorphism `N1_2.sigE` of `[0, 1]` (`fromTime_sdil`), and a continuous
self-map of the sphere preserves matching cost zero (`matchCost_comp_zero`), so the two raw
curves are identified in `Curve`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical Real

namespace IGBlueprint.Lib.N61_1

open IGBlueprint IGBlueprint.Lib.CurveBorel

attribute [local instance] CurveBorel.sphMetric

/-- `dilation k` is continuous on the sphere for `k ≠ 0`. -/
theorem continuous_dilation {k : ℝ} (hk : k ≠ 0) : Continuous (dilation k) := by
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
  refine OnePoint.continuous_map (continuous_const.mul continuous_id) ?_
  rw [Filter.coclosedCompact_eq_cocompact]
  exact (Homeomorph.mulLeft₀ (k : ℂ) hk').isClosedEmbedding.tendsto_cocompact

/-- A continuous self-map of the sphere preserves matching cost zero. -/
theorem matchCost_comp_zero {f : Sph → Sph} (hf : Continuous f) {p q : RawCurve}
    (h : matchCost p q = 0) :
    matchCost ((ContinuousMap.mk f hf).comp p) ((ContinuousMap.mk f hf).comp q) = 0 := by
  have hu := CompactSpace.uniformContinuous_of_continuous hf
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (matchCost_nonneg _ _)
  obtain ⟨δ, hδ, hfd⟩ := Metric.uniformContinuous_iff.1 hu (ε / 2) (by positivity)
  obtain ⟨e, he⟩ := exists_mc_lt (show matchCost p q < δ by rw [h]; exact hδ)
  refine (matchCost_le_mc _ _ e).trans ((mc_le _ _ e (r := ε) fun u => ?_).trans (by linarith))
  have h1 : dist (p u) (q (e u)) < δ :=
    ((dist_le_sdist _ _).trans (le_mc p q e u)).trans_lt he
  have h2 := hfd h1
  have h3 := sdist_le_dist (f (p u)) (f (q (e u)))
  have h4 : π / 2 * dist (f (p u)) (f (q (e u))) ≤ π / 2 * (ε / 2) :=
    mul_le_mul_of_nonneg_left h2.le (by positivity)
  have h5 : π / 2 * (ε / 2) ≤ ε := by nlinarith [Real.pi_le_four]
  exact h3.trans (h4.trans h5)

theorem mul_toNNReal_div {c : ℝ≥0} (hc : c ≠ 0) (L : ℝ≥0∞) : c * (L / c).toNNReal = L.toNNReal := by
  rw [ENNReal.toNNReal_div, ENNReal.toNNReal_coe, mul_comm]
  exact div_mul_cancel₀ _ hc

/-- The clock of the dilated stage. -/
theorem fromTime_sdil {c : ℝ≥0} (hc : c ≠ 0) (a : Stage) (u : unitInterval) :
    (sdil c a).fromTime u =
      dilation (√(c : ℝ))⁻¹ (a.fromTime (N1_2.sigE (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)) u)) := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  rw [N1_2.sigE_apply]
  rcases u.2.2.lt_or_eq with h1 | h1
  · obtain ⟨hs1, hratio⟩ := N1_2.sig_ratio hc' u.2 h1
    rw [Stage.fromTime, Stage.fromTime, if_pos h1, if_pos hs1, hratio]
    show pt ((((√(c : ℝ))⁻¹ : ℝ) : ℂ) * a.η (c * ((u : ℝ) / (1 - (u : ℝ))).toNNReal)) =
      pt ((((√(c : ℝ))⁻¹ : ℝ) : ℂ) * a.η (((c : ℝ) * ((u : ℝ) / (1 - (u : ℝ)))).toNNReal))
    rw [InteractingSLE.Sec7.Dilation.mul_toNNReal]
  · rw [h1, N1_2.sig_one hc', Stage.fromTime, Stage.fromTime, if_neg (lt_irrefl 1),
      if_neg (lt_irrefl 1)]
    unfold Stage.endPoint
    by_cases hl : a.life = ⊤
    · have hl' : (sdil c a).life = ⊤ := by
        show a.life / c = ⊤
        rw [hl]
        exact ENNReal.top_div_of_ne_top ENNReal.coe_ne_top
      rw [if_pos hl', if_pos hl]
      rfl
    · have hl' : (sdil c a).life ≠ ⊤ := ENNReal.div_ne_top hl (ENNReal.coe_ne_zero.2 hc)
      rw [if_neg hl', if_neg hl]
      show pt ((((√(c : ℝ))⁻¹ : ℝ) : ℂ) * a.η (c * (a.life / c).toNNReal)) =
        pt ((((√(c : ℝ))⁻¹ : ℝ) : ℂ) * a.η a.life.toNNReal)
      rw [mul_toNNReal_div hc]

/-- **(S1)** The path of the dilated stage is the dilated path. -/
theorem path_sdil {c : ℝ≥0} (hc : c ≠ 0) {a : Stage} (hg : a.generated) :
    (sdil c a).path = a.path.map (dilation (√(c : ℝ))⁻¹) := by
  have hk : (√(c : ℝ))⁻¹ ≠ 0 := InteractingSLE.Sec7.Dilation.inv_sqrt_ne_zero hc
  have hdc := continuous_dilation hk
  set D : C(Sph, Sph) := ⟨dilation (√(c : ℝ))⁻¹, hdc⟩ with hD
  have hga := PathMeasurable.good_of_generated hg
  have hgs := PathMeasurable.good_of_generated (generated_sdil hc hg)
  -- the raw curves
  have hraw : ∀ b : Stage, b ∈ PathMeasurable.good → ∀ u, PathMeasurable.raw b u = b.fromTime u :=
    fun b hb u => by rw [PathMeasurable.raw_apply, if_pos hb]
  have h1 : matchCost (PathMeasurable.raw (sdil c a)) (D.comp (PathMeasurable.raw a)) = 0 :=
    N1_2.matchCost_eq_zero_of (N1_2.sigE (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc))) fun u => by
      rw [hraw _ hgs, ContinuousMap.comp_apply, hraw _ hga]
      exact fromTime_sdil hc a u
  have hpa : Curve.ofRaw a.path.rep = Curve.ofRaw (PathMeasurable.raw a) := by
    rw [N1_2.ofRaw_rep (N4_3Rep.hasRep _), PathMeasurable.path_eq_raw hga]
  have h2 : matchCost (PathMeasurable.raw a) a.path.rep = 0 := by
    rw [matchCost_comm]
    exact matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact hpa)
  have h3 : matchCost (D.comp (PathMeasurable.raw a)) (D.comp a.path.rep) = 0 :=
    matchCost_comp_zero hdc h2
  have h4 : matchCost (PathMeasurable.raw (sdil c a)) (D.comp a.path.rep) = 0 :=
    le_antisymm ((matchCost_triangle _ _ _).trans (by rw [h1, h3, add_zero]))
      (matchCost_nonneg _ _)
  have hR : (Classical.epsilon fun p : RawCurve =>
      ∀ u : unitInterval, p u = (dilation (√(c : ℝ))⁻¹ ∘ a.path.run) u) = D.comp a.path.rep := by
    have hcont : ContinuousOn (dilation (√(c : ℝ))⁻¹ ∘ a.path.run) unitInterval :=
      hdc.comp_continuousOn (N1_2.continuousOn_run _)
    refine ContinuousMap.ext fun u => ?_
    rw [N1_2.ofFun_spec hcont u, ContinuousMap.comp_apply, Function.comp_apply,
      N1_2.run_eq_rep]
    rfl
  rw [PathMeasurable.path_eq_raw hgs]
  show Curve.ofRaw _ = Curve.ofRaw (Classical.epsilon fun p : RawCurve =>
      ∀ u : unitInterval, p u = (dilation (√(c : ℝ))⁻¹ ∘ a.path.run) u)
  rw [hR]
  exact Quot.sound h4

end IGBlueprint.Lib.N61_1
