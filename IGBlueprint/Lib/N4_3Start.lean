import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.StageLaw

/-!
# A chordal curve starts at the origin

`Curve.start` is continuous for the curve metric, since an order isomorphism of `[0,1]` fixes `0`
(`continuous_start`). The path of a generated stage is continuous on `[0,1]` and starts at
`η 0 = 0` (`path_start`). Through the stage law this gives `c.start = realPt 0` for almost every
chordal curve (`ae_start`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_3Start

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N4_3Rep

attribute [local instance] sphMetric sph_secondCountable

theorem start_eq_out (c : Curve) : c.start = (Quot.out c) 0 := by
  have h := start_ofRaw (Quot.out c)
  rwa [show Curve.ofRaw (Quot.out c) = c from Quot.out_eq c] at h

theorem sdist_start_le (a b : Curve) : sdist a.start b.start ≤ dist a b := by
  rw [start_eq_out, start_eq_out, dist_eq_fd]
  show sdist _ _ ≤ matchCost (Quot.out a) (Quot.out b)
  rw [IGBlueprint.Lib.CurveBorel.matchCost_eq]
  refine le_csInf (costs_nonempty _ _) ?_
  rintro _ ⟨e, rfl⟩
  have := le_mc (Quot.out a) (Quot.out b) e 0
  rwa [IGBlueprint.Lib.N1_2.orderIso_zero e] at this

theorem continuous_start : Continuous Curve.start := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
  rw [NNReal.coe_one, one_mul]
  exact (dist_le_sdist _ _).trans (sdist_start_le a b)

theorem measurableSet_start (z : Sph) : MeasurableSet {c : Curve | c.start = z} :=
  (isClosed_eq continuous_start continuous_const).measurableSet

theorem eta_continuous {a : Stage} (h : a.generated) : Continuous a.η := by
  obtain ⟨⟨-, hc, -⟩, -, hfr, -⟩ := h
  by_cases hl : a.life = ⊤
  · rw [hl] at hc
    simpa using hc
  · set L := a.life.toNNReal
    have hmem : ∀ t : ℝ≥0, min t L ∈ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} := fun t => by
      show ((min t L : ℝ≥0) : ℝ≥0∞) ≤ a.life
      rw [← ENNReal.coe_toNNReal hl]
      exact_mod_cast min_le_right t L
    have he : a.η = a.η ∘ fun t => min t L := by
      funext t
      by_cases ht : t ≤ L
      · simp [min_eq_left ht]
      · push_neg at ht
        have : a.life ≤ (t : ℝ≥0∞) := by
          rw [← ENNReal.coe_toNNReal hl]
          exact_mod_cast ht.le
        simp only [Function.comp, min_eq_right ht.le]
        exact hfr t this
    rw [he]
    exact hc.comp_continuous (continuous_id.min continuous_const) hmem

theorem fromTime_continuousOn {a : Stage} (h : a.generated) :
    ContinuousOn a.fromTime unitInterval := by
  have hη := eta_continuous h
  have hpη : Continuous fun t => pt (a.η t) := OnePoint.continuous_coe.comp hη
  have hlt : ∀ u : ℝ, u < 1 → ContinuousAt a.fromTime u := by
    intro u hu
    have hev : a.fromTime =ᶠ[𝓝 u] fun v => pt (a.η (v / (1 - v)).toNNReal) := by
      filter_upwards [Iio_mem_nhds hu] with v hv
      simp [Stage.fromTime, show v < 1 from hv]
    refine ContinuousAt.congr ?_ hev.symm
    have hr : ContinuousAt (fun v : ℝ => v / (1 - v)) u :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by
        show (1 : ℝ) - u ≠ 0
        linarith [hu] |> fun _ => sub_ne_zero.2 (ne_of_gt hu))
    exact hpη.continuousAt.comp (continuous_real_toNNReal.continuousAt.comp hr)
  intro u hu
  rcases hu.2.lt_or_eq with h1 | h1
  · exact (hlt u h1).continuousWithinAt
  · subst h1
    have hsub : unitInterval ⊆ Iic (1 : ℝ) := fun x hx => hx.2
    refine ContinuousWithinAt.mono ?_ hsub
    rw [← continuousWithinAt_Iio_iff_Iic]
    have hf1 : a.fromTime 1 = a.endPoint := by simp [Stage.fromTime]
    show Tendsto a.fromTime (𝓝[<] 1) (𝓝 (a.fromTime 1))
    rw [hf1]
    have hev : a.fromTime =ᶠ[𝓝[<] 1] fun v => pt (a.η (v / (1 - v)).toNNReal) :=
      eventually_nhdsWithin_of_forall fun v hv => by
        simp [Stage.fromTime, show v < 1 from hv]
    refine Tendsto.congr' hev.symm ?_
    have hr : Tendsto (fun v : ℝ => (v / (1 - v)).toNNReal) (𝓝[<] 1) atTop :=
      tendsto_real_toNNReal_atTop.comp IGBlueprint.Lib.N1_2.tendsto_ratio
    have hend : Tendsto (fun t => pt (a.η t)) atTop (𝓝 a.endPoint) := by
      obtain ⟨-, -, hfr, hinf⟩ := h
      unfold Stage.endPoint
      split_ifs with hl
      · exact hinf hl
      · apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop a.life.toNNReal] with t ht
        have : a.life ≤ (t : ℝ≥0∞) := by
          rw [← ENNReal.coe_toNNReal hl]
          exact_mod_cast ht
        rw [hfr t this]
    exact hend.comp hr

/-- The path of a generated stage starts at the origin. -/
theorem path_start {a : Stage} (h : a.generated) : a.path.start = realPt 0 := by
  unfold Stage.path
  rw [start_ofFun (fromTime_continuousOn h)]
  obtain ⟨⟨h0, -, -⟩, -⟩ := h
  simp [Stage.fromTime, h0, realPt]

/-- Almost every chordal curve starts at the origin, once the path map is almost everywhere
measurable for the stage law (without it `Measure.map` is an arbitrary point mass). -/
theorem ae_start {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered)
    (hp : AEMeasurable Stage.path (stageLaw k w)) :
    ∀ᵐ c ∂chordal k w, c.start = realPt 0 := by
  have hS : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hk hw)
  obtain ⟨e, X, ⟨-, -, hae⟩, hXa, hlaw⟩ := hS
  have hG := measurableSet_start (realPt 0)
  unfold chordal
  rw [ae_map_iff hp hG]
  set g := hp.mk Stage.path
  have hgm : Measurable g := hp.measurable_mk
  have hpg : Stage.path =ᵐ[stageLaw k w] g := hp.ae_eq_mk
  have hpg' : ∀ᵐ y ∂(e.law.map X), Stage.path y = g y := by
    rw [hlaw]
    exact hpg
  have h1 : ∀ᵐ a ∂stageLaw k w, (g a).start = realPt 0 := by
    rw [← hlaw, ae_map_iff (p := fun a : Stage => (g a).start = realPt 0) hXa (hgm hG)]
    have h2 := ae_of_ae_map hXa hpg'
    filter_upwards [h2, hae] with ω h3 h4
    show (g (X ω)).start = realPt 0
    rw [← h3]
    exact path_start h4.2
  filter_upwards [h1, hpg] with a h3 h4
  rw [h4]
  exact h3

end IGBlueprint.Lib.N4_3Start
