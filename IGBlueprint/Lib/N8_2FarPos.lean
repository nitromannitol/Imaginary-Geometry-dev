/-
Node 8.2, up side: the far position read off the retained chart is a measurable function of the
chart, and it goes to minus infinity with the far wall point.
-/
import IGBlueprint.Lib.N8_2ArcDefs
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N4_5J

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor CursorGeom)
open IGBlueprint.Lib.N42_1ChartRead (K)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

private def farPt (x : ℝ) : K := ⟨realPt x, N4_5J.realPt_mem_closure x⟩

open Classical in
private def farTime (c : ℝ) (F : C(K,Sph)) : ℝ≥0∞ :=
  ⨅ q : ℚ, if 0 < (q : ℝ) ∧ (value (F (farPt (-q)))).re ≤ -c then ENNReal.ofReal q else ⊤

private theorem measurable_farTime (c : ℝ) : Measurable (farTime c) := by
  classical
  refine Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const
  have he : Measurable fun F : C(K,Sph) => F (farPt (-q)) :=
    (continuous_eval_const (farPt (-q))).measurable
  exact (MeasurableSet.const _).inter
    (measurableSet_le (Complex.measurable_re.comp (N1_1.measurable_value.comp he))
      measurable_const)

/-- The facts about the left boundary values of a chart that the far position uses. -/
private structure LeftValues (F : C(K,Sph)) : Prop where
  real : ∀ t : ℝ, 0 < t → ∃ r < 0, F (farPt (-t)) = realPt r
  mono : StrictMonoOn (fun t : ℝ => -(value (F (farPt (-t)))).re) (Ioi 0)
  top : Tendsto (fun t : ℝ => -(value (F (farPt (-t)))).re) atTop atTop

private theorem leftValues {k : ℝ} {w : Wall} {z : CodedCursor} (hz : CodeGeom k w z) :
    LeftValues z.1 := by
  obtain ⟨h0, cur, hg, hd, _, _, hch⟩ := hz
  obtain ⟨y, α, _, _, _, _, _, _, hpole, _, _, _, hsray, _, hmono, _⟩ := hg.chart_spec hd
  have hval : ∀ x : ℝ, z.1 (farPt x) = cur.chart (realPt x) := fun x => (hch (farPt x)).symm
  have hreal : ∀ t : ℝ, 0 < t → ∃ r < 0, z.1 (farPt (-t)) = realPt r := by
    intro t ht
    obtain ⟨r, hr, he⟩ := hsray (-t) (by simp only [Side.sign]; linarith)
    refine ⟨r, ?_, by rw [hval]; exact he.symm⟩
    have : 0 < Side.left.sign * r := hr
    simp only [Side.sign] at this
    linarith
  refine ⟨hreal, ?_, ?_⟩
  · intro a ha b hb hab
    have h := hmono ha hb hab
    simp only [Side.sign, neg_one_mul] at h
    simpa only [hval] using h
  have hlim : Tendsto (fun t : ℝ => farPt (-t)) atTop
      (𝓝 (⟨pole, N1_1.pole_mem_closure_half⟩ : K)) := by
    refine tendsto_subtype_rng.2 ?_
    have h1 : Tendsto (fun t : ℝ => ((-t : ℝ) : ℂ)) atTop (cocompact ℂ) :=
      Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.comp
        (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)
    have h2 := (OnePoint.tendsto_coe_infty (X := ℂ)).comp
      (by rwa [coclosedCompact_eq_cocompact])
    exact h2
  have hF : Tendsto (fun t : ℝ => z.1 (farPt (-t))) atTop (𝓝 pole) := by
    have h := (z.1.continuous.tendsto _).comp hlim
    have hp : z.1 (⟨pole, N1_1.pole_mem_closure_half⟩ : K) = pole := by
      rw [← hch]
      exact hpole
    rw [hp] at h
    exact h
  refine tendsto_atTop.2 fun R => ?_
  have hU : IsOpen (((↑) '' Metric.closedBall (0 : ℂ) R : Set (OnePoint ℂ))ᶜ) :=
    OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
  have hp : (pole : Sph) ∈ ((↑) '' Metric.closedBall (0 : ℂ) R : Set (OnePoint ℂ))ᶜ :=
    fun ⟨_, _, he⟩ => OnePoint.coe_ne_infty _ he
  filter_upwards [hF.eventually (hU.mem_nhds hp), eventually_gt_atTop 0] with t ht ht0
  obtain ⟨r, hr, he⟩ := hreal t ht0
  rw [he] at ht
  have hn : R < ‖(r : ℂ)‖ := by
    by_contra hc
    exact ht ⟨(r : ℂ), mem_closedBall_zero_iff.2 (not_lt.1 hc), rfl⟩
  rw [Complex.norm_real, Real.norm_of_nonpos hr.le] at hn
  rw [he]
  change R ≤ -((r : ℂ).re)
  rw [Complex.ofReal_re]
  exact hn.le

private theorem farTime_eq {F : C(K,Sph)} (hF : LeftValues F) {c t : ℝ} (ht : 0 < t)
    (hc : -(value (F (farPt (-t)))).re = c) : farTime c F = ENNReal.ofReal t := by
  classical
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    obtain ⟨q, _, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hb
    have htq : t < q := by
      have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).1
        (show ENNReal.ofReal t < ENNReal.ofReal q from hq1)
      exact h
    have hcond : 0 < (q : ℝ) ∧ (value (F (farPt (-q)))).re ≤ -c := by
      refine ⟨ht.trans htq, ?_⟩
      have h := hF.mono ht (ht.trans htq) htq
      simp only at h
      linarith
    refine le_trans (iInf_le _ q) ?_
    rw [if_pos hcond]
    exact le_of_lt hq2
  · refine le_iInf fun q => ?_
    split_ifs with hq
    · refine ENNReal.ofReal_le_ofReal (not_lt.1 fun hlt => ?_)
      have h := hF.mono hq.1 ht hlt
      simp only at h
      linarith [hq.2]
    · exact le_top

private theorem farTime_tendsto {F : C(K,Sph)} (hF : LeftValues F) :
    Tendsto (fun c => (farTime c F).toReal) atTop atTop := by
  classical
  refine tendsto_atTop.2 fun M => ?_
  set M' := max M 1 with hM'
  have hM0 : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  filter_upwards [eventually_gt_atTop (-(value (F (farPt (-M')))).re)] with c hc
  obtain ⟨t, htc, htM⟩ := ((tendsto_atTop.1 hF.top c).and (eventually_gt_atTop M')).exists
  obtain ⟨q, hq⟩ := exists_rat_gt t
  have ht0 : 0 < t := hM0.trans htM
  have hfin : farTime c F ≠ ⊤ := by
    have hcond : 0 < (q : ℝ) ∧ (value (F (farPt (-q)))).re ≤ -c := by
      refine ⟨ht0.trans hq, ?_⟩
      have h := hF.mono ht0 (ht0.trans hq) hq
      simp only at h
      linarith
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := q)) (le_trans (iInf_le _ q) ?_)
    rw [if_pos hcond]
  have hlow : ENNReal.ofReal M' ≤ farTime c F := by
    refine le_iInf fun p => ?_
    split_ifs with hp
    · refine ENNReal.ofReal_le_ofReal (not_lt.1 fun hlt => ?_)
      have h := hF.mono hp.1 hM0 hlt
      simp only at h
      linarith [hp.2]
    · exact le_top
  have h := ENNReal.toReal_mono hfin hlow
  rw [ENNReal.toReal_ofReal hM0.le] at h
  exact (le_max_left _ _).trans h

/-- The far position is a measurable function of the chart. -/
theorem exists_farPos {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) :
    ∃ g : ℝ → C(K,Sph) → ℝ, (∀ c, Measurable (g c)) ∧
      (∀ z : CodedCursor, CodeGeom k w z → ∀ᶠ c in atTop, ∀ x < 0,
        z.1 ⟨realPt x, N4_5J.realPt_mem_closure x⟩ = realPt (-c) → x = g c z.1) ∧
      ∀ z : CodedCursor, CodeGeom k w z → Tendsto (fun c => g c z.1) atTop atBot := by
  refine ⟨fun c F => -(farTime c F).toReal,
    fun c => (measurable_farTime c).ennreal_toReal.neg, fun z hz => ?_, fun z hz => ?_⟩
  · refine Eventually.of_forall fun c x hx he => ?_
    have hF := leftValues hz
    have hpt : farPt (-(-x)) = ⟨realPt x, N4_5J.realPt_mem_closure x⟩ := by
      unfold farPt
      simp only [neg_neg]
    have hc : -(value (z.1 (farPt (-(-x))))).re = c := by
      rw [hpt, he]
      change -(((-c : ℝ) : ℂ).re) = c
      rw [Complex.ofReal_re, neg_neg]
    have h := farTime_eq hF (neg_pos.2 hx) hc
    change x = -(farTime c z.1).toReal
    rw [h, ENNReal.toReal_ofReal (neg_pos.2 hx).le, neg_neg]
  · exact tendsto_neg_atTop_atBot.comp (farTime_tendsto (leftValues hz))

end IGBlueprint.Lib.N8_2Arc
