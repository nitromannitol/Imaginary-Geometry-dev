import IGBlueprint.Lib.N40_3FinRetDefs
import IGBlueprint.Lib.ExtMillerWuSc
import IGBlueprint.Lib.N40_2RepStep
import IGBlueprint.Lib.N29_8PlaneRel

/-!
# Node 40.3: the first segments of a radial path as curves

`segC n W`: the segment of the tips up to the time `1/(n+1)` as a curve. It is a measurable function of the driver, since a
continuous curve is a Borel function of its values at the rational times. `Beg d W W'`: near their start two radial paths
have common points in the disk of dimension more than `d`, on every first segment. This is a Borel property of the pair of
the drivers (`measurableSet_beg`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N23_1Fin

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- Rational times. -/
abbrev Qt := {u : unitInterval // u ∈ range fun q : {q : ℚ // (q : ℝ) ∈ unitInterval} => (⟨(q : ℝ), q.2⟩ : unitInterval)}

instance : Countable Qt := (countable_range _).to_subtype

theorem dense_qt : Dense (range fun q : {q : ℚ // (q : ℝ) ∈ unitInterval} => (⟨(q : ℝ), q.2⟩ : unitInterval)) := by
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases h : (u : ℝ) < 1
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_min (by linarith : (u : ℝ) < u + ε) h)
    have hq : (q : ℝ) ∈ unitInterval := ⟨u.2.1.trans h1.le, h2.le.trans (min_le_right _ _)⟩
    refine ⟨_, ⟨⟨q, hq⟩, rfl⟩, ?_⟩
    rw [Subtype.dist_eq, dist_comm, Real.dist_eq, abs_of_pos (sub_pos.2 h1)]
    linarith [h2.trans_le (min_le_left _ _)]
  · have h1 : u = 1 := Subtype.ext (le_antisymm u.2.2 (not_lt.1 h))
    refine ⟨_, ⟨⟨1, by simp⟩, rfl⟩, ?_⟩
    rw [h1, Subtype.dist_eq]; simpa using hε

/-- The values at the rational times. -/
def smp (p : RawCurve) : Qt → Sph := fun u => p u.1

theorem embed_smp : MeasurableEmbedding smp := by
  have : PolishSpace RawCurve := inferInstance
  refine Continuous.measurableEmbedding (continuous_pi fun u => continuous_eval_const u.1) fun p p' h => ?_
  exact ContinuousMap.ext fun u => congrFun (Continuous.ext_on dense_qt p.continuous p'.continuous
    fun v hv => congrFun h ⟨v, hv⟩) u

/-- The last time of the segment. -/
def lst (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

theorem lst_pos (n : ℕ) : 0 < lst n := by unfold lst; positivity

theorem lst_anti {m n : ℕ} (h : m ≤ n) : lst n ≤ lst m := by
  unfold lst
  exact one_div_le_one_div_of_le (by positivity) (by simpa using h)

theorem exists_lst {ε : ℝ} (hε : 0 < ε) : ∃ n, (lst n : ℝ) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨n, by unfold lst; push_cast; exact hn⟩

/-- The segment of the tips up to the time `1/(n+1)`. -/
def segC (n : ℕ) (W : Angle) : Curve :=
  Curve.ofRaw (embed_smp.invFun fun u : Qt => pt (N20_1T.tipM (lst n * Real.toNNReal (u.1 : ℝ)) W))

theorem measurable_segC (n : ℕ) : Measurable (segC n) := by
  refine CurveBorel.continuous_ofRaw.measurable.comp (embed_smp.measurable_invFun.comp
    (measurable_pi_iff.2 fun u => OnePoint.continuous_coe.measurable.comp (N20_1T.measurable_tipM _)))

theorem segC_trace (n : ℕ) {W : Angle} (h : AllGen W) :
    (segC n W).finiteTrace = radialTip W '' Icc 0 (lst n) := by
  have ht := h.tip0
  set p : RawCurve := ⟨fun u => pt (radialTip W (lst n * Real.toNNReal (u : ℝ))), OnePoint.continuous_coe.comp (ht.comp
    (continuous_const.mul (continuous_real_toNNReal.comp continuous_subtype_val)))⟩ with hp
  have e : segC n W = Curve.ofRaw p := by
    unfold segC
    have : (fun u : Qt => pt (N20_1T.tipM (lst n * Real.toNNReal (u.1 : ℝ)) W)) = smp p := by
      funext u
      rw [N20_1T.tipM_eq h.cont (h.gen0 _)]; rfl
    rw [this, embed_smp.leftInverse_invFun p]
  rw [e]
  show pt ⁻¹' (Curve.ofRaw p).trace = _
  rw [N15_3G1Cut.trace_ofRaw]
  ext z
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨lst n * Real.toNNReal (u : ℝ), ⟨zero_le, mul_le_of_le_one_right zero_le (Real.toNNReal_le_one.2 u.2.2)⟩,
      OnePoint.coe_injective hu⟩
  · rintro ⟨t, ht, rfl⟩
    have h1 : (t / lst n : ℝ≥0) ≤ 1 := div_le_one_of_le₀ ht.2 zero_le
    refine ⟨⟨(t / lst n : ℝ≥0), NNReal.coe_nonneg _, by exact_mod_cast h1⟩, ?_⟩
    show pt (radialTip W (lst n * Real.toNNReal ((t / lst n : ℝ≥0) : ℝ))) = _
    rw [Real.toNNReal_coe, mul_div_cancel₀ _ (lst_pos n).ne']

/-- **Rich common part near the start.** -/
def Beg (d : ℝ) (W W' : Angle) : Prop :=
  ∀ n, ¬ dimH ((segC n W).finiteTrace ∩ (segC n W').finiteTrace ∩ D) ≤ ENNReal.ofReal d

theorem measurableSet_beg (d : ℝ) : MeasurableSet {x : Angle × Angle | Beg d x.1 x.2} := by
  have h : {x : Angle × Angle | Beg d x.1 x.2} = ⋂ n : ℕ, (fun x : Angle × Angle => (segC n x.1, segC n x.2)) ⁻¹'
      {c | dimH (c.1.finiteTrace ∩ c.2.finiteTrace ∩ D) ≤ ENNReal.ofReal d}ᶜ := by
    ext x; simp [Beg]
  rw [h]
  exact MeasurableSet.iInter fun n => (((measurable_segC n).comp measurable_fst).prodMk
    ((measurable_segC n).comp measurable_snd)) (ExtMillerWu.measurableSet_dim_open isOpen_ball d).compl

end IGBlueprint.Lib.N40_3Fin
