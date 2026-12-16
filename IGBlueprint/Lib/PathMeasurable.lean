import IGBlueprint.Lib.N4_3Start
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# The path map is almost everywhere measurable for a stage law

On the measurable set `good` of stages whose trace is continuous and converges, along rational
times, to the end point (read measurably on dyadic times below the lifetime, `endPt`), the path
parameter `fromTime` is continuous on `[0,1]`. There `path = ofRaw ∘ raw` where `raw` is
measurable into `C(I, Sph)`: by `ContinuousMap.measurable_iff_eval` it suffices to evaluate at
each `u`, and an evaluation is a limit of evaluations at times `u < 1`, where `fromTime` reads the
trace at a fixed time. Almost every stage of a stage law is generated, hence good
(`aemeasurable_path`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.PathMeasurable

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.StageLaw

attribute [local instance] sphMetric sph_secondCountable

theorem sph_borel : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] sph_borel

local notation "I" => unitInterval

/-! ### Measurable readings of a stage -/

theorem measurable_obs :
    Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) :=
  comap_measurable _

theorem measurable_eta : Measurable fun a : Stage => a.η :=
  measurable_fst.comp (measurable_snd.comp measurable_obs)

theorem measurable_eta_at (t : ℝ≥0) : Measurable fun a : Stage => a.η t :=
  (measurable_pi_apply t).comp measurable_eta

theorem measurable_life : Measurable fun a : Stage => a.life := by
  have hD : Measurable fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
    comap_measurable _
  exact (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hD))).comp
    (measurable_fst.comp measurable_obs)

theorem measurableSet_cont : MeasurableSet {a : Stage | Continuous a.η} := by
  have hf : Measurable fun a : Stage => decide (Continuous a.η) :=
    measurable_snd.comp (measurable_snd.comp measurable_obs)
  have e : {a : Stage | Continuous a.η} = (fun a : Stage => decide (Continuous a.η)) ⁻¹' {true} := by
    ext a
    simp
  rw [e]
  exact hf (measurableSet_singleton true)

/-! ### The end point read on dyadic times -/

/-- The left limit of the trace at the lifetime, on dyadic times below it. -/
def endC (a : Stage) : ℂ := limUnder atTop fun n => a.η (dB n a.life.toNNReal)

def endPt (a : Stage) : Sph := if a.life = ⊤ then pole else pt (endC a)

theorem measurable_endC : Measurable endC := by
  unfold endC
  refine (StronglyMeasurable.limUnder fun n => Measurable.stronglyMeasurable ?_).measurable
  have hG : Measurable fun q : (ℝ≥0 → ℂ) × ℕ => q.1 ((q.2 : ℝ≥0) / 2 ^ n) :=
    measurable_from_prod_countable_left fun k => by
      show Measurable fun x : ℝ≥0 → ℂ => x ((k : ℝ≥0) / 2 ^ n)
      exact measurable_pi_apply _
  exact hG.comp (measurable_eta.prodMk ((measurable_dIdx n).comp
    (ENNReal.measurable_toNNReal.comp measurable_life)))

theorem measurable_pt : Measurable pt := OnePoint.continuous_coe.measurable

theorem measurable_endPt : Measurable endPt := by
  unfold endPt
  exact Measurable.ite (measurable_life (measurableSet_singleton ⊤)) measurable_const
    (measurable_pt.comp measurable_endC)

theorem dB_zero (n : ℕ) : dB n 0 = 0 := by
  simp [dB, dIdx]

theorem endPt_eq {a : Stage} (hη : Continuous a.η) : endPt a = a.endPoint := by
  unfold endPt Stage.endPoint
  split_ifs with hl
  · rfl
  · congr 1
    apply Tendsto.limUnder_eq
    set x := a.life.toNNReal
    rcases eq_zero_or_pos x with hx | hx
    · rw [hx]
      simp only [dB_zero]
      exact tendsto_const_nhds
    · exact (hη.tendsto x).comp ((tendsto_dB hx).mono_right nhdsWithin_le_nhds)

/-! ### Good stages -/

/-- Convergence of the trace to the end point along rational times. -/
def Tail (a : Stage) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ q : ℚ, (N : ℝ) ≤ q →
    dist (pt (a.η (q : ℝ).toNNReal)) (endPt a) ≤ 1 / ((m : ℝ) + 1)

def good : Set Stage := {a | Continuous a.η ∧ Tail a}

theorem measurableSet_good : MeasurableSet good := by
  refine measurableSet_cont.inter ?_
  have hatom : ∀ (m N : ℕ) (q : ℚ), MeasurableSet {a : Stage | (N : ℝ) ≤ q →
      dist (pt (a.η (q : ℝ).toNNReal)) (endPt a) ≤ 1 / ((m : ℝ) + 1)} := by
    intro m N q
    by_cases h : (N : ℝ) ≤ q
    · have e : {a : Stage | (N : ℝ) ≤ q →
          dist (pt (a.η (q : ℝ).toNNReal)) (endPt a) ≤ 1 / ((m : ℝ) + 1)} =
          {a : Stage | dist (pt (a.η (q : ℝ).toNNReal)) (endPt a) ≤ 1 / ((m : ℝ) + 1)} :=
        Set.ext fun a => ⟨fun h' => h' h, fun h' _ => h'⟩
      rw [e]
      exact measurableSet_le ((measurable_pt.comp (measurable_eta_at _)).dist measurable_endPt)
        measurable_const
    · have e : {a : Stage | (N : ℝ) ≤ q →
          dist (pt (a.η (q : ℝ).toNNReal)) (endPt a) ≤ 1 / ((m : ℝ) + 1)} = univ :=
        Set.eq_univ_of_forall fun a h' => absurd h' h
      rw [e]
      exact MeasurableSet.univ
  have e : {a : Stage | Tail a} = ⋂ m : ℕ, ⋃ N : ℕ, ⋂ q : ℚ, {a : Stage | (N : ℝ) ≤ q →
      dist (pt (a.η (q : ℝ).toNNReal)) (endPt a) ≤ 1 / ((m : ℝ) + 1)} := by
    ext a
    simp only [Tail, mem_setOf_eq, mem_iInter, mem_iUnion]
  show MeasurableSet {a : Stage | Tail a}
  rw [e]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun q => hatom m N q

theorem tendsto_of_good {a : Stage} (ha : a ∈ good) :
    Tendsto (fun t => pt (a.η t)) atTop (𝓝 a.endPoint) := by
  obtain ⟨hη, hT⟩ := ha
  rw [← endPt_eq hη, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hT m
  refine ⟨(N : ℝ≥0), fun t ht => lt_of_le_of_lt ?_ hm⟩
  let f : ℝ → ℝ := fun s => dist (pt (a.η (max s N).toNNReal)) (endPt a)
  have hf : Continuous f :=
    (OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp
      (continuous_id.max continuous_const)))).dist continuous_const
  have hC : IsClosed {s : ℝ | f s ≤ 1 / ((m : ℝ) + 1)} := isClosed_le hf continuous_const
  have hQ : ∀ q : ℚ, f q ≤ 1 / ((m : ℝ) + 1) := by
    intro q
    rcases le_total (N : ℝ) q with h | h
    · show dist (pt (a.η (max (q : ℝ) N).toNNReal)) (endPt a) ≤ _
      rw [max_eq_left h]
      exact hN q h
    · show dist (pt (a.η (max (q : ℝ) N).toNNReal)) (endPt a) ≤ _
      rw [max_eq_right h]
      have := hN (N : ℚ) (by simp)
      simpa using this
  have hall : ∀ s : ℝ, f s ≤ 1 / ((m : ℝ) + 1) := by
    have hsub : closure (range ((↑) : ℚ → ℝ)) ⊆ {s | f s ≤ 1 / ((m : ℝ) + 1)} :=
      hC.closure_subset_iff.2 (by rintro _ ⟨q, rfl⟩; exact hQ q)
    intro s
    exact hsub (Rat.denseRange_cast s)
  have h1 := hall t
  have ht' : (N : ℝ) ≤ t := by exact_mod_cast ht
  show dist (pt (a.η t)) (endPt a) ≤ _
  simpa [f, max_eq_left ht'] using h1

theorem tendsto_end {a : Stage} (h : a.generated) :
    Tendsto (fun t => pt (a.η t)) atTop (𝓝 a.endPoint) := by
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

theorem good_of_generated {a : Stage} (h : a.generated) : a ∈ good := by
  have hη := IGBlueprint.Lib.N4_3Start.eta_continuous h
  refine ⟨hη, fun m => ?_⟩
  have hend := tendsto_end h
  rw [← endPt_eq hη, Metric.tendsto_atTop] at hend
  obtain ⟨N0, hN0⟩ := hend (1 / ((m : ℝ) + 1)) (by positivity)
  refine ⟨⌈(N0 : ℝ)⌉₊, fun q hq => (hN0 _ ?_).le⟩
  have hq0 : (0 : ℝ) ≤ q := le_trans (Nat.cast_nonneg _) hq
  rw [ge_iff_le, Real.le_toNNReal_iff_coe_le hq0]
  exact (Nat.le_ceil _).trans hq

theorem fromTime_continuousOn_of {a : Stage} (hη : Continuous a.η)
    (hend : Tendsto (fun t => pt (a.η t)) atTop (𝓝 a.endPoint)) :
    ContinuousOn a.fromTime I := by
  have hpη : Continuous fun t => pt (a.η t) := OnePoint.continuous_coe.comp hη
  have hlt : ∀ u : ℝ, u < 1 → ContinuousAt a.fromTime u := by
    intro u hu
    have hev : a.fromTime =ᶠ[𝓝 u] fun v => pt (a.η (v / (1 - v)).toNNReal) := by
      filter_upwards [Iio_mem_nhds hu] with v hv
      simp [Stage.fromTime, show v < 1 from hv]
    refine ContinuousAt.congr ?_ hev.symm
    have hr : ContinuousAt (fun v : ℝ => v / (1 - v)) u :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 (ne_of_gt hu))
    exact hpη.continuousAt.comp (continuous_real_toNNReal.continuousAt.comp hr)
  intro u hu
  rcases hu.2.lt_or_eq with h1 | h1
  · exact (hlt u h1).continuousWithinAt
  · subst h1
    have hsub : I ⊆ Iic (1 : ℝ) := fun x hx => hx.2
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
    exact hend.comp hr

theorem fromTime_continuousOn_good {a : Stage} (ha : a ∈ good) : ContinuousOn a.fromTime I :=
  fromTime_continuousOn_of ha.1 (tendsto_of_good ha)

/-! ### A measurable version of the path -/

/-- The raw path of a good stage, and the constant curve at the pole otherwise. -/
def raw (a : Stage) : RawCurve :=
  if h : a ∈ good then
    ⟨fun u => a.fromTime u, (fromTime_continuousOn_good h).comp_continuous
      continuous_subtype_val Subtype.prop⟩
  else ContinuousMap.const _ pole

theorem raw_apply (a : Stage) (u : I) : raw a u = if a ∈ good then a.fromTime u else pole := by
  unfold raw
  split_ifs <;> rfl

theorem measurable_fromTime_lt {u : ℝ} (hu : u < 1) : Measurable fun a : Stage => a.fromTime u := by
  have e : (fun a : Stage => a.fromTime u) = fun a => pt (a.η (u / (1 - u)).toNNReal) :=
    funext fun a => by simp [Stage.fromTime, hu]
  rw [e]
  exact measurable_pt.comp (measurable_eta_at _)

/-- Times below one converging to `u`. -/
def approx (u : I) (n : ℕ) : I :=
  ⟨min (u : ℝ) (1 - 1 / ((n : ℝ) + 2)), le_min u.2.1 (by
      have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
        gcongr
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      linarith), (min_le_left _ _).trans u.2.2⟩

theorem approx_lt (u : I) (n : ℕ) : ((approx u n : I) : ℝ) < 1 := by
  show min (u : ℝ) (1 - 1 / ((n : ℝ) + 2)) < 1
  refine (min_le_right _ _).trans_lt ?_
  have : 0 < 1 / ((n : ℝ) + 2) := by positivity
  linarith

theorem tendsto_approx (u : I) : Tendsto (approx u) atTop (𝓝 u) := by
  rw [tendsto_subtype_rng]
  show Tendsto (fun n : ℕ => min (u : ℝ) (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (u : ℝ))
  have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact h2
  rw [sub_zero] at h1
  have := (tendsto_const_nhds (x := (u : ℝ))).min h1
  rwa [min_eq_left u.2.2] at this

theorem measurable_raw : Measurable raw := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  refine measurable_of_tendsto_metrizable (f := fun n a => raw a (approx u n)) (fun n => ?_) ?_
  · have e : (fun a => raw a (approx u n)) =
        fun a => if a ∈ good then a.fromTime (approx u n) else pole :=
      funext fun a => raw_apply a _
    rw [e]
    exact Measurable.ite measurableSet_good (measurable_fromTime_lt (approx_lt u n))
      measurable_const
  · rw [tendsto_pi_nhds]
    intro a
    exact ((raw a).continuous.tendsto u).comp (tendsto_approx u)

theorem path_eq_raw {a : Stage} (ha : a ∈ good) : a.path = Curve.ofRaw (raw a) := by
  show Curve.ofRaw _ = Curve.ofRaw (raw a)
  congr 1
  ext u
  rw [IGBlueprint.Lib.N1_2.ofFun_spec (fromTime_continuousOn_good ha) u, raw_apply, if_pos ha]

theorem measurable_path' : Measurable fun a => Curve.ofRaw (raw a) :=
  continuous_ofRaw.measurable.comp measurable_raw

/-- **The path map is almost everywhere measurable** for every stage law. -/
theorem aemeasurable_path {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered) :
    AEMeasurable Stage.path (stageLaw k w) := by
  have hS : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (exists_isStageLaw hk hw)
  obtain ⟨e, X, ⟨-, -, hae⟩, hXa, hlaw⟩ := hS
  refine ⟨fun a => Curve.ofRaw (raw a), measurable_path', ?_⟩
  have hgood : ∀ᵐ a ∂stageLaw k w, a ∈ good := by
    rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ good) hXa measurableSet_good]
    filter_upwards [hae] with ω h
    exact good_of_generated h.2
  filter_upwards [hgood] with a ha
  exact path_eq_raw ha

end IGBlueprint.Lib.PathMeasurable
