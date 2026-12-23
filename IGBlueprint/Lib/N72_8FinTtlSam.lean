import IGBlueprint.Lib.N72_8FinTsnDefs
import IGBlueprint.Lib.N65_1FinRnd
import IGBlueprint.Lib.N62_8FinSt
import IGBlueprint.Lib.N62_8FinStDet
import IGBlueprint.Lib.N62_8FinRdMean
import IGBlueprint.Lib.N62_8FinRig

/-!
# Node 72.8, `TurnPlane`: what is used of a sample

`exists_nice`: one full set of samples whose stages are regular, whose paths meet the line only at points with a reading above `-2` and below `avoid k`, and
whose fields have the boundary heights of the word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Ttl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N62_8Fin (Reads StageGoodD CoreSet core_facts ae_coreSet measurableSet_coreSet stageStepD)
open IGBlueprint.Lib.N72_8Fin.Tsn (FullS StS)

/-- The clock of a stage: the time of the trace at the time of the path. -/
structure Clk (X : Stage) (τ : ℝ → ℝ≥0) : Prop where
  mono : StrictMonoOn τ (Ico 0 1)
  cont : ContinuousOn τ (Ico 0 1)
  zero : τ 0 = 0
  lt : ∀ u ∈ Ico (0 : ℝ) 1, (τ u : ℝ≥0∞) < X.life
  surj : ∀ t : ℝ≥0, (t : ℝ≥0∞) < X.life → ∃ u ∈ Ico (0 : ℝ) 1, τ u = t
  run : ∀ u ∈ Ico (0 : ℝ) 1, X.path.run u = pt (X.η (τ u))

/-- What is used of a sample. -/
structure Nice (k : ℝ) (w : Word) (X : Stage) (h : HField) : Prop where
  ready : w.ready
  reg : Reg w X
  clk : ∃ τ, Clk X τ
  start : X.path.run 0 = pt 0
  up : ∀ t ∈ Ico (0 : ℝ) 1, ∃ z : ℂ, 0 ≤ z.im ∧ X.path.run t = pt z
  inj : InjOn X.path.run (Ico 0 1)
  leaves : ∀ s t : ℝ, 0 ≤ s → s < t → t < 1 → ∃ r ∈ Ioo s t, X.path.run r ∈ half
  hit : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s : Side, ∀ x ∈ s.ray, X.path.run t = realPt x → x ∉ w.marks → -2 < w.cum s |x| ∧ w.cum s |x| < avoid k
  passive : ∀ s J q, OpenReading w s J q → ∀ x ∈ J, x ∈ w.marks → ∀ t ∈ Ioo (0 : ℝ) 1, X.path.run t ≠ realPt x
  reads : Reads k w h

/-- **The reading at a visited point.** -/
theorem visit_low' {k : ℝ} {S : Set N62_8Fin.Sample} (hS : ∀ p ∈ S, p.1.ready) {v : Word} {a : Stage} {g : HField} (hR : Reg v a) (hg : StageGoodD k S v a g)
    {T : ℝ≥0} (h0 : 0 < T) (hT : (T : ℝ≥0∞) < a.life) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (he : a.η T = (x : ℂ)) (hm : x ∉ v.marks) : -2 < v.cum s |x| := by
  have hv := hg.ready.1
  have h1 : ∀ᶠ y : ℝ in 𝓝 x, y ∈ s.ray ∧ y ∉ v.marks ∧ v.cum s |y| = v.cum s |x| :=
    Filter.Eventually.and (show ∀ᶠ y : ℝ in 𝓝 x, 0 < s.sign * y from
      (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hx)) (Filter.Eventually.and (show ∀ᶠ y : ℝ in 𝓝 x, y ∉ v.marks from
      (N7_1H.finite_marks v).isClosed.isOpen_compl.mem_nhds hm) ((continuous_abs.tendsto x).eventually (N65_1Fin.cum_flat hv hx hm)))
  have h2 : Tendsto (fun t => (a.η t).re) (𝓝 T) (𝓝 x) := by
    have h3 : Tendsto (fun t => (a.η t).re) (𝓝 T) (𝓝 (a.η T).re) := (Complex.continuous_re.comp hR.cont).tendsto T
    rwa [he, Complex.ofReal_re] at h3
  obtain ⟨u, hu, h3⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' h0).1 (mem_nhdsWithin_of_mem_nhds (h2.eventually h1))
  obtain ⟨y, hy, hland⟩ := N4_6LandingDensity.exists_landingEnd_after (w := v) (s := s) (v := v.cum s |x|) hR.gen hR.fr.1 hR.zero hg.simple hu hT
    (by rw [he]; simp) fun r hr _ => h3 hr
  have h4 := (N42_1Fin.ready_iff.1 (hS _ (hg.landing _ _ _ hland))).2 s
  rwa [(N62_8Fin.landing_facts hv hR.gen hR.fr.1 hR.zero hR.tr hland).1.1] at h4

/-- An interval of constant weight at a point which is no mark. -/
theorem open_reading {w : Word} (hw : w.ordered) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hm : x ∉ w.marks) :
    ∃ ε > 0, OpenReading w s (Ioo (x - ε) (x + ε)) (w.cum s |x|) := by
  have h1 : ∀ᶠ y : ℝ in 𝓝 x, y ∈ s.ray ∧ w.cum s |y| = w.cum s |x| :=
    Filter.Eventually.and (show ∀ᶠ y : ℝ in 𝓝 x, 0 < s.sign * y from
      (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hx)) ((continuous_abs.tendsto x).eventually (N65_1Fin.cum_flat hw hx hm))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  rw [Real.ball_eq_Ioo] at h2
  exact ⟨ε, hε, isOpen_Ioo, isConnected_Ioo (by linarith), fun y hy => (h2 y hy).1, fun y hy => (h2 y hy).2⟩

theorem nice_of {k : ℝ} {S : Set N62_8Fin.Sample} (hS : ∀ p ∈ S, p.1.ready) {w : Word} {X : Stage} {h : HField} (hR : Reg w X) (hg : StageGoodD k S w X h) : Nice k w X h := by
  obtain ⟨τ, A, hr⟩ := N62_8Fin.stage_clock hR hg.life k
  refine ⟨hg.ready, hR, ⟨τ, A.mono, A.cont, A.zero, A.lt, A.surj, hr⟩, hg.start, fun t ht => ⟨_, ?_, hr t ht⟩, hg.inj, hg.leaves, fun t ht s x hx he hm => ?_, hg.passive, hg.reads⟩
  · exact hR.gen.2.1 _ (A.lt t ht).le
  · have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have h0 : 0 < τ t := by rw [← A.zero]; exact A.mono ⟨le_rfl, one_pos⟩ ht' ht.1
    have h1 : X.η (τ t) = (x : ℂ) := OnePoint.coe_injective ((hr t ht').symm.trans he)
    refine ⟨visit_low' hS hR hg h0 (A.lt t ht') hx h1 hm, lt_of_not_ge fun h2 => ?_⟩
    obtain ⟨ε, hε, h3⟩ := open_reading hg.ready.1 hx hm
    exact hg.misses _ _ _ h3 h2 t ht ⟨x, ⟨by linarith, by linarith⟩, he.symm⟩

/-- **One full set of good samples.** -/
theorem exists_nice {k : ℝ} (hk : flowing k) : ∃ E, FullS k E ∧ ∀ w X h, (w, (X, h)) ∈ E → Nice k w X h := by
  obtain ⟨S, hS, -⟩ := N62_8Fin.rigidStep hk
  obtain ⟨E, hE, h1, h2⟩ := stageStepD hk S hS
  have hm : Measurable fun p : StS => (p.1, p.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  refine ⟨{p | (p.1, p.2.1) ∈ CoreSet} ∩ E, ⟨(hm measurableSet_coreSet).inter hE, fun w hw => ?_⟩, fun w X h hp => ?_⟩
  · have a1 := ae_coreSet hk hw
    rw [← N15_6.coupled_fst hk.1 hw.1] at a1
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable a1, h1 w hw] with p a1 a2 using ⟨a1, a2⟩
  · exact nice_of hS.2.1 (core_facts hp.1).2.1 (h2 _ hp.2)

end IGBlueprint.Lib.N72_8Fin.Ttl
