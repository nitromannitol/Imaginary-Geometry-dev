import IGBlueprint.Lib.N72_8FinTcsHit
import IGBlueprint.Lib.N72_8FinRidCar
import IGBlueprint.Lib.N43_3FinChoHit
import IGBlueprint.Lib.N40_4FinFbs
import IGBlueprint.Lib.N10_7FinPce
import IGBlueprint.Lib.N72_8FinTsnDefs

/-!
# Node 72.8, `CutSample`: the strands of a walk at the cuts

`ae_launchP`: a property which is almost sure for each launch of a good walk is almost sure for all launches at once. `curE`: the samples of a full set, read from their path.
`CutOK`: what is used of a strand: at the first hits after rational times the rest is a sample of the set, and the strand hits no change of the data. `ae_cut`: almost surely all
strands of a walk are such strands.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Tcs

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N47_3Fin (rt)
open IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N4_6Gen
open IGBlueprint.Lib.N62_8Fin (Sample later later_rst)
open IGBlueprint.Lib.N65_1Fin (testCarrier measurableSet_testCarrier ae_testCarrier testCarrier_at)
open IGBlueprint.Lib.N72_8Fin.Rid (read_code)
open IGBlueprint.Lib.N72_8Fin.Tsn (StS FullS)

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {i : BoundaryTurn}

/-- **All launches at once**, when the property is almost sure for each launch of a good walk. -/
theorem ae_launchP (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) {E : Set ((Word × WordLog) × (Stage × HField))} (hE : MeasurableSet E)
    (hf : ∀ g, Path k b u g → ∀ n i, u[(Outward.atStage k b u g n).index]? = some i → (Outward.atStage k b u g n).state.runs k i.θ →
      ∀ᵐ p ∂coupled k ((Outward.atStage k b u g n).state.turn k i.θ), (((Outward.atStage k b u g n).state.turn k i.θ, (Outward.atStage k b u g n).log), p) ∈ E) :
    ∀ᵐ g ∂b.law, ∀ n, Rid.LaunchL k E u (Outward.atStage k b u g n) := by
  have := prob_law hk hb
  refine ae_all_iff.2 fun n => ?_
  obtain ⟨C, m1, m2, d, Φ, γ, h⟩ := inv_all hk hb hu ha n
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) (Rid.null_launchL hE h.mo).compl ?_
  filter_upwards [h.fibers, CondKernelAe.ae_ae_condExpKernel (m := observed d) (ae_path hk hb hu ha)] with ω₀ a1 a2
  have h1 : ∀ᵐ ω ∂fib b.law d ω₀, Rid.LaunchL k E u ((Φ (d ω₀)).out ω) := by
    set S := Φ (d ω₀) with hS
    have hF := a1.2.2
    by_cases hd : S.done = false
    swap
    · exact Eventually.of_forall fun h i _ hr => absurd hr.1 hd
    cases hi : u[S.idx]? with
    | none =>
      refine Eventually.of_forall fun h i hidx _ => ?_
      have h1 : u[S.idx]? = some i := hidx
      rw [hi] at h1; exact absurd h1 (by simp)
    | some i =>
      by_cases hr : (S.turn k i).ready
      · obtain ⟨g, e, hg⟩ := (a1.2.1.and a2).exists
        have et : (Outward.atStage k b u g n).state.turn k i.θ = S.turn k i := e.turn i.θ
        have el : (Outward.atStage k b u g n).log = S.log := e.log
        have h1 := hf g hg n i (by rw [e.idx]; exact hi) ⟨by rw [e.done]; exact hd, by rw [et]; exact hr⟩
        rw [et, el, ← strand_law hk hF hd hr] at h1
        filter_upwards [ae_of_ae_map ((hF.sst.meas_strand hd i).prodMk (hF.sst.meas_src hd i)).aemeasurable h1] with h h2 j hj _
        have h3 : u[S.idx]? = some j := hj
        rw [hi] at h3
        obtain rfl := Option.some_injective _ h3
        exact h2
      · refine Eventually.of_forall fun h j hj hj' => ?_
        have h3 : u[S.idx]? = some j := hj
        rw [hi] at h3
        obtain rfl := Option.some_injective _ h3
        exact absurd hj'.2 hr
  filter_upwards [a1.2.1, h1] with ω e1 e2
  exact Rid.same_launchL e1 e2

/-! ### The samples, read from the path -/

/-- The samples of `E`, read from the path. -/
def curE (k : ℝ) (E : Set StS) : Set Sample :=
  {p | (p.1, (sampleStage (k, p.1, p.2.2), p.2.2)) ∈ E ∧ sampleStage (k, p.1, p.2.2) ∈ PathMeasurable.good ∧
    Curve.ofRaw (PathMeasurable.raw (sampleStage (k, p.1, p.2.2))) = p.2.1}

theorem measurableSet_curE {E : Set StS} (hE : MeasurableSet E) : MeasurableSet (curE k E) := by
  have h1 : Measurable fun p : Sample => sampleStage (k, p.1, p.2.2) :=
    (N10_7Fin.measurable_sample k).comp (measurable_fst.prodMk measurable_snd.snd)
  exact ((measurable_fst.prodMk (h1.prodMk measurable_snd.snd)) hE).inter ((h1 PathMeasurable.measurableSet_good).inter
    (measurableSet_eq_fun (PathMeasurable.measurable_path'.comp h1) measurable_snd.fst))

theorem full_curE (hk : flowing k) {E : Set StS} (hE : FullS k E) {w : Word} (hw : w.ready) : ∀ᵐ z ∂paired k w, (w, z) ∈ curE k E := by
  have hm : MeasurableSet {z : Curve × HField | (w, z) ∈ curE k E} := (measurable_const.prodMk measurable_id) (measurableSet_curE hE.1)
  refine (ae_map_iff (N37_3.aemeasurable_pathPair hk.1 hw.1) hm).2 ?_
  filter_upwards [hE.2 w hw, sampler.2 k ⟨hk.1, hk.2.le⟩ w hw, N37_3.ae_good2 hk.1 hw.1] with p h1 h2 h3
  have h4 : sampleStage (k, w, p.2) = p.1 := h2
  refine ⟨?_, ?_, ?_⟩
  · show (w, (sampleStage (k, w, p.2), p.2)) ∈ E
    rw [h4]; exact h1
  · show sampleStage (k, w, p.2) ∈ _
    rw [h4]; exact h3.1
  · show Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, p.2))) = p.1.path
    rw [h4, PathMeasurable.path_eq_raw h3.1]

theorem curE_spec {E : Set StS} {w : Word} {c : Curve} {g : HField} (h : (w, (c, g)) ∈ curE k E) : ∃ Y : Stage, (w, (Y, g)) ∈ E ∧ Y.path = c :=
  ⟨_, h.1, (PathMeasurable.path_eq_raw h.2.1).trans h.2.2⟩

/-! ### The strands -/

/-- The closed ball with rational data in the sphere. -/
def cbS (d : ℚ × ℚ × ℚ) : Set Sph := pt '' closedBall ((d.1 : ℂ) + (d.2.1 : ℂ) * Complex.I) d.2.2

theorem closed_cbS (d : ℚ × ℚ × ℚ) : IsClosed (cbS d) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

/-- **What is used of the strand `X`** of the word `v` with the field `g`, launched with the log `l`. -/
structure CutOK (k : ℝ) (E : Set StS) (b : Steps) (l : WordLog) (v : Word) (X : Stage) (g : HField) : Prop where
  gen : X ∈ Gen
  test : ∀ (q : ℚ) (d : ℚ × ℚ × ℚ) (σ : ℝ≥0), tq (rt q) (cbS d) l X = σ → 0 < σ → (σ : ℝ≥0∞) < X.life →
    futureStage X σ ∈ Gen ∧ ∃ Y : Stage, (X.reword v σ, (Y, X.active k g σ)) ∈ E ∧ Y.path = X.liftedFuture σ
  miss : ∀ y ∈ b.changes, ∀ q : ℚ, 0 < q → X.life ≤ tq (rt q) {realPt y} l X

/-- The strand hits no change of the data. -/
theorem miss_ae (hk : flowing k) (ha : b.permits k u) {g : HField} (P : Path k b u g) {n : ℕ} (hi : u[(Outward.atStage k b u g n).index]? = some i)
    (hr : (Outward.atStage k b u g n).state.runs k i.θ) : ∀ᵐ p ∂coupled k ((Outward.atStage k b u g n).state.turn k i.θ), ∀ y ∈ b.changes, ∀ q : ℚ, 0 < q →
      p.1.life ≤ tq (rt q) {realPt y} (Outward.atStage k b u g n).log p.1 := by
  set c := Outward.atStage k b u g n with hc
  have hiu : i ∈ u := List.mem_of_getElem? hi
  have hfit := ((P.st n).live hr.1).1
  change Fit k b u c.state.chart c.state.past c.state.w c.state.last at hfit
  have hg := hfit.geo
  have hcr : ∀ s : Side, ∀ x ∈ s.ray, crit k < (c.state.turn k i.θ).cum s |x| := fun s x hx => by
    rw [turn_eq]; exact hfit.crit hk.1 ha hiu hx
  have hfin := hg.finite_vis b.changes.finite_toSet
  have h1 := ae_strand hk hr.2 hcr
  have h2 : ∀ᵐ a ∂stageLaw k (c.state.turn k i.θ), ∀ x ∈ {x : ℝ | (∃ s : Side, x ∈ s.ray) ∧ ∃ y ∈ (b.changes : Set ℝ), c.state.chart (realPt x) = realPt y ∧ realPt y ∉ c.state.past.trace},
      realPt x ∉ a.path.trace :=
    (ae_ball_iff hfin.countable).2 fun x hx => N43_3Fin.Cho.ae_miss_pt hk hr.2 hcr (by obtain ⟨⟨s, hs⟩, -⟩ := hx; exact ray_ne hs)
  rw [← N15_6.coupled_fst hk.1 hr.2.1] at h1 h2
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, ae_of_ae_map measurable_fst.aemeasurable h2] with p hs hm y hy q hq
  by_contra hlt
  have hlt := not_le.1 hlt
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ≥0∞) = tq (rt q) {realPt y} c.log p.1 := ⟨_, ENNReal.coe_toNNReal (ne_top_of_lt hlt)⟩
  rw [← ht] at hlt
  obtain ⟨s, hsI, h3⟩ := (tq_le_iff P hr.1 hs.reg isClosed_singleton hlt.le).1 ht.ge
  have h3 : c.state.chart (pt (p.1.η s)) = realPt y := h3
  have hs0 : 0 < s := (show 0 < rt q from Real.toNNReal_pos.2 (by exact_mod_cast hq)).trans_le hsI.1
  have hsl : (s : ℝ≥0∞) ≤ p.1.life := (ENNReal.coe_le_coe.2 hsI.2).trans hlt.le
  have h4 : 0 ≤ (p.1.η s).im := hs.reg.gen.2.1 s hsl
  have h5 : (p.1.η s).im = 0 := by
    by_contra hne
    have h6 := (hg.up (x := pt (p.1.η s)) ⟨_, lt_of_le_of_ne h4 (Ne.symm hne), rfl⟩).1
    rw [h3] at h6
    exact N7_3Fin.realPt_not_half y h6
  have h6 : p.1.η s = ((p.1.η s).re : ℂ) := Complex.ext rfl (by simp [h5])
  have h7 : (p.1.η s).re ≠ 0 := fun e' => by
    rw [e', Complex.ofReal_zero, ← hs.reg.gen.1.1] at h6
    exact hs0.ne' (hs.reg.inj hsl (by simp) h6)
  obtain ⟨σ, hσ⟩ := N19_2.exists_side h7
  have h8 : c.state.chart (realPt (p.1.η s).re) = realPt y := by rw [← h3]; exact congrArg c.state.chart (congrArg _ h6.symm)
  have h9 := hfit.exp_strand hk.1 hiu (by rw [← turn_eq]; exact hs) hsl hσ h6
  refine hm _ ⟨⟨σ, hσ⟩, y, hy, h8, h8 ▸ h9⟩ ?_
  have h10 := mem_path hs.reg.gen s
  rw [h6] at h10; exact h10

/-- The tests of the cuts. -/
def cutT (j : ℚ × (ℚ × ℚ × ℚ)) (l : WordLog) (X : Stage) : ℝ≥0∞ := tq (rt j.1) (cbS j.2) l X

/-- The strands which hit no change of the data. -/
def missE (b : Steps) : Set ((Word × WordLog) × (Stage × HField)) := {p | ∀ y ∈ b.changes, ∀ q : ℚ, 0 < q → p.2.1.life ≤ tq (rt q) {realPt y} p.1.2 p.2.1}

theorem measurableSet_missE (b : Steps) : MeasurableSet (missE b) := by
  have h1 : missE b = ⋂ y ∈ b.changes, ⋂ q : ℚ, ⋂ _ : 0 < q, {p | p.2.1.life ≤ tq (rt q) {realPt y} p.1.2 p.2.1} := by
    ext p; simp only [mem_iInter]; rfl
  rw [h1]
  refine Finset.measurableSet_biInter _ fun y _ => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (PathMeasurable.measurable_life.comp measurable_snd.fst) (measurable_tqc (rt q) {realPt y} measurable_fst.snd measurable_snd.fst)

theorem cutOK_of {E : Set StS} {l : WordLog} {v : Word} {X : Stage} {g : HField} (h1 : ((v, l), (X, g)) ∈ testCarrier k cutT (curE k E))
    (h2 : ((v, l), (X, g)) ∈ missE b) : CutOK k E b l v X g := by
  refine ⟨h1.1, fun q d σ hσ h0 hl => ?_, h2⟩
  have h4 := h1.2 (q, d)
  have e : cutT (q, d) l X = σ := hσ
  simp only [e, ENNReal.toNNReal_coe] at h4
  have h5 := h4 h0 hl
  exact ⟨h5.1, curE_spec (read_code h1.1 h0 hl h5)⟩

/-- **Almost surely all strands of a walk are good at the cuts.** -/
theorem ae_cut (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) {E : Set StS} (hE : FullS k E) :
    ∀ᵐ g ∂b.law, ∀ n i, u[(Outward.atStage k b u g n).index]? = some i → (Outward.atStage k b u g n).state.runs k i.θ →
      CutOK k E b (Outward.atStage k b u g n).log ((Outward.atStage k b u g n).state.turn k i.θ) ((Outward.atStage k b u g n).state.strand k i.θ)
        (shift (Outward.atStage k b u g n).state.h (i.θ * chi k)) := by
  have hTC : MeasurableSet (testCarrier k cutT (curE k E)) := measurableSet_testCarrier k (T := cutT) (fun j => measurable_tq _ _) (measurableSet_curE hE.1)
  filter_upwards [ae_launchP hk hb hu ha (hTC.inter (measurableSet_missE b)) fun g P n i hi hr => by
    filter_upwards [ae_testCarrier (T := fun l j => cutT j l) hk hr.2 (Outward.atStage k b u g n).log (fun j => ownT_tq _ _ _) (measurableSet_curE hE.1)
      (fun w hw => full_curE hk hE hw), miss_ae hk ha P hi hr] with p h1 h2 using ⟨h1, h2⟩] with g hg n i hi hr
  exact cutOK_of (hg n i hi hr).1 (hg n i hi hr).2

end IGBlueprint.Lib.N72_8Fin.Tcs
