import IGBlueprint.Lib.N1_1
import IGBlueprint.Lib.N1_1Access
import IGBlueprint.Lib.N1_1Stage
import IGBlueprint.Lib.N1_2Path
import IGBlueprint.Lib.N1_2Tail
import IGBlueprint.Lib.N1_2

/-!
# Node 1.3: the target as a separate mark

Proved here (the statements of `S01.lean` unfolded; this file may not import `S01`):

* `firstAtEnd_restart`: a law with the restart property (any restart rule) ends on first reaching
  the target (IG.tex 157-160), from `N1_1.firstAtEnd_of` and `N1_1.noDoubleAccess`;
* `firstAtEnd_toRight`: the property passes through the chart `s.toRight` (the representative of
  a curve moved by an isometry is the moved representative, `rep_cmap`);
* `firstAtEnd_marked`: clause 2 of node 1.3 for one `x`;
* `targetFamily_geodesic`: the geodesic is a target family (from node 1.2 at `x = 0`);
* `stageB`, `isStageLaw_stageB`, `targetConclusion_geodesic`: the geodesic has the target
  conclusion with variance `0`, through the zero-driver stage of the bare word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N1_3

open IGBlueprint IGBlueprint.Lib.N1_1
open IGBlueprint.Lib.N1_2 (axisCurve)

local notation "I" => unitInterval

/-! ### Curves moved by an isometry -/

theorem clock_rawMap {f : Sph → Sph} (hf : Iso f) (p : RawCurve) (t : I) :
    Curve.clock (rawMap hf p) t = Curve.clock p t := by
  unfold Curve.clock Curve.truncatedVariation
  simp only [rawMap_apply, show ∀ x y, sdist (f x) (f y) = sdist x y from hf]

theorem rep_cmap {f : Sph → Sph} (hf : Iso f) (c : Curve) :
    (cmap hf c).rep = rawMap hf c.rep := by
  have h1 : rawMap hf c.rep ∈ CurveRepMeasurable.CS := CurveRepMeasurable.cs_iff.2 fun t => by
    rw [clock_rawMap, clock_rawMap]
    exact CurveRepMeasurable.cs_iff.1 (CurveRepMeasurable.rep_mem c) t
  refine CurveRepMeasurable.injOn_ofRaw (CurveRepMeasurable.rep_mem _) h1 ?_
  calc Curve.ofRaw (cmap hf c).rep = cmap hf c := N1_2.ofRaw_rep (N4_3Rep.hasRep _)
    _ = cmap hf (Curve.ofRaw c.rep) := by rw [N1_2.ofRaw_rep (N4_3Rep.hasRep c)]
    _ = Curve.ofRaw (rawMap hf c.rep) := cmap_ofRaw hf _

theorem run_cmap {f : Sph → Sph} (hf : Iso f) (c : Curve) (t : ℝ) :
    (cmap hf c).run t = f (c.run t) := by
  unfold Curve.run
  split_ifs <;> simp only [rep_cmap, rawMap_apply]

theorem toRight_pole (s : Side) : s.toRight pole = pole := by
  cases s <;> rfl

theorem times_toRight (s : Side) (c : Curve) :
    (cmap (iso_toRight s) c).times pole = c.times pole := by
  ext t
  simp only [Curve.times, Set.mem_ofPred_eq, run_cmap]
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, ?_⟩
    have := congrArg s.toRight h
    rwa [toRight_invol, toRight_pole] at this
  · rintro ⟨ht, h⟩
    exact ⟨ht, by rw [h]; exact toRight_pole s⟩

/-- Ending at the first visit of the target passes through the chart `s.toRight`. -/
theorem firstAtEnd_toRight (s : Side) {μ : Measure Curve}
    (h : ∀ᵐ c ∂(inChart s.toRight μ), c.times pole = {1}) : ∀ᵐ c ∂μ, c.times pole = {1} := by
  have e : ∀ ν : Measure Curve, inChart s.toRight ν = ν.map (cmap (iso_toRight s)) := fun ν => by
    unfold inChart
    rw [map_eq_cmap' (iso_toRight s)]
  have e2 : μ = (inChart s.toRight μ).map (cmap (iso_toRight s)) := by
    rw [← e, inChart_toRight_invol]
  rw [e2]
  exact ae_map_invol (measurable_cmap _) (cmap_invol _ (toRight_invol s))
    (h.mono fun c hc => by rw [times_toRight]; exact hc)

/-! ### The path ends on first reaching the target -/

/-- **A law with the restart property ends on first reaching the target** (IG.tex 157-160). -/
theorem firstAtEnd_restart {μ : Measure Curve} {R : Curve → SphereMap → Measure Curve → Prop}
    (hchord : ∀ᵐ c ∂μ, IsChord half (pt 0) pole c ∧ volume c.realTrace = 0)
    (hR : ∀ S : PrefixStop, S.Valid → Conditional (μ.restrict S.live) S.cut S.tail
      (fun c ν => ∃ U f ν', IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧
        R c f ν' ∧ HasLawOn ν' (fun d => d.map f) ν)) :
    ∀ᵐ c ∂μ, c.times pole = {1} :=
  firstAtEnd_of (hR _ firstStop_valid) (hchord.mono fun _ h => h.1) noDoubleAccess

/-- **Clause 2 of node 1.3** for one distance: a marked family ends on first reaching the target. -/
theorem firstAtEnd_marked (s : Side) (μ : Measure Curve)
    {R : Curve → SphereMap → Measure Curve → Prop}
    (hchord : ∀ᵐ c ∂(inChart s.toRight μ), IsChord half (pt 0) pole c ∧ volume c.realTrace = 0)
    (hR : ∀ S : PrefixStop, S.Valid → Conditional ((inChart s.toRight μ).restrict S.live) S.cut
      S.tail (fun c ν => ∃ U f ν', IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧
        R c f ν' ∧ HasLawOn ν' (fun d => d.map f) ν)) :
    ∀ᵐ c ∂μ, c.times pole = {1} :=
  firstAtEnd_toRight s (firstAtEnd_restart hchord hR)

/-! ### The geodesic as a target family -/

/-- **The geodesic is a target family** (the body of `S01.TargetFamily geodesic`). -/
theorem targetFamily_geodesic :
    (∀ a : ℝ, 0 < a → inChart (dilation a) (Measure.dirac axisCurve) = Measure.dirac axisCurve) ∧
    IsProbabilityMeasure (Measure.dirac axisCurve) ∧
    (∀ᵐ c ∂(Measure.dirac axisCurve), IsChord half (pt 0) pole c ∧ volume c.realTrace = 0) ∧
    ∀ S : PrefixStop, S.Valid →
      Conditional ((Measure.dirac axisCurve).restrict S.live) S.cut S.tail
        (fun c ν => ∃ (U : Set Sph) (f : SphereMap) (ν' : Measure Curve),
          IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧
            ν' = Measure.dirac axisCurve ∧ HasLawOn ν' (fun d => d.map f) ν) := by
  have h := N1_2.clause1_of_chart .right N1_2.chart_at 0 le_rfl
  rw [show inChart Side.right.toRight (Measure.dirac axisCurve) = Measure.dirac axisCurve from
    inChart_id _] at h
  obtain ⟨hdil, hP, hch, hS⟩ := h
  refine ⟨hdil, hP, hch, fun S hSv => ?_⟩
  obtain ⟨K, hG, hK⟩ := hS S hSv
  exact ⟨K, hG, hK.mono fun c ⟨U, f, ν', hU, hf, ⟨_, _, hν'⟩, hl⟩ => ⟨U, f, ν', hU, hf, hν', hl⟩⟩

/-! ### The zero-driver stage of the bare word -/

/-- The zero-driver stage without marks: the trace is the axis `t ↦ 2i√t`. -/
def stageB : Stage where
  W := fun _ => 0
  V := fun _ _ _ => 0
  life := ⊤
  η := N1_2.eta0

theorem stageB_generated : stageB.generated := N1_2.stage0_generated .right 0

theorem stageB_frozen : stageB.toDrive.frozen .bare :=
  ⟨continuous_const, fun _ _ => continuous_const, fun _ _ _ => rfl,
    fun _ ht => absurd ht (not_le.2 ENNReal.coe_lt_top)⟩

theorem stageB_path : stageB.path = axisCurve := N1_2.stage0_path .right 0

/-- A stage with continuous coordinates is a measurable singleton. -/
theorem measurableSet_singleton_of {a₀ : Stage} (hWc : Continuous a₀.W)
    (hVc : ∀ s i, Continuous (a₀.V s i)) (hηc : Continuous a₀.η) :
    MeasurableSet ({a₀} : Set Stage) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  have hDr : Measurable (fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
    comap_measurable _
  have mD : Measurable (fun a : Stage => a.toDrive) := measurable_fst.comp hS
  have mη : Measurable (fun a : Stage => a.η) := measurable_fst.comp (measurable_snd.comp hS)
  have mηb : Measurable (fun a : Stage => decide (Continuous a.η)) :=
    measurable_snd.comp (measurable_snd.comp hS)
  have mW : Measurable (fun a : Stage => a.W) := (measurable_fst.comp hDr).comp mD
  have mV : Measurable (fun a : Stage => a.V) :=
    (measurable_fst.comp (measurable_snd.comp hDr)).comp mD
  have ml : Measurable (fun a : Stage => a.life) :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hDr))).comp mD
  have mb : Measurable (fun a : Stage => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) :=
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hDr))).comp mD
  have mVt : ∀ (s' : Side) (i : ℕ) (t : ℝ≥0), Measurable (fun a : Stage => a.V s' i t) :=
    fun s' i t => (measurable_pi_apply t).comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply s').comp mV))
  have hmeas : MeasurableSet ({a : Stage | decide (Continuous a.η) = true} ∩
      {a | decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true} ∩
      {a | a.life = a₀.life} ∩
      ⋂ t ∈ D, ({a : Stage | a.W t = a₀.W t} ∩ {a | a.η t = a₀.η t} ∩
        ⋂ i : ℕ, ({a | a.V .left i t = a₀.V .left i t} ∩
          {a | a.V .right i t = a₀.V .right i t}))) := by
    refine (((mηb (measurableSet_singleton true)).inter (mb (measurableSet_singleton true))).inter
      (ml (measurableSet_singleton _))).inter (MeasurableSet.biInter hDc fun t _ => ?_)
    exact ((((measurable_pi_apply t).comp mW) (measurableSet_singleton _)).inter
      (((measurable_pi_apply t).comp mη) (measurableSet_singleton _))).inter
      (MeasurableSet.iInter fun i => ((mVt .left i t) (measurableSet_singleton _)).inter
        ((mVt .right i t) (measurableSet_singleton _)))
  convert hmeas using 1
  ext a
  constructor
  · rintro rfl
    exact ⟨⟨⟨decide_eq_true hηc, decide_eq_true ⟨hWc, hVc⟩⟩, rfl⟩,
      Set.mem_iInter₂.2 fun t _ => ⟨⟨rfl, rfl⟩, Set.mem_iInter.2 fun i => ⟨rfl, rfl⟩⟩⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hη1 : Continuous a.η := of_decide_eq_true h1
    obtain ⟨hW1, hV1⟩ := of_decide_eq_true h2
    have h4' := fun t ht => Set.mem_iInter₂.1 h4 t ht
    have hW : a.W = a₀.W := Continuous.ext_on hDd hW1 hWc fun t ht => (h4' t ht).1.1
    have hη : a.η = a₀.η := Continuous.ext_on hDd hη1 hηc fun t ht => (h4' t ht).1.2
    have hV : a.V = a₀.V := by
      funext s' i
      refine Continuous.ext_on hDd (hV1 s' i) (hVc s' i) fun t ht => ?_
      have := Set.mem_iInter.1 (h4' t ht).2 i
      cases s'
      · exact this.1
      · exact this.2
    exact Set.mem_singleton_iff.2 (N1_2.stage_ext hW hV h3 hη)

theorem measurableSet_singleton_stageB : MeasurableSet ({stageB} : Set Stage) :=
  measurableSet_singleton_of continuous_const (fun _ _ => continuous_const) N1_2.continuous_eta0

/-- **The stage law of the bare word with variance `0`**: the point mass at `stageB`. -/
theorem isStageLaw_stageB : IsStageLaw 0 .bare (Measure.dirac stageB) := by
  obtain ⟨Ω, mΩ, P, hP, F, B, hB, -, -⟩ := InteractingSLE.OneForce.exists_filteredBrownian
  have hpath : ∀ b : ℝ≥0 → ℝ, InteractingSLE.IsIntegratedSLEPath 0 Word.bare.xL Word.bare.xR
      Word.bare.ρL Word.bare.ρR (fun _ => 0) (fun i => stageB.toDrive.left .bare i)
      (fun i => stageB.toDrive.right .bare i) b ⊤ := fun b =>
    N1_2.isIntegratedSLEPath_zero (Nat.zero_le _) (Nat.zero_le _) _ _ _ _ (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) _ _ (fun i => i.elim0)
      (fun i => i.elim0) b
  refine ⟨⟨Ω, mΩ, P⟩, fun _ => stageB, ⟨measurable_const, ⟨F, B, hP, hB, ?_, ?_, ?_,
    Eventually.of_forall fun ω => hpath _⟩, Eventually.of_forall fun _ =>
      ⟨stageB_frozen, stageB_generated⟩⟩, ⟨measurable_const.aemeasurable, ?_⟩⟩
  · intro t A _
    exact MeasurableSet.const ((t : ℝ≥0∞) < ⊤ ∧ (0 : ℝ) ∈ A)
  · intro i
    exact i.elim0
  · intro i
    exact i.elim0
  · show P.map (fun _ => stageB) = _
    rw [Measure.map_const, measure_univ, one_smul]

theorem hasLawOn_stageB : HasLawOn (Measure.dirac stageB) Stage.path (Measure.dirac axisCurve) := by
  have hae : Stage.path =ᵐ[Measure.dirac stageB] fun _ => axisCurve :=
    N1_2.ae_dirac_stage measurableSet_singleton_stageB (p := fun a => a.path = axisCurve) stageB_path
  refine ⟨⟨fun _ => axisCurve, measurable_const, hae⟩, ?_⟩
  rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

/-- **The geodesic has the target conclusion with variance `0`** (the body of
`S01.TargetConclusion geodesic 0`). -/
theorem targetConclusion_geodesic :
    0 ≤ (0 : ℝ) ∧ ∃ ν, IsStageLaw 0 .bare ν ∧ HasLawOn ν Stage.path (Measure.dirac axisCurve) ∧
      N1_2.QVBody ν 0 ∧ ∀ᵐ a ∂ν, a.life = ⊤ :=
  ⟨le_rfl, _, isStageLaw_stageB, hasLawOn_stageB,
    N1_2.qv_zero_of_W_zero (N1_2.ae_dirac_stage measurableSet_singleton_stageB
      (p := fun a : Stage => ∀ t, a.W t = 0) fun _ => rfl),
    N1_2.ae_dirac_stage measurableSet_singleton_stageB (p := fun a : Stage => a.life = ⊤) rfl⟩


end IGBlueprint.Lib.N1_3
