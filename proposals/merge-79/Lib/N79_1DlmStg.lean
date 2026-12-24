import IGBlueprint.Lib.N79_1DlmDet
import IGBlueprint.Lib.N79_1SndRayBase
import IGBlueprint.Lib.N79_1ConUsual

/-!
# Node 79.1, a contact with line 1: the stage behind an edge line

`edge_stage`: almost surely behind every edge line of a cut there is a half-plane stage which is a good sample in the sense of node 62.8 (`StageGoodD`), and
its field is the edge field of the cut in the half disc. The proof is that of `N79_1.ae_edgeSample`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex IGBlueprint IGBlueprint.Lib
open QuantumZipper InteractingSLE

namespace IGBlueprint.Lib.N79_1Dlm

open IGBlueprint.AnnularCut IGBlueprint.Lib.N62_8Fin

/-- For almost every field of the word there is a stage with this field in the set `E`, and its path is the line of the field. -/
theorem ae_stage {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) {E : Set (Word × (Stage × HField))}
    (hE : ∀ᵐ x ∂coupled k w, (w, x) ∈ E) :
    ∀ᵐ g ∂w.field k, ∃ a : Stage, (w,(a,g)) ∈ E ∧ graphPath k w g = a.path := by
  have h3 : ∀ᵐ x ∂coupled k w, graphPath k w x.2 = x.1.path :=
    ae_of_ae_map (N37_3.aemeasurable_pathPair hk.1 hw.1) (N15_6.fieldGraph_graphPath hk.1 hw.1).2
  have h : ∀ᵐ x ∂coupled k w, (w,(x.1,x.2)) ∈ E ∧ graphPath k w x.2 = x.1.path := hE.and h3
  obtain ⟨-, f, hf, he⟩ := N37_3Stage.recovers_stage hk.1 hw.1
  have hm : Measurable fun g : HField => (f g, g) := hf.prodMk measurable_id
  have h6 : (w.field k).map (fun g => (f g, g)) = coupled k w := by
    rw [← N37_3.coupled_snd hk.1 hw.1, Measure.map_map hm measurable_snd]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [he] with x hx
    exact Prod.ext hx rfl
  rw [← h6] at h
  exact (ae_of_ae_map hm.aemeasurable h).mono fun g hg => ⟨f g, hg⟩

/-- The same for the field of steps, read at the root `x`. -/
theorem ae_stage_steps {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (x θ : ℝ) (hw : (b.word k x θ).ready)
    {E : Set (Word × (Stage × HField))} (hE : ∀ᵐ y ∂coupled k (b.word k x θ), (b.word k x θ, y) ∈ E) :
    ∀ᵐ h ∂b.law, ∃ a : Stage,
      (b.word k x θ, (a, pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h)) ∈ E ∧
      b.line k x θ h = a.path.map (translate x) := by
  have hm := N42_1WordField.steps_mean_spec hb
  have hB : IsGFFWithBoundaryData b.law id b.value b.changes :=
    N42_1WordField.gffLaw_boundary b.changes.finite_toSet hm
  have hmi : LocallyIntegrableOn b.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hz => (hm.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have : IsProbabilityMeasure b.law :=
    N25_2.isProbabilityMeasure_gffLaw
      (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl) hmi
  obtain ⟨η, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ) hB
  obtain ⟨h', hT, -, hP⟩ := N5_2Fin.flow_path hk.1 hF
    (A := fun ω => completedTrace (η ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  have hh' : h' = fun g => pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) g :=
    funext fun g => N5_2.translate_eq_pullAdd (hT g)
  have hA : AEMeasurable h' b.law := measurable_snd.aemeasurable.comp_aemeasurable hP.1
  have hlaw : b.law.map h' = (b.word k x θ).field k := by
    rw [← N37_3.paired_snd hk.1 (N5_2.word_ordered b k x θ), ← hP.2,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hP.1]
    rfl
  have h1 := ae_stage hk hw hE
  rw [← hlaw] at h1
  filter_upwards [ae_of_ae_map hA h1] with g hg
  obtain ⟨a, ha, hl⟩ := hg
  rw [hh'] at ha hl
  refine ⟨a, ha, ?_⟩
  change (graphPath k (b.word k x θ) _).map (translate x) = _
  rw [hl]

/-- The word of the edge line. -/
abbrev eW (p : PairParameters) (J : AnnularCut) (s : Bool) (c ε y : ℝ) : Word :=
  (J.edgeSteps p c ε).word p.q (-y) (pathAngle p s)

/-- A stage behind the edge line `(c, ε, y)` of the field `X`. -/
structure EdgeStage (p : PairParameters) (J : AnnularCut) (s : Bool) (c ε y : ℝ) (S : Set Sample) (X : Fld J.window) (a : Stage)
    (g : HField) : Prop where
  good : StageGoodD p.q S (eW p J s c ε y) a (pullAdd hWin (fun z => z + ((-y : ℝ) : ℂ)) (fun _ => pathAngle p s * chi p.q) g)
  field : restrictField (halfDisc c ε) g = J.edgeField p X c ε
  line : J.rawLine p s c ε y X = (a.path.map (translate ((-y : ℝ) : ℂ))).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ

theorem edge_stage_one (p : PairParameters) (J : AnnularCut) (hp : p.good) (hJ : J.marked) (s : Bool)
    (c ε : ℚ) (y : ℝ) (hok : J.refOk p s (.inr (c,ε,y))) {S : Set Sample} (hS : Carrier p.q S) :
    ∀ᵐ X ∂J.gaussian p, ∃ a g, EdgeStage p J s c ε y S X a g := by
  obtain ⟨hε, h2, hy, -, hready⟩ := id hok
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hI := IGBlueprint.Root79Line2.edgeFacts_marked p J hJ
  have w := edgeWords p J hp s
  have hF := Classical.epsilon_spec (w.member c ε y hok)
  have hk : flowing p.q := hp.1
  have hb := edgeSteps_spec p J c hε'
  set F := Classical.epsilon (J.EdgeVersion p s c ε y) with hFd
  obtain ⟨E, -, hE, hEg⟩ := stageStepD hk S hS
  have hu := ae_stage_steps hk hb.1 (-y) (pathAngle p s) hready (hE _ hready)
  have hae := edge_ae p J hI (m := c) (R := ε) (ρ := 2*(ε : ℝ)) hε' (by linarith) h2.le _ hb.1
    (G := ((J.edgeSteps p c ε).changes : Set ℝ)) (Finset.finite_toSet _) (fun t ht htG => by
      have h3 := abs_lt.1 ht
      rw [hb.2 t htG, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])])
    (Q := fun X' => ∃ g, restrictField (halfDisc c ε) g = X' ∧ ∃ a : Stage,
      (eW p J s c ε y, (a, pullAdd hWin (fun z => z + ((-y : ℝ) : ℂ)) (fun _ => pathAngle p s * chi p.q) g)) ∈ E ∧
      F X' = (a.path.map (translate ((-y : ℝ) : ℂ))).through
        (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + (c : ℝ)‖ < ε})ᶜ) (by
      filter_upwards [hF.2, hu] with g h1 h2
      obtain ⟨a, ha, he⟩ := h2
      exact ⟨g, rfl, a, ha, by rw [h1, he]⟩)
  filter_upwards [hae] with X hX
  obtain ⟨g, hg, a, ha, he⟩ := hX
  exact ⟨a, g, hEg _ ha, hg, he⟩

/-- **Every edge line of a cut.** -/
theorem edge_stage (p : PairParameters) (J : AnnularCut) (hp : p.good) (hJ : J.marked) (s : Bool) {S : Set Sample} (hS : Carrier p.q S) :
    ∀ᵐ X ∂J.gaussian p, ∀ (c ε : ℚ) (y : ℝ), J.refOk p s (.inr (c,ε,y)) → ∃ a g, EdgeStage p J s c ε y S X a g := by
  set T : Set (ℚ × ℚ × ℝ) := univ ×ˢ (univ ×ˢ insert (J.startHeight s) (range ((↑) : ℚ → ℝ))) with hT
  have hTc : T.Countable := countable_univ.prod (countable_univ.prod ((countable_range _).insert _))
  have one : ∀ i ∈ T, ∀ᵐ X ∂J.gaussian p, J.refOk p s (.inr i) → ∃ a g, EdgeStage p J s i.1 i.2.1 i.2.2 S X a g := by
    rintro ⟨c,ε,y⟩ -
    by_cases hok : J.refOk p s (.inr (c,ε,y))
    · filter_upwards [edge_stage_one p J hp hJ s c ε y hok hS] with X h _
      exact h
    · exact ae_of_all _ fun X h => absurd h hok
  filter_upwards [(ae_ball_iff hTc).2 one] with X h1 c ε y hok
  refine h1 (c,ε,y) ⟨mem_univ _, mem_univ _, ?_⟩ hok
  rcases hok.2.2.2.1 with h | ⟨x, hx⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, hx.symm⟩

end IGBlueprint.Lib.N79_1Dlm
