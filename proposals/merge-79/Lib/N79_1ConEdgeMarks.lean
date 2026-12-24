import IGBlueprint.Lib.N79_1ConEdgeSample
import IGBlueprint.Lib.N10_7FinCap
import IGBlueprint.Lib.N11_1RepConvWord

/-! ## Edge samples whose line meets no other mark of its word -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex IGBlueprint IGBlueprint.Lib
open QuantumZipper InteractingSLE

namespace IGBlueprint.Lib.N79_1
open IGBlueprint.AnnularCut

/-- The side sums of a legal word have a floor above `-2`. -/
theorem legal_floor {w : Word} (hl : w.legal) : ∃ r : ℝ, -2 < r ∧ ∀ (σ : Side) (z : ℝ), 0 ≤ z → r ≤ w.cum σ z := by
  have hfin : ∀ σ : Side, {v : ℝ | ∃ z, 0 ≤ z ∧ w.cum σ z = v}.Finite := fun σ => by
    refine (Set.finite_range (fun S : Finset (Fin (w.atSide σ).length) => ∑ i ∈ S, ((w.atSide σ).get i).2)).subset ?_
    rintro v ⟨z, -, rfl⟩
    refine ⟨Finset.univ.filter (fun i => |((w.atSide σ).get i).1| ≤ z), ?_⟩
    simp only [Word.cum, Finset.sum_filter]
  have one : ∀ σ : Side, ∃ r : ℝ, -2 < r ∧ ∀ z : ℝ, 0 ≤ z → r ≤ w.cum σ z := fun σ => by
    have hne : {v : ℝ | ∃ z, 0 ≤ z ∧ w.cum σ z = v}.Nonempty := ⟨_, 0, le_rfl, rfl⟩
    obtain ⟨m, hm, hmin⟩ := Set.exists_min_image _ id (hfin σ) hne
    obtain ⟨z0, hz0, hmz⟩ := hm
    exact ⟨m, hmz ▸ hl.2 σ z0 hz0, fun z hz => hmin _ ⟨z, hz, rfl⟩⟩
  obtain ⟨r1, h1, k1⟩ := one .left
  obtain ⟨r2, h2, k2⟩ := one .right
  refine ⟨min r1 r2, lt_min h1 h2, fun σ z hz => ?_⟩
  cases σ
  · exact (min_le_left _ _).trans (k1 z hz)
  · exact (min_le_right _ _).trans (k2 z hz)

/-- A line of a legal word meets no mark of the word other than its root. -/
theorem ae_marks {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) (hl : w.legal) :
    ∀ᵐ a ∂stageLaw k w, ∀ z ∈ w.marks, z ≠ 0 → realPt z ∉ a.path.trace := by
  obtain ⟨r, hr, hfl⟩ := legal_floor hl
  obtain ⟨B, hB⟩ := N11_1Rep.exists_cum_le w
  have hcount : w.marks.Countable := by
    unfold Word.marks InteractingSLE.forceJumpSet
    exact Set.toFinite _ |>.countable
  refine (ae_ball_iff hcount).2 fun z _ => ?_
  by_cases hz : z = 0
  · exact ae_of_all _ fun a h => absurd hz h
  have hb : ∀ σ x, 0 ≤ x → |w.cum σ x| ≤ max B 0 := fun σ x hx => (hB σ x hx).trans (le_max_left _ _)
  have key : ∀ σ : Side, σ.sign * |z| = z → ∀ᵐ a ∂stageLaw k w, z ≠ 0 → realPt z ∉ a.path.trace := fun σ hσ => by
    have h1 := N10_7Fin.no_real hk hr (le_max_right B 0) (s := σ) hw hb (abs_pos.2 hz)
      (fun x hx => hfl σ x hx.1)
    rw [hσ] at h1
    exact (ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hw.1) h1).mono fun a h _ => h
  rcases lt_or_gt_of_ne hz with h | h
  · exact key .left (by simp [Side.sign, abs_of_neg h])
  · exact key .right (by simp [Side.sign, abs_of_pos h])

theorem ae_usual_also {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) (hl : w.legal)
    {C : Set (Word × (Curve × HField))} (hC : MeasurableSet C)
    (hfull : ∀ u : Word, u.ready → ∀ᵐ z ∂paired k u, (u,z) ∈ C) {Q : Stage → Prop} (hQ : ∀ᵐ a ∂stageLaw k w, Q a) :
    ∀ᵐ g ∂w.field k, ∃ a : Stage, Usual k w C a g ∧ Q a := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have h1 : ∀ᵐ p ∂coupled k w, p.1.generated ∧ N2_8.SimpleStage p.1 ∧ p.1.W 0 = 0 ∧ p.1.life = ⊤ := by
    have h := N7_2Fin.ae_facts ho hw
    rw [← N15_6.coupled_fst hk.1 hw.1] at h
    exact (ae_of_ae_map measurable_fst.aemeasurable h).mono fun p hp =>
      ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2 hl⟩
  have h2 : ∀ᵐ p ∂coupled k w, Continuous p.1.W :=
    (N4_6Gen.ae_gen_of_coupled (N37_3.coupled_spec hk.1 hw.1)).mono fun p hp => hp.1.1.1
  have h3 : ∀ᵐ p ∂coupled k w, graphPath k w p.2 = p.1.path :=
    ae_of_ae_map (N37_3.aemeasurable_pathPair hk.1 hw.1) (N15_6.fieldGraph_graphPath hk.1 hw.1).2
  have h4 := N62_4.ae_restartCarrier hk.1 hw.1 hC hfull
  have h5 := N62_4.ae_forceCarrier hk.1 hw.1
  have h7 : ∀ᵐ p ∂coupled k w, Q p.1 := by
    have h := hQ
    rw [← N15_6.coupled_fst hk.1 hw.1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have h : ∀ᵐ p ∂coupled k w, Usual k w C p.1 p.2 ∧ Q p.1 := by
    filter_upwards [h1, h2, h3, h4, h5, h7] with p h1 h2 h3 h4 h5 h7
    refine ⟨?_, h7⟩
    exact ⟨h1.1, h2, h1.2.2.1, h1.2.2.2, h1.2.1, (N4_5I.path_good h1.1 h1.2.1 h1.2.2.2).1, h4, h5, h3⟩
  obtain ⟨-, f, hf, he⟩ := N37_3Stage.recovers_stage hk.1 hw.1
  have hm : Measurable fun g : HField => (f g, g) := hf.prodMk measurable_id
  have h6 : (w.field k).map (fun g => (f g, g)) = coupled k w := by
    rw [← N37_3.coupled_snd hk.1 hw.1, Measure.map_map hm measurable_snd]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [he] with p hp
    exact Prod.ext hp rfl
  rw [← h6] at h
  exact (ae_of_ae_map hm.aemeasurable h).mono fun g hg => ⟨f g, hg⟩


theorem ae_usual_steps_also {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (x θ : ℝ)
    (hw : (b.word k x θ).ready) (hl : (b.word k x θ).legal)
    {C : Set (Word × (Curve × HField))} (hC : MeasurableSet C)
    (hfull : ∀ u : Word, u.ready → ∀ᵐ z ∂paired k u, (u,z) ∈ C) {Q : Stage → Prop} (hQ : ∀ᵐ a ∂stageLaw k (b.word k x θ), Q a) :
    ∀ᵐ h ∂b.law, ∃ a : Stage,
      Usual k (b.word k x θ) C a (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h) ∧
      b.line k x θ h = a.path.map (translate x) ∧ Q a := by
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
  have h1 := ae_usual_also hk hw hl hC hfull hQ
  rw [← hlaw] at h1
  filter_upwards [ae_of_ae_map hA h1] with g hg
  obtain ⟨a, ha, hq⟩ := hg
  rw [hh'] at ha
  refine ⟨a, ha, ?_, hq⟩
  change (graphPath k (b.word k x θ) _).map (translate x) = _
  rw [ha.line]

theorem ae_edgeSample_marks (p : PairParameters) (J : AnnularCut) (hp : p.good) (hJ : J.marked) (s : Bool)
    (c ε : ℚ) (y : ℝ) (hok : J.refOk p s (.inr (c,ε,y))) (hl : (eWord p J s c ε y).legal)
    {C : Set (Word × (Curve × HField))} (hC : MeasurableSet C)
    (hfull : ∀ u : Word, u.ready → ∀ᵐ z ∂paired p.q u, (u,z) ∈ C) :
    ∀ᵐ X ∂J.gaussian p, ∃ a g, EdgeSample p J s c ε y C X a g ∧
      ∀ z ∈ (eWord p J s c ε y).marks, z ≠ 0 → realPt z ∉ a.path.trace := by
  obtain ⟨hε, h2, hy, -, hready⟩ := id hok
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hI := IGBlueprint.Root79Line2.edgeFacts_marked p J hJ
  have w := J.edgeWords p hp s
  have hF := Classical.epsilon_spec (w.member c ε y hok)
  have hk : flowing p.q := hp.1
  have hb := edgeSteps_spec p J c hε'
  set F := Classical.epsilon (J.EdgeVersion p s c ε y) with hFd
  have hu := ae_usual_steps_also hk hb.1 (-y) (pathAngle p s) hready hl hC hfull
    (ae_marks (w := eWord p J s c ε y) ⟨hk.1, hk.2.le⟩ hready hl)
  have hae := edge_ae p J hI (m := c) (R := ε) (ρ := 2*(ε : ℝ)) hε' (by linarith) h2.le _ hb.1
    (G := ((J.edgeSteps p c ε).changes : Set ℝ)) (Finset.finite_toSet _) (fun t ht htG => by
      have h3 := abs_lt.1 ht
      rw [hb.2 t htG, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])])
    (Q := fun X' => ∃ g, restrictField (halfDisc c ε) g = X' ∧ ∃ a : Stage,
      Usual p.q (eWord p J s c ε y) C a
        (pullAdd hWin (fun z => z + ((-y : ℝ) : ℂ)) (fun _ => pathAngle p s * chi p.q) g) ∧
      F X' = (a.path.map (translate ((-y : ℝ) : ℂ))).through
        (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + (c : ℝ)‖ < ε})ᶜ ∧
      ∀ z ∈ (eWord p J s c ε y).marks, z ≠ 0 → realPt z ∉ a.path.trace) (by
      filter_upwards [hF.2, hu] with g h1 h2
      obtain ⟨a, ha, he, hm⟩ := h2
      exact ⟨g, rfl, a, ha, by rw [h1, he], hm⟩)
  filter_upwards [hae] with X hX
  obtain ⟨g, hg, a, ha, he, hm⟩ := hX
  exact ⟨a, g, ⟨ha, hg, he⟩, hm⟩


end IGBlueprint.Lib.N79_1
