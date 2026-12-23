import IGBlueprint.Lib.ExtWangWuLevelCond
import IGBlueprint.Lib.N4_6LiftDense
import IGBlueprint.Lib.N9_2Path
import IGBlueprint.Lib.N5_2FinD
import IGBlueprint.Lib.N6_3FinKer
import IGBlueprint.Lib.N7_1Curve

/-! # Reversal of level lines from the locality of the graph

`level_line_reversal_of`: the reversal of Wang and Wu's level lines, from the first clause of node
4.1 at `q = 4`. The interior tips of the reverse line are dense, and each lies on the forward
line. The converse inclusion is the same statement for the exchanged field. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N5_2 InteractingSLE
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N2_3
open InteractingSLE.Exist.Staged InteractingSLE.Exist.Param12
open InteractingSLE.Sec2.Assembly

/-- Exchanging twice gives back the field. -/
theorem turn_turn (h : HField) : N7_1F.turn (N7_1F.turn h) = h := by
  have hJd := N7_1F.differentiableOn_J
  have hJi := N7_1F.injOn_J
  have hJm := N7_1F.mapsTo_J
  show pull N7_1F.J (-(pull N7_1F.J (-h))) = h
  rw [← pull_neg hJd hJi hJm, neg_neg, pull_comp hJd hJi hJm hJd hJi hJm]
  have e : pull (N7_1F.J ∘ N7_1F.J) h = pull (fun z => z) h :=
    pull_congr (fun z _ => InteractingSLE.WangWu.negInv_negInv z) h
  rw [e]
  have h1 := N4_6.pullAdd_id (V := hWin) le_rfl (fun _ => 0) (fun _ => rfl) h
  refine h1.trans ?_
  ext φ
  rw [N2_3R.restrictField_apply le_rfl, N2_3R.asTest_eq le_rfl]
  congr 1
  ext z
  simp [N2_3R.incl, TestFunction.monoCLM_apply]

theorem Turned.symm {w w' : Word} (h : Turned w w') : Turned w' w := by
  intro x hx
  have hx' : -x⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hx)
  obtain ⟨h1, h2⟩ := h (-x⁻¹) hx'
  rw [neg_inv_neg_inv'] at h1 h2
  exact ⟨h1.symm, fun hn => by rw [h2 fun hm => hn (h1.1 hm), neg_neg]⟩

/-- The contact step at a fixed time, under the coupled law. -/
theorem contact_coupled (h41 : Local41 4) {w w' : Word} (hw : w.ready) (hw' : w'.ordered)
    (hT : Turned w w') (h0L : (0 : ℝ) ∈ w'.sites .left) (h0R : (0 : ℝ) ∈ w'.sites .right)
    (hturn : (w'.field 4).map N7_1F.turn = w.field 4) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ p ∂coupled 4 w', Contact w t p := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  obtain ⟨ν, hπ⟩ := exists_canonCond (ρL := w'.ρL) (ρR := w'.ρR) h4 hw'
  let π : Measure (XCode w'.left.length w'.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  have : IsProbabilityMeasure π := by unfold π; infer_instance
  have : StandardBorelSpace (ULift.{0} (XCode w'.left.length w'.right.length) ×
      LQGMetric.DistOn upperHalfPlaneOpens) := standardBorel_lift _ _
  have : IsProbabilityMeasure (liftμ.{0} π) := by unfold liftμ; infer_instance
  have h := coupling_contact h41 hw hw' hT h0L h0R hturn (isOptionalHullCoupling_canon h4 hπ) ht
  refine ae_coupled_of_canon h4 hw' hπ ?_
  rw [liftμ, measurableEmbedding_liftUp.ae_map_iff] at h
  exact h

/-- **The reverse line lies on the forward line**, under the coupled law. -/
theorem trace_coupled (h41 : Local41 4) {w w' : Word} (hw : w.ready) (hw' : w'.ordered)
    (hT : Turned w w') (h0L : (0 : ℝ) ∈ w'.sites .left) (h0R : (0 : ℝ) ∈ w'.sites .right)
    (hturn : (w'.field 4).map N7_1F.turn = w.field 4) :
    ∀ᵐ p ∂coupled 4 w', p.1.path.finish = pole →
      (graphPath 4 w (N7_1F.turn p.2)).run 1 = pole →
      exchange '' p.1.path.trace ⊆ (graphPath 4 w (N7_1F.turn p.2)).trace := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hall : ∀ᵐ p ∂coupled 4 w', ∀ q : ℚ, 0 < q → Contact w (q : ℝ).toNNReal p := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < q
    · filter_upwards [contact_coupled h41 hw hw' hT h0L h0R hturn
        (t := (q : ℝ).toNNReal) (Real.toNNReal_pos.2 (by exact_mod_cast hq))] with p hp _ using hp
    · exact ae_of_all _ fun _ h => absurd h hq
  filter_upwards [hall, N4_6Gen.ae_gen_of_coupled (N37_3.coupled_spec h4 hw')] with p h1 h2 h3 h5
  have hg := N4_6Gen.generated_of_mem h2
  have hl : p.1.life = ⊤ := by
    by_contra hne
    rw [N6_3Fin.path_finish_eq hg, Stage.endPoint, if_neg hne] at h3
    exact OnePoint.coe_ne_infty _ h3
  set c := graphPath 4 w (N7_1F.turn p.2) with hc
  set T : Set Sph := {x | exchange x ∈ c.trace} with hTd
  have hTc : IsClosed T :=
    (N37_3.isCompact_trace c).isClosed.preimage N17_2Rev.continuous_exchange
  have hη : Continuous p.1.η := h2.1.1.2.2
  have hη' : Continuous fun t => pt (p.1.η t) := OnePoint.continuous_coe.comp hη
  -- every finite time
  have hfin : ∀ s : ℝ≥0, pt (p.1.η s) ∈ T := by
    have hd : Dense {s : ℝ≥0 | pt (p.1.η s) ∈ T} := by
      refine dense_of_exists_between fun a b hab => ?_
      obtain ⟨u, ⟨hu1, hu2⟩, huH⟩ := N4_6LiftDense.exists_interior_between hg h2.1.1.1 h2.1.2.1 hab
        (by rw [hl]; exact ENNReal.coe_lt_top)
      have ho : IsOpen ({s : ℝ≥0 | p.1.η s ∈ H} ∩ Ioo a b) :=
        (QuantumZipper.isOpen_H.preimage hη).inter isOpen_Ioo
      obtain ⟨_, ⟨⟨hr1, hr2⟩, ⟨r, rfl⟩⟩⟩ :=
        LocalExt.dense_range_coe_nnrat.inter_open_nonempty _ ho ⟨u, huH, hu1, hu2⟩
      refine ⟨_, ?_, hr2.1, hr2.2⟩
      have hr0 : (0 : ℚ) < (r : ℚ) := by
        have : (0 : ℝ≥0) < (r : ℝ≥0) := bot_le.trans_lt hr2.1
        exact_mod_cast this
      have e : (((r : ℚ) : ℝ)).toNNReal = (r : ℝ≥0) := by
        rw [show (((r : ℚ) : ℝ)) = ((r : ℝ≥0) : ℝ) from Rat.cast_nnratCast r, Real.toNNReal_coe]
      have := h1 r hr0 hl
      rw [e] at this
      exact this hr1 h5
    have := (hTc.preimage hη').closure_eq ▸ hd.closure_eq
    exact fun s => (this ▸ mem_univ s : s ∈ (fun t => pt (p.1.η t)) ⁻¹' T)
  rw [N9_2Path.trace_path hg]
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have hlt : ∀ v : ℝ, v < 1 → p.1.fromTime v ∈ T := fun v hv => by
    rw [Stage.fromTime, if_pos hv]
    exact hfin _
  rcases hu.2.lt_or_eq with h | rfl
  · exact hlt u h
  · have hcu := (N4_3Start.fromTime_continuousOn hg) 1 hu
    have hcu' : Tendsto p.1.fromTime (𝓝[Ico (0 : ℝ) 1] 1) (𝓝 (p.1.fromTime 1)) :=
      hcu.mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
    have hne : (𝓝[Ico (0 : ℝ) 1] (1 : ℝ)).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT one_pos]; infer_instance
    refine hTc.mem_of_tendsto hcu' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv using hlt v hv.2

/-- **A boundary line at the origin is the path of a coupled stage.** -/
theorem line_stage {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Steps} {h : Ω → HField} {X : Ω → Curve} (hX : BoundaryLine 4 b 0 0 P h X) :
    ∃ St : Ω → Stage, HasLawOn P (fun ω => (St ω, h ω)) (coupled 4 (b.word 4 0 0)) ∧
      ∀ᵐ ω ∂P, X ω = (St ω).path ∧ ((X ω).finish = pole → (b.word 4 0 0).ready) := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hwo := word_ordered b 4 0 0
  obtain ⟨-, η, ζ, hF, hA⟩ := hX
  obtain ⟨h', St, hT, -, -, hlaw, -, hae⟩ := flow_stage h4 hF
  have hh : h' = h := by
    funext ω
    ext φ
    have := hT ω φ φ (fun z => by simp)
    simpa using this
  rw [hh] at hlaw
  refine ⟨St, hlaw, ?_⟩
  filter_upwards [hA, hae] with ω h1 h2
  obtain ⟨-, hg, hl, hη, β, hp⟩ := h2
  have hpath : X ω = (St ω).path := by
    rw [h1, path_eq_ct hg, hl]
    exact ct_congr fun t ht => by rw [hη t ht, Complex.ofReal_zero, sub_zero]
  refine ⟨hpath, fun hfin => ⟨hwo, fun hthr => ?_⟩⟩
  have hfp := hp.isForcePath
  have hne : (St ω).life = ⊤ := by
    by_contra hne
    rw [hpath, N6_3Fin.path_finish_eq hg, Stage.endPoint, if_neg hne] at hfin
    exact OnePoint.coe_ne_infty _ hfin
  refine hfp.not_threshold (t := 0) (by rw [hne]; exact ENNReal.coe_lt_top) ?_
  have e0 : (St ω).W 0 = 0 := hp.1
  have e1 : (fun i => (St ω).toDrive.left (b.word 4 0 0) i 0) = (b.word 4 0 0).xL :=
    funext fun i => hfp.vL_zero i
  have e2 : (fun j => (St ω).toDrive.right (b.word 4 0 0) j 0) = (b.word 4 0 0).xR :=
    funext fun j => hfp.vR_zero j
  rw [e0, e1, e2]
  exact hthr

/-- One inclusion of the reversal, for two lines of a field and its exchange. -/
theorem line_sub (h41 : Local41 4) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {b b' : Steps} {h : Ω → HField} {X Y : Ω → Curve}
    (hT : Turned (b.word 4 0 0) (b'.word 4 0 0))
    (hturn : ((b'.word 4 0 0).field 4).map N7_1F.turn = (b.word 4 0 0).field 4)
    (hX : BoundaryLine 4 b 0 0 P h X)
    (hY : BoundaryLine 4 b' 0 0 P (fun ω => N7_1F.turn (h ω)) Y) :
    ∀ᵐ ω ∂P, (X ω).finish = pole → (Y ω).finish = pole →
      exchange '' (Y ω).trace ⊆ (X ω).trace := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  obtain ⟨St, hS, hS'⟩ := line_stage hX
  obtain ⟨Sr, hR, hR'⟩ := line_stage hY
  by_cases hw : (b.word 4 0 0).ready
  swap
  · filter_upwards [hS'] with ω h1 h2 _
    exact absurd (h1.2 h2) hw
  have hz : ∀ s : Side, (0 : ℝ) ∈ (b'.word 4 0 0).sites s := fun s =>
    mem_sites_word.2 (Or.inl rfl)
  have h1 := trace_coupled h41 hw (word_ordered b' 4 0 0) hT (hz _) (hz _) hturn
  rw [← hR.2] at h1
  have h2 := ae_of_ae_map hR.1 h1
  -- the forward line is the graph of its field
  have h3 : ∀ᵐ p ∂coupled 4 (b.word 4 0 0), graphPath 4 (b.word 4 0 0) p.2 = p.1.path := by
    have h5 := (N15_6.fieldGraph_graphPath h4 (word_ordered b 4 0 0)).2
    unfold paired at h5
    exact ae_of_ae_map (N4_1.aemeasurable_pathPair h4 (word_ordered b 4 0 0)) h5
  rw [← hS.2] at h3
  have h5 := ae_of_ae_map hS.1 h3
  filter_upwards [h2, h5, hS', hR'] with ω a1 a2 a3 a4 hXf hYf
  have a5 : graphPath 4 (b.word 4 0 0) (h ω) = X ω := a2.trans a3.1.symm
  have a6 := a1 (show (Sr ω).path.finish = pole by rw [← a4.1]; exact hYf)
  simp only [turn_turn, a5, ← a4.1] at a6
  exact a6 hXf

/-- **Reversal of level lines** (Wang and Wu, Theorem 1.1.6), from the first clause of node 4.1 at
`q = 4`. -/
theorem level_line_reversal_of (h41 : Local41 4) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (b b' : Steps) (hb : b.valid) (hb' : b'.valid) (h : Ω → HField)
    (X Y : Ω → Curve) (hX : BoundaryLine 4 b 0 0 P h X)
    (hY : BoundaryLine 4 b' 0 0 P
      (fun ω => pullAdd hWin (fun z => -z⁻¹) (fun _ => 0) (-(h ω))) Y) :
    ∀ᵐ ω ∂P, (X ω).finish = pole → (Y ω).finish = pole →
      (X ω).trace = ((Y ω).map exchange).trace := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hY' : BoundaryLine 4 b' 0 0 P (fun ω => N7_1F.turn (h ω)) Y := hY
  have law : ∀ {b₀ : Steps} {h₀ : Ω → HField} {X₀ : Ω → Curve}, BoundaryLine 4 b₀ 0 0 P h₀ X₀ →
      AEMeasurable h₀ P ∧ P.map h₀ = (b₀.word 4 0 0).field 4 := by
    intro b₀ h₀ X₀ hX₀
    obtain ⟨St, hS, -⟩ := line_stage hX₀
    refine ⟨measurable_snd.comp_aemeasurable hS.1, ?_⟩
    rw [← N37_3.coupled_snd h4 (word_ordered b₀ 4 0 0), ← hS.2,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hS.1]
    rfl
  obtain ⟨hm, hl⟩ := law hX
  obtain ⟨-, hl'⟩ := law hY'
  have t1 : ((b.word 4 0 0).field 4).map N7_1F.turn = (b'.word 4 0 0).field 4 := by
    rw [← hl, ← hl', AEMeasurable.map_map_of_aemeasurable N7_1F.measurable_turn.aemeasurable hm]
    rfl
  have t2 : ((b'.word 4 0 0).field 4).map N7_1F.turn = (b.word 4 0 0).field 4 := by
    rw [← t1, Measure.map_map N7_1F.measurable_turn N7_1F.measurable_turn,
      show N7_1F.turn ∘ N7_1F.turn = id from funext turn_turn, Measure.map_id]
  have hT := turned_of_law hb hb' t1
  have hX' : BoundaryLine 4 b 0 0 P (fun ω => N7_1F.turn (N7_1F.turn (h ω))) X := by
    simpa only [turn_turn] using hX
  filter_upwards [line_sub h41 hT t2 hX hY', line_sub h41 hT.symm t1 hY' hX'] with ω h1 h2 h3 h5
  rw [N7_1C.trace_map _ N17_2Rev.continuous_exchange]
  refine Subset.antisymm (fun x hx => ?_) (h1 h3 h5)
  exact ⟨exchange x, h2 h5 h3 ⟨x, hx, rfl⟩, N3_2.exchange_exchange x⟩

end IGBlueprint.Lib.ExtWangWuLevel
