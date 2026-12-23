import IGBlueprint.Lib.N19_3FinDefs

/-!
# Node 19.3: the law of the arc

`front_law`: the walls of the past of a filling chord, as in `N19_1Rep.rep_front`, with the law of the path whose arm
is the arc. `arcW_ok`: this path has a good arm. `law_step`: the joint law of 19.1 with the law of the arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N19_1Cor IGBlueprint.Lib.N15_8Fin
open IGBlueprint.Lib.N19_1Rep
open IGBlueprint.Lib.FlowLineLaw (flowWord drvPath evolution_wordOf chordal_flowWord)
open IGBlueprint.Lib.N17_1Fin (Front right_wall drv_trace first_tips tn parts measurable_tn)
open IGBlueprint.Lib.N16_1Fin (stopAt mob)

attribute [-instance] curveTopology

variable {K : ℝ} {w : Word}

section Walls

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω → HField} {X : Ω → Stage} {E : History Ω}

/-- **The walls of the past, with the law of the path of the arc.** -/
theorem front_law (hK : 4 < K) (hw : w.filling K)
    (F : N17_1Fin.Frame K (pastS K w 1) (pastW K w 1) P h X E) : ∃ D : Ω → Curve, AEMeasurable D P ∧
    P.map D = chordal (dual K) (arcW K w 1) ∧
    ∀ᵐ ω ∂P, Good3 w (arm (D ω)) ((X ω).path.map exchange) := by
  have hK0 : 0 < K := by linarith
  have hk := dual_flow hK
  have h1 : (0 : ℝ) < 1 := one_pos
  set spec := boundaryWalkSpec (pastS K w 1).value (pastS K w 1).changes (Real.pi / 2) false with hspec
  have hprog : IsBoundaryContinuedProgram spec.2.2 :=
    Theorem14.isBoundaryContinuedProgram_boundaryWalkSpec _ _ ⟨by linarith [Real.pi_pos], le_rfl⟩ _
  have hF : IsFlowLineDriver (dual K) (pastS K w 1).value (pastS K w 1).changes (Real.pi / 2) P h
      (fun t ω => (E spec 0 ω).1 t) (fun ω => (E spec 0 ω).2) := by
    refine IsStagedHistory.isFlowLineDriver_first hk.1 F.valid F.gff (F.hist spec hprog).1 rfl (t := ⊤)
      (rest := (spec.2.2).tail) ?_
    simp [hspec, boundaryWalkSpec, List.replicate_succ]
  have hAm : AEMeasurable (fun ω => drvPath (fun t => (E spec 0 ω).1 t) (E spec 0 ω).2) P := by
    obtain ⟨h₁, 𝓕, VL, VR, B, _, hC⟩ := hF
    obtain ⟨VL', VR', hE⟩ := evolution_wordOf hC.1
    exact ExtYu.aemeasurable_drvPath
      (w := flowWord (dual K) (pastS K w 1).value (pastS K w 1).changes (Real.pi / 2)) hk.1 hE
  have hAl : P.map (fun ω => drvPath (fun t => (E spec 0 ω).1 t) (E spec 0 ω).2) = chordal (dual K) (arcW K w 1) :=
    (chordal_flowWord hk.1 hF).symm
  have hfix := (arcW_facts hK hw h1).and (arcW_end hK hw h1)
  rw [← hAl] at hfix
  have hspec0 : spec.2.2[0]? = some (Sum.inl (Real.pi / 2, ⊤)) := by
    simp [hspec, boundaryWalkSpec, List.replicate_succ]
  refine ⟨_, hAm, hAl, ?_⟩
  filter_upwards [(F.hist spec hprog).2, ae_of_ae_map hAm hfix, past_edge hK hw h1 F, F.front hK]
    with ω h4 ⟨h5, h6, h7, h8⟩ h9 ⟨L, R, f, fL, fR⟩
  rw [inv_one] at h9
  obtain ⟨g0, hW, η, hη, hi⟩ := h4 0 (Real.pi / 2) ⊤ (Chart.id.recenter 0) hspec0 (by
    rw [Theorem14.GW1Conn.run_one_boundaryWalkSpec, Exist.Staged.launches_launch, Function.update_self]
    rfl)
  rw [top_inf_eq] at hW hη hi
  have e2 : (-(Side.left.sign) * Real.pi / 2) = Real.pi / 2 := by simp [Side.sign]
  have e3 : boundaryWalkSet (dual K) (pastS K w 1) E .left ω =
      ExplState.physSet (dual K) (pastS K w 1).value (pastS K w 1).changes spec (fun k => E spec k ω) := by
    unfold boundaryWalkSet
    simp only [e2, reduceCtorEq, decide_false]
    rfl
  have hsub : (drvPath (fun t => (E spec 0 ω).1 t) (E spec 0 ω).2).finiteTrace ⊆ L.finiteTrace := by
    rw [fL, e3]
    exact (drv_trace g0 hW hη hi).trans (first_tips (D := fun j => E spec j ω) g0 hW hη)
  obtain rfl : R = alongRay .right := right_wall f (by
    rintro _ ⟨u, hu, rfl⟩
    exact (f.floorR.symm.subset ⟨h9.floor u hu, ⟨u, hu, rfl⟩⟩).1)
  obtain ⟨a1, a2, a3⟩ := arm_wall f h9 h6 h7 hsub h8
  exact ⟨⟨a1, fun q hq hm => h5.1 q hq (a3 hm), fun hn y hy hm => h5.2 hn y hy (a3 hm)⟩, h9, a2 ▸ f⟩

end Walls

/-- The arc and the past, with their laws. -/
theorem arc_past (hK : 4 < K) (hw : w.filling K) : ∃ J : Measure (Curve × Curve), IsProbabilityMeasure J ∧
    J.map Prod.fst = arcLaw K w ∧
    J.map Prod.snd = (chordal K w).map (fun c => (parts c).1) ∧
    ∀ᵐ z ∂J, Good3 w z.1 z.2 := by
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := exists_past hK hw one_pos
  obtain ⟨D, h1, h2, h3⟩ := front_law hK hw F
  have hex : Measurable fun c : Curve => c.map exchange := N61_1.measurable_cmap N17_2Rev.continuous_exchange
  have hc : AEMeasurable (fun ω => (X ω).path.map exchange) P := hex.comp_aemeasurable F.meas
  have hA : AEMeasurable (fun ω => arm (D ω)) P := measurable_arm.comp_aemeasurable h1
  have hJ := hA.prodMk hc
  refine ⟨P.map fun ω => (arm (D ω), (X ω).path.map exchange),
    (Measure.isProbabilityMeasure_map_iff hJ).2 inferInstance, ?_, ?_, ?_⟩
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hJ, arcLaw, ← h2,
      AEMeasurable.map_map_of_aemeasurable measurable_arm.aemeasurable h1]
    rfl
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hJ]
    have hm : Measurable fun c : Curve => (c.through {realPt (-1)}).map (mob 1⁻¹) :=
      (N61_1.measurable_cmap (N16_1Fin.continuous_mob _)).comp (N37_3.measurable_through isClosed_singleton)
    have e : P.map (fun ω => (X ω).path.map exchange) = (P.map fun ω => (X ω).path).map fun c => c.map exchange :=
      (AEMeasurable.map_map_of_aemeasurable hex.aemeasurable F.meas).symm
    refine Eq.trans e ?_
    rw [F.law, ← ret_law hK hw one_pos, Measure.map_map hex hm]
    congr 1
    funext c
    show ((c.through {realPt (-1)}).map (mob 1⁻¹)).map exchange = _
    rw [inv_one, N17_1Fin.tn_map]; rfl
  · rw [Measure.map_congr hJ.ae_eq_mk]
    refine AeFactor.ae_map_of_ae hJ.measurable_mk ?_
    filter_upwards [h3, hJ.ae_eq_mk] with ω h4 h5
    rw [← h5]; exact h4

/-- **The path of the arc has a good arm.** -/
theorem arcW_ok (hK : 4 < K) (hw : w.filling K) :
    ∀ᵐ c ∂chordal (dual K) (arcW K w 1), ArcOK w (arm c) := by
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := exists_past hK hw one_pos
  obtain ⟨D, h1, h2, h3⟩ := front_law hK hw F
  rw [← h2]
  exact frame_ae h1 (h3.mono fun ω h => h.1)

theorem arcLaw_prob (hK : 4 < K) : IsProbabilityMeasure (arcLaw K w) := by
  have := StageLaw.isProbabilityMeasure_chordal (dual_flow hK).1 (N5_2.word_ordered (pastS K w 1) (dual K) 0 (Real.pi / 2))
  exact (Measure.isProbabilityMeasure_map_iff measurable_arm.aemeasurable).2 this

/-- The arc is determined by the past. -/
theorem good3_unique {a a' p : Curve} (h : Good3 w a p) (h' : Good3 w a' p) : a = a' :=
  N17_1Fin.esc_inj h.1.land h'.1.land (by rw [N17_1Fin.front_unique h.2.2 h'.2.2])

/-- Two laws of pairs with the same second marginal, in which the first is a function of the second. -/
theorem fst_unique {R : Curve → Curve → Prop} (hR : ∀ a a' p, R a p → R a' p → a = a') {J J' : Measure (Curve × Curve)}
    [IsProbabilityMeasure J] [IsProbabilityMeasure J'] (h : ∀ᵐ z ∂J, R z.1 z.2) (h' : ∀ᵐ z ∂J', R z.1 z.2)
    (he : J.map Prod.snd = J'.map Prod.snd) : J.map Prod.fst = J'.map Prod.fst := by
  set M : Measure (Curve × Curve) := (2⁻¹ : ℝ≥0∞) • J + (2⁻¹ : ℝ≥0∞) • J' with hM
  have hMp : IsProbabilityMeasure M := ⟨by
    simp only [hM, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have h2 : ∀ᵐ z ∂M, R z.1 z.2 := by
    rw [hM, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure h _, Measure.ae_smul_measure h' _⟩
  obtain ⟨r, hr, h3⟩ := N17_1Fin.exists_inverse h2 hR
  rw [hM, ae_add_measure_iff] at h3
  have h0 : (2⁻¹ : ℝ≥0∞) ≠ 0 := ENNReal.inv_ne_zero.2 (by norm_num)
  have g1 : ∀ᵐ z ∂J, z.1 = r z.2 := (Measure.ae_ennreal_smul_measure_iff h0).1 h3.1
  have g2 : ∀ᵐ z ∂J', z.1 = r z.2 := (Measure.ae_ennreal_smul_measure_iff h0).1 h3.2
  rw [Measure.map_congr g1, Measure.map_congr g2]
  have e : ∀ I : Measure (Curve × Curve), I.map (fun z => r z.2) = (I.map Prod.snd).map r := fun I =>
    (Measure.map_map hr measurable_snd).symm
  rw [e, e, he]

/-- **The joint law of 19.1 with the law of the arc.** -/
theorem law_step : LawStep := by
  intro K hK w hw
  have hK4 : 4 < K := by linarith
  have hK0 : 0 < K := by linarith
  have hprob := StageLaw.isProbabilityMeasure_chordal hK0 hw.1.1
  obtain ⟨hparts, m, hm, κ, hκ, h1, h2, h3⟩ := joint_law hK hw
  obtain ⟨J, hJ, j1, j2, j3⟩ := arc_past hK4 hw
  have hq : Measurable fun z : Curve × (Curve × Curve) => (z.1, z.2.1) := by fun_prop
  have hJ' : IsProbabilityMeasure ((m ⊗ₘ κ).map fun z => (z.1, z.2.1)) :=
    (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  have h4 : ∀ᵐ z ∂(m ⊗ₘ κ).map fun z => (z.1, z.2.1), Good3 w z.1 z.2 :=
    AeFactor.ae_map_of_ae hq (h3.mono fun z hz => hz.1)
  have e1 : ((m ⊗ₘ κ).map fun z => (z.1, z.2.1)).map Prod.snd = J.map Prod.snd := by
    rw [Measure.map_map measurable_snd hq, j2]
    have : (m ⊗ₘ κ).map (Prod.snd ∘ fun z : Curve × (Curve × Curve) => (z.1, z.2.1)) =
        ((m ⊗ₘ κ).map Prod.snd).map Prod.fst := (Measure.map_map measurable_fst measurable_snd).symm
    rw [this, h1, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hparts]
    rfl
  have e2 : m = arcLaw K w := by
    rw [← j1, ← fst_unique (R := Good3 w) (fun a a' p => good3_unique) h4 j3 e1, Measure.map_map measurable_fst hq]
    exact (Measure.fst_compProd m κ).symm
  -- the two parts fit the arc
  have g1 : ∀ᵐ y ∂(chordal K w).map parts, N17_1Fin.Meet y.1 y.2 ∧ N17_1Fin.Once y.2 (realPt (-1)) := by
    rw [Measure.map_congr hparts.ae_eq_mk]
    refine AeFactor.ae_map_of_ae hparts.measurable_mk ?_
    filter_upwards [N19_1Cor.fill_facts hK4 hw, hparts.ae_eq_mk] with c hc he
    rw [← he]
    exact ⟨(facts_cut hc).1, (facts_cut hc).2.2⟩
  rw [← h1] at g1
  rw [← e2]
  refine ⟨κ, hκ, hm, h1, h2, ?_⟩
  filter_upwards [h3, ae_of_ae_map measurable_snd.aemeasurable g1] with z ⟨k1, d, hd, k2⟩ ⟨k3, k4⟩
  exact ⟨k1, fit_of k1 hd k2 k3 k4⟩

end IGBlueprint.Lib.N19_3Fin
