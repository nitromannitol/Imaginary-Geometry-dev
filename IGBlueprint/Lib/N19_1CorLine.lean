import IGBlueprint.Lib.N19_1CorArc
import IGBlueprint.Lib.N17_1FinPair

/-!
# Node 19.1, corrected: the ordinary points of the two walks of the past

`past_line`: the right walk is the positive ray and only its root is ordinary; the ordinary points of the left walk
are the finite points of a chord of `arcW`, so no rational point but the root is ordinary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_1Cor

open IGBlueprint IGBlueprint.Lib InteractingSLE PiecewiseConstantBoundaryData
open IGBlueprint.Lib.FlowLineLaw (flowWord drvPath evolution_wordOf chordal_flowWord)
open IGBlueprint.Lib.N17_1Fin (lam_pos dual_pos' ordOf first_dead drv_trace first_tips Front)
open QuantumZipper (chiC)

variable {K : ℝ} {w : Word} {x : ℝ}

theorem right_value (hK : 0 < K) (hw : w.filling K) (q : ℝ) :
    (-x⁻¹ ≤ q → rightLim (pastS K w x).value q ≤ -sleLambda K) ∧
    (q < -x⁻¹ → sleLambda K ≤ rightLim (pastS K w x).value q) := by
  have h := N5_2Fin.eventually_limR (pastS_valid (K := K) (w := w) (x := x)) q
  constructor <;> intro hq
  · obtain ⟨y, ⟨h1, h2⟩, h3⟩ := (h.and self_mem_nhdsWithin).exists
    exact h2.symm.le.trans (near_bounds hK hw (lt_of_le_of_lt hq h3) h1).2
  · obtain ⟨y, ⟨h1, h2⟩, h3⟩ := (h.and (Ioo_mem_nhdsGT hq)).exists
    exact (far_bounds hK hw h3.2).1.trans h2.le

theorem left_value (hK : 0 < K) (hw : w.filling K) (q : ℝ) :
    (q ≤ -x⁻¹ → sleLambda K ≤ leftLim (pastS K w x).value q) ∧
    (-x⁻¹ < q → leftLim (pastS K w x).value q ≤ -sleLambda K) := by
  have h := N5_2Fin.eventually_limL (pastS_valid (K := K) (w := w) (x := x)) q
  constructor <;> intro hq
  · obtain ⟨y, ⟨h1, h2⟩, h3⟩ := (h.and self_mem_nhdsWithin).exists
    exact (far_bounds hK hw (lt_of_lt_of_le h3 hq)).1.trans h2.le
  · obtain ⟨y, ⟨h1, h2⟩, h3⟩ := (h.and (Ioo_mem_nhdsLT hq)).exists
    exact h2.symm.le.trans (near_bounds hK hw h3.1 h1).2

theorem past_noret (hK : 0 < K) (hw : w.filling K) (right : Bool) :
    NoReturn (dual K) (if right then -(Real.pi / 2) else Real.pi / 2) (pastS K w x).value (pastS K w x).changes right := by
  have hl := lam_pos hK
  have h1 := half_angle hK
  have h2 := lam_dual_eq hK
  cases right
  · show ∀ q x', _ → _ → _ → _
    simp only [Bool.false_eq_true, ite_false]
    intro q x' h3 h4 _
    have h5 : q ≤ -x⁻¹ := by
      by_contra h5
      have := (left_value hK hw (x := x) q).2 (not_le.1 h5)
      nlinarith
    have := (left_value hK hw (x := x) x').1 (h4.le.trans h5)
    nlinarith
  · show ∀ q x', _ → _ → _ → _
    simp only [ite_true]
    intro q x' h3 h4 _
    have h5 : -x⁻¹ ≤ q := by
      by_contra h5
      have := (right_value hK hw (x := x) q).2 (not_le.1 h5)
      nlinarith
    have := (right_value hK hw (x := x) x').1 (h5.trans h4.le)
    nlinarith

/-- The tips of the first piece of a walk, for its generating trace. -/
theorem tips_eq {W : ℝ≥0 → ℝ} {S : ℝ≥0∞} {η : ℝ≥0 → ℂ} (h0 : W 0 = 0) (hW : ContinuousOn W {t | (t : ℝ≥0∞) ≤ S})
    (hη : IsGeneratingTrace W S η) :
    (Chart.id.recenter 0).tipSet (fun r : ℝ≥0 => W (min (r : ℝ≥0∞) S).toNNReal) S = η '' {t | (t : ℝ≥0∞) ≤ S} := by
  rw [Theorem14.CounterflowRange.tipSet_stopped_eq (Theorem14.CounterflowRange.continuous_recenter_id_inv 0) hη hW h0]
  ext z
  simp [Chart.recenter, Chart.id]

theorem mem_from {a : Stage} (t : ℝ≥0) : pt (a.η t) ∈ a.fromTime '' unitInterval := by
  have h0 : (0 : ℝ) < 1 + t := by positivity
  refine ⟨t / (1 + t), ⟨by positivity, (div_le_one h0).2 (by linarith)⟩, ?_⟩
  unfold Stage.fromTime
  rw [ite_eq_left ((div_lt_one h0).2 (by linarith)), show (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t by field_simp; ring,
    Real.toNNReal_coe]

/-- The curve of a regular driver is on its path. -/
theorem drv_trace_eq {W : ℝ≥0 → ℝ} {S : ℝ≥0∞} {η : ℝ≥0 → ℂ} (h0 : W 0 = 0)
    (hW : ContinuousOn W {t | (t : ℝ≥0∞) ≤ S}) (hη : IsGeneratingTrace W S η)
    (hi : S = ⊤ → Tendsto (fun t => ‖η t‖) atTop atTop) :
    η '' {t | (t : ℝ≥0∞) ≤ S} ⊆ (drvPath W S).finiteTrace := by
  have hc : Continuous fun t : ℝ≥0 => (min (t : ℝ≥0∞) S).toNNReal := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (ENNReal.tendsto_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).comp
      ((ENNReal.continuous_coe.min continuous_const).tendsto t)
  set V : ℝ≥0 → ℝ := fun t => W (min (t : ℝ≥0∞) S).toNNReal with hV
  set β : ℝ≥0 → ℂ := fun t => η (min (t : ℝ≥0∞) S).toNNReal with hβ
  have hVc : Continuous V := hW.comp_continuous hc fun t => N17_1Fin.min_life t
  have hVW : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ S → V t = W t := fun t ht => by simp only [hV, N17_1Fin.min_real ht]
  have hβη : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ S → β t = η t := fun t ht => by simp only [hβ, N17_1Fin.min_real ht]
  have hg : IsGeneratingTrace V S β :=
    Restart.isGeneratingTrace_congr_le (Sec7.IsGeneratingTrace.congr_lt hη fun t ht => hVW t ht.le) hβη
  have hV0 : V 0 = 0 := by rw [hVW 0 (by simp)]; exact h0
  set a : Stage := ⟨⟨V, fun _ _ _ => 0, S⟩, β⟩ with ha
  have hgen : a.generated := by
    refine ⟨hg, fun t ht => StageLaw.im_nonneg_of_isGeneratingTrace hg hVc.continuousOn hV0 ht,
      fun t ht => ?_, fun hS => ?_⟩
    · show η (min (t : ℝ≥0∞) S).toNNReal = η (min ((S.toNNReal : ℝ≥0) : ℝ≥0∞) S).toNNReal
      have hS : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
      rw [min_eq_right ht, ENNReal.coe_toNNReal hS, min_self]
    · have h4 := tendsto_norm_atTop_iff_cobounded.1 (hi hS)
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h4
      refine (OnePoint.tendsto_coe_infty.comp h4).congr fun t => ?_
      show pt (η t) = pt (β t)
      rw [hβη t (by rw [show S = ⊤ from hS]; exact le_top)]
  have hp : drvPath W S = a.path := by
    rw [← N61_1.pathOf_killed ⟨[], []⟩ hgen hVc hV0]
    unfold drvPath N61_1.pathOf
    have h1 : ((StageLaw.mkDrive ⟨[], []⟩ S W (fun _ _ => 0) (fun _ _ => 0)).killed ⟨[], []⟩).W =
        (a.toDrive.killed ⟨[], []⟩).W := by
      have h2 : StageLaw.frzPath 0 S W = V := N17_1Fin.frz_eq hVc hV0 (fun t ht => hVW t ht.le) fun t ht => by
        have hS : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
        simp only [hV]
        rw [min_eq_right ht, ENNReal.coe_toNNReal hS, min_self]
      funext t
      show (if (t : ℝ≥0∞) < S then StageLaw.frzPath 0 S W t else 0) = if (t : ℝ≥0∞) < S then V t else 0
      rw [h2]
    refine congrArg Curve.ofRaw (N61_1.raw_congr ?_ rfl)
    show StageLaw.ctrace _ = StageLaw.ctrace _
    unfold StageLaw.ctrace
    rw [h1]
    rfl
  rw [hp]
  rintro z ⟨t, ht, rfl⟩
  show pt (η t) ∈ a.path.trace
  rw [N9_2Path.trace_path hgen, ← hβη t ht]
  exact mem_from t

/-- The ordinary points of the walks. -/
structure Line (K : ℝ) (w : Word) (x : ℝ) {Ω : Type} (E : History Ω) (ω : Ω) : Prop where
  ray : boundaryWalkSet (dual K) (pastS K w x) E .right ω = ((↑) : ℝ → ℂ) '' Ici 0
  ordR : ∀ p ∈ ordOf (dual K) (pastS K w x) E .right ω, p = 0
  ordL : ∀ q : ℚ, (q : ℝ) ≠ 0 → ((q : ℝ) : ℂ) ∉ ordOf (dual K) (pastS K w x) E .left ω
  subL : ordOf (dual K) (pastS K w x) E .left ω ⊆ boundaryWalkSet (dual K) (pastS K w x) E .left ω
  innL : ∀ p ∈ boundaryWalkSet (dual K) (pastS K w x) E .left ω, p.im ≠ 0 →
    p ∈ ordOf (dual K) (pastS K w x) E .left ω
  posL : w.nonneg → ∀ y : ℝ, 0 < y → (y : ℂ) ∉ ordOf (dual K) (pastS K w x) E .left ω

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω → HField} {X : Ω → Stage} {E : History Ω}

/-- **The first piece of a walk of the past**: the ordinary points of the walk are the points of its trace. -/
theorem ord_piece (hK : 4 < K) (hw : w.filling K) (F : N17_1Fin.Frame K (pastS K w x) (pastW K w x) P h X E) (s : Side) :
    ∀ᵐ ω ∂P, ∃ η : ℝ≥0 → ℂ,
      let D := E (boundaryWalkSpec (pastS K w x).value (pastS K w x).changes (-s.sign * Real.pi / 2) (decide (s = .right))) 0 ω
      D.1 0 = 0 ∧ ContinuousOn D.1 {t | (t : ℝ≥0∞) ≤ D.2} ∧ IsGeneratingTrace D.1 D.2 η ∧
      (D.2 = ⊤ → Tendsto (fun t => ‖η t‖) atTop atTop) ∧
      ordOf (dual K) (pastS K w x) E s ω = η '' {t | (t : ℝ≥0∞) ≤ D.2} := by
  have hK0 : 0 < K := by linarith
  have hk := dual_flow hK
  have h1 := ord_one hk.1 hk.2 F.valid F.gff F.flow (F.live.mono fun _ h => h.2.1) F.hist (decide (s = .right))
    (past_noret hK0 hw _)
  have e : (if decide (s = .right) then -(Real.pi / 2) else Real.pi / 2) = -s.sign * Real.pi / 2 := by
    cases s
    · simp [Side.sign]
    · simp [Side.sign, neg_div]
  have e' : Theorem14.GW1Z.walkSpec (pastS K w x).value (pastS K w x).changes (decide (s = .right)) =
      boundaryWalkSpec (pastS K w x).value (pastS K w x).changes (-s.sign * Real.pi / 2) (decide (s = .right)) := by
    rw [← e]
  rw [e'] at h1
  set spec := boundaryWalkSpec (pastS K w x).value (pastS K w x).changes (-s.sign * Real.pi / 2)
    (decide (s = .right)) with hspec
  have hprog : IsBoundaryContinuedProgram spec.2.2 :=
    Theorem14.isBoundaryContinuedProgram_boundaryWalkSpec _ _ (by
      cases s <;> simp only [Side.sign] <;> constructor <;> linarith [Real.pi_pos]) _
  have hspec0 : spec.2.2[0]? = some (Sum.inl (-s.sign * Real.pi / 2, ⊤)) := by
    simp [hspec, boundaryWalkSpec, List.replicate_succ]
  filter_upwards [(F.hist spec hprog).2, h1] with ω h4 h5
  obtain ⟨h0, hW, η, hη, hi⟩ := h4 0 (-s.sign * Real.pi / 2) ⊤ (Chart.id.recenter 0) hspec0 (by
    rw [Theorem14.GW1Conn.run_one_boundaryWalkSpec, Exist.Staged.launches_launch, Function.update_self]
    rfl)
  rw [top_inf_eq] at hW hη hi
  exact ⟨η, h0, hW, hη, hi, h5.trans (tips_eq h0 hW hη)⟩

/-- A point of a walk in the open half-plane is ordinary. -/
theorem ord_inner {Ω : Type} {k : ℝ} {b : Steps} {E : History Ω} {ω : Ω} (s : Side) {p : ℂ}
    (hp : p ∈ boundaryWalkSet k b E s ω) (hi : 0 < p.im) : p ∈ ordOf k b E s ω := by
  have h1 : p ∈ Theorem14.WalkLaw.walkSet k b.value b.changes (boundaryWalkSpec b.value b.changes (-s.sign * Real.pi / 2)
      (decide (s = .right))) (E (boundaryWalkSpec b.value b.changes (-s.sign * Real.pi / 2) (decide (s = .right)))) ω :=
    ⟨hp, hi⟩
  rw [Theorem14.WalkBdry.walkSet_eq_wsetOf] at h1
  exact h1.1

/-- **The two walks of the past.** -/
theorem past_line (hK : 4 < K) (hw : w.filling K) (hx : 0 < x)
    (F : N17_1Fin.Frame K (pastS K w x) (pastW K w x) P h X E) : ∀ᵐ ω ∂P, Line K w x E ω := by
  have hK0 : 0 < K := by linarith
  have hk := dual_flow hK
  have hl := lam_pos hK0
  have hA := half_angle hK0
  have hD := lam_dual_eq hK0
  -- the first piece of the left walk
  set spec := boundaryWalkSpec (pastS K w x).value (pastS K w x).changes (-Side.left.sign * Real.pi / 2)
    (decide (Side.left = .right)) with hspec
  have e2 : (-(Side.left.sign) * Real.pi / 2) = Real.pi / 2 := by simp [Side.sign]
  have e3 : (-(Side.right.sign) * Real.pi / 2) = -(Real.pi / 2) := by simp [Side.sign]; ring
  have hprog : IsBoundaryContinuedProgram spec.2.2 :=
    Theorem14.isBoundaryContinuedProgram_boundaryWalkSpec _ _
      (by rw [e2]; exact ⟨by linarith [Real.pi_pos], le_rfl⟩) _
  have hF : IsFlowLineDriver (dual K) (pastS K w x).value (pastS K w x).changes (Real.pi / 2) P h
      (fun t ω => (E spec 0 ω).1 t) (fun ω => (E spec 0 ω).2) := by
    refine IsStagedHistory.isFlowLineDriver_first hk.1 F.valid F.gff (F.hist spec hprog).1 rfl (t := ⊤)
      (rest := (spec.2.2).tail) ?_
    rw [hspec, e2]
    simp [boundaryWalkSpec, List.replicate_succ]
  have hAm : AEMeasurable (fun ω => drvPath (fun t => (E spec 0 ω).1 t) (E spec 0 ω).2) P := by
    obtain ⟨h₁, 𝓕, VL, VR, B, _, hC⟩ := hF
    obtain ⟨VL', VR', hE⟩ := evolution_wordOf hC.1
    exact ExtYu.aemeasurable_drvPath
      (w := flowWord (dual K) (pastS K w x).value (pastS K w x).changes (Real.pi / 2)) hk.1 hE
  have hAl : P.map (fun ω => drvPath (fun t => (E spec 0 ω).1 t) (E spec 0 ω).2) = chordal (dual K) (arcW K w x) :=
    (chordal_flowWord hk.1 hF).symm
  have hfix := arcW_facts hK hw hx
  rw [← hAl] at hfix
  -- the first piece of the right walk
  have hrs : ¬ ExplState.IsAdmissibleSeed (dual K) (leftLim (pastS K w x).value 0) (rightLim (pastS K w x).value 0)
      (-(Real.pi / 2)) := by
    intro h1
    have h2 : -sleLambda (dual K) < rightLim (pastS K w x).value 0 + -(Real.pi / 2) * chiC (dual K) := h1.2
    have := (right_value hK0 hw (x := x) 0).1 (by simpa using hx.le)
    nlinarith
  have hrp : IsBoundaryContinuedProgram (boundaryWalkSpec (pastS K w x).value (pastS K w x).changes (-(Real.pi / 2)) true).2.2 :=
    Theorem14.isBoundaryContinuedProgram_boundaryWalkSpec _ _ ⟨le_rfl, by linarith [Real.pi_pos]⟩ true
  filter_upwards [ord_piece hK hw F .left, ord_piece hK hw F .right, ae_of_ae_map hAm hfix,
    first_dead hk.1 F.valid F.gff (F.hist _ hrp).1 hrs, past_edge hK hw hx F, F.front hK] with ω hL hR hfix hd hedge hfr
  obtain ⟨η, a1, a2, a3, a4, a5⟩ := hL
  obtain ⟨η', b1, b2, b3, b4, b5⟩ := hR
  obtain ⟨L, R, f, fL, fR⟩ := hfr
  have hsub : ordOf (dual K) (pastS K w x) E .left ω ⊆ (drvPath (fun t => (E spec 0 ω).1 t) (E spec 0 ω).2).finiteTrace := by
    rw [a5]; exact drv_trace_eq a1 a2 a3 a4
  have hRr : R = alongRay .right := N17_1Fin.right_wall f (by
    rintro _ ⟨u, hu, rfl⟩
    exact (f.floorR.symm.subset ⟨hedge.floor u hu, ⟨u, hu, rfl⟩⟩).1)
  refine ⟨?_, fun p hp => ?_, fun q hq hm => hfix.1 q hq (hsub hm), fun p hp => ?_, fun p hp hi => ?_,
    fun hn y hy hm => hfix.2 hn y hy (hsub hm)⟩
  · rw [← fR, hRr, N17_1Fin.ray_finite]
  · rw [b5] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    simp only [e3, decide_true] at ht
    have ht0 : t = 0 := by
      have : (t : ℝ≥0∞) ≤ 0 := by rw [← hd.1]; exact ht
      exact_mod_cast le_antisymm this bot_le
    rw [ht0]; exact b3.1
  · rw [a5] at hp
    exact first_tips a1 a2 a3 hp
  · refine ord_inner _ hp (lt_of_le_of_ne ?_ hi.symm)
    rw [← fL] at hp
    exact N6_4Fin.im_of_closure (f.order.2.2.1.2.2 hp)

end IGBlueprint.Lib.N19_1Cor
