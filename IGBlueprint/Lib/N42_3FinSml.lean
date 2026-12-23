import IGBlueprint.Lib.N42_3FinCone
import IGBlueprint.Lib.N15_1Cover
import IGBlueprint.Lib.N40_1FinTrace

/-!
# Node 42.3: the first pieces are arbitrarily small

`chord_path`: the chord is almost surely the exchanged path of a stage of infinite lifetime, so it is not at `0` before its
last time (`chord_ne`). `start_runs`: at the start the angle `φ` runs when the word of `φ` is ready. `smallStep`: the first
piece at a small rational time with an interior tip stays in the open complement of the chord up to the time `u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_3Fin

open IGBlueprint IGBlueprint.Lib.N40_1Fin InteractingSLE.Sec7.StripSysField
open IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.GFFField
open IGBlueprint.Lib.N42_1Fin (Reg turnW turn_eq turnW_ordered ready_iff lam_pos)
open QuantumZipper (chiC)

variable {k K : ℝ} {w : Word} {b : Steps}

/-- The chord is the exchanged path of a stage. -/
theorem chord_path (hK : 4 < K) (hw : w.legal) : ∀ᵐ h ∂(w.outerSteps K).law,
    ∃ a : Stage, a.generated ∧ a.life = ⊤ ∧ chord K w h = a.path.map exchange := by
  have hk := hK_dual hK
  have hK0 : 0 < K := by linarith
  have hb : (w.outerSteps K).valid := outer_valid
  have := prob_b hk.1 hb
  have hh := hasData_law (w := w) (K := K) hb
  have hcf := InteractingSLE.Theorem14.GW4Traverse.isCenteredCounterflowDriver_cfDrv theorem12Param hk.1
    (w.outerSteps K).value (w.outerSteps K).changes N2_3.theorem13 hb hh
  obtain ⟨-, -, p3⟩ := N16_1Fin.counterflow_path hk.1 (N17_1Fin.dual_dual hK0) hb hh hcf (inW_legal hK0 hw) rfl
  have p4 := N33_1FinBd.counterflow_pair hk.1 (N17_1Fin.dual_dual hK0) hb hh hcf (inW_legal hK0 hw) rfl
  rw [paired_inW hK0 hw] at p4
  have h1 := (N15_6.fieldGraph_graphPath hK0 hw.1).2
  rw [← p4.2] at h1
  filter_upwards [p3, ae_of_ae_map p4.1 h1] with ω ⟨_, a, a2, _, a4⟩ b1
  refine ⟨a, a2.1, a2.2.1, ?_⟩
  have b2 : graphPath K w (returnField (π * chiC (dual K)) (chiC (dual K)) ω) = _ := b1
  unfold chord
  rw [signedIn_eq, b2]
  exact congrArg (fun c : Curve => c.map exchange) a4

/-- Before its last time the exchanged path is not at `0`. -/
theorem chord_ne {a : Stage} (hg : a.generated) (hl : a.life = ⊤) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    (a.path.map exchange).run u ≠ pt 0 := by
  rcases N15_1.cf_time hg hl ⟨hu.1, hu.2.le⟩ with h | ⟨t, h⟩
  · exact absurd h hu.2.ne
  · rw [h, N15_1.cf_run hg hl t]
    intro he
    have h1 := congrArg exchange he
    rw [N3_2.exchange_exchange, N6_3.exchange_zero] at h1
    exact OnePoint.coe_ne_infty _ h1

/-- **The first angle runs.** -/
theorem start_runs (hk : 0 < k) (hb : b.valid) {φ : ℝ} (hr : (b.word k 0 φ).ready) (h : HField) :
    (SwitchState.start k b 0 h).runs k φ := by
  refine ⟨rfl, ?_⟩
  rw [turn_eq]
  show (turnW k (b.word k 0 0) (φ - 0)).ready
  have hl := lam_pos hk
  refine ready_iff.2 ⟨turnW_ordered (N5_2.word_ordered b k 0 0) _, fun s => ?_⟩
  have h2 := (ready_iff.1 hr).2 s
  have e : (turnW k (b.word k 0 0) (φ - 0)).cum s 0 = (b.word k 0 φ).cum s 0 := by
    refine mul_left_cancel₀ hl.ne' ?_
    have h3 : lam k * (φ * chi k / lam k) = φ * chi k := by field_simp
    cases s
    · have e1 := N5_2Fin.cum_left_lim hk hb 0 φ le_rfl
      have e2 := N5_2Fin.cum_left_lim hk hb 0 0 le_rfl
      have e3 : (turnW k (b.word k 0 0) (φ - 0)).cum .left 0 = -(φ * chi k / lam k) + (b.word k 0 0).cum .left 0 := by
        rw [N14_1.cum_list', N14_1.cum_list']
        simp [turnW, Word.atSide, Side.select]
      rw [e3, mul_add, mul_neg, h3]
      linarith
    · have e1 := N5_2Fin.cum_right_lim hk hb 0 φ le_rfl
      have e2 := N5_2Fin.cum_right_lim hk hb 0 0 le_rfl
      have e3 : (turnW k (b.word k 0 0) (φ - 0)).cum .right 0 = φ * chi k / lam k + (b.word k 0 0).cum .right 0 := by
        rw [N14_1.cum_list', N14_1.cum_list']
        simp [turnW, Word.atSide, Side.select]
      rw [e3, mul_add, h3]
      linarith
  rw [e]
  exact h2

/-- **A small first piece.** -/
theorem small_piece {a : Stage} (hr : Reg w a) (hp : 0 < a.life) {V : Set Sph} (hV : IsOpen V) (h0 : pt 0 ∈ V) :
    ∃ s ∈ ratT, (s : ℝ≥0∞) < a.life ∧ a.η s ∈ IGBlueprint.H ∧ (a.segment s).trace ⊆ V := by
  have hc : Continuous fun t : ℝ≥0 => pt (a.η t) := OnePoint.continuous_coe.comp hr.cont
  have h1 : (fun t : ℝ≥0 => pt (a.η t)) ⁻¹' V ∈ 𝓝 (0 : ℝ≥0) := by
    refine (hV.preimage hc).mem_nhds ?_
    show pt (a.η 0) ∈ V
    rw [N4_1.eta_zero hr.gen]
    exact h0
  obtain ⟨t₀, ht₀, h2⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨1, zero_lt_one⟩
  have h3 := N4_6LiftDense.mem_closure_interior_times hr.gen hr.fr.1 hr.zero (s := 0) (by simpa using hp)
  have hO : IsOpen {u : ℝ≥0 | a.η u ∈ IGBlueprint.H ∧ (u : ℝ≥0∞) < a.life} :=
    (QuantumZipper.isOpen_H.preimage hr.cont).inter (isOpen_Iio.preimage ENNReal.continuous_coe)
  obtain ⟨t, h4, h5⟩ := mem_closure_iff_nhds.1 h3 (Iio t₀) (Iio_mem_nhds ht₀)
  have h5' : (ratT ∩ (Iio t₀ ∩ {u : ℝ≥0 | a.η u ∈ IGBlueprint.H ∧ (u : ℝ≥0∞) < a.life})).Nonempty := by
    rw [inter_comm]
    exact ratT_dense.inter_open_nonempty _ (isOpen_Iio.inter hO) ⟨t, h4, h5⟩
  obtain ⟨s, hs, hs0, hs1, hs2⟩ := h5'
  refine ⟨s, hs, hs2, hs1, fun z hz => ?_⟩
  obtain ⟨r, hrs, rfl⟩ := N42_1Fin.segment_pt hr s hz
  exact h2 ⟨bot_le, hrs.trans_lt hs0⟩

/-- The past after the first piece. -/
theorem past_first {h : HField} {φ : ℝ} {s : ℝ≥0}
    (ha : (SwitchState.start k b 0 h).available k (φ, fun _ _ => (s : ℝ≥0∞)))
    (hr : Reg ((SwitchState.start k b 0 h).turn k φ) ((SwitchState.start k b 0 h).strand k φ))
    (hp : 0 < ((SwitchState.start k b 0 h).strand k φ).life) :
    ((SwitchState.start k b 0 h).run k (cs [(φ, s)])).past.trace =
      {pt 0} ∪ (((SwitchState.start k b 0 h).strand k φ).segment s).trace := by
  show ((SwitchState.start k b 0 h).step k (φ, fun _ _ => (s : ℝ≥0∞))).past.trace = _
  rw [step_cut ha]
  have h1 := Pc.seg hr hp (tm_lt ha).le
  refine (inc_join (inc_start k b 0 h) h1).1.trans (congrArg₂ _ ?_ ?_)
  · exact DefectA06.trace_const _
  · show translate ((0 : ℝ) : ℂ) '' _ = _
    rw [translate_zero, image_id]
    rfl

/-- **The first pieces are arbitrarily small.** -/
theorem smallStep : SmallStep := by
  intro K w φ hK hw hφ hr
  have hk := hK_dual hK
  have hb : (w.outerSteps K).valid := outer_valid
  filter_upwards [chord_path hK hw, ae_rg hk hb 0 (cs [(φ, 1)]) fun i hi => by
    obtain rfl := List.mem_singleton.1 hi
    exact valid_const _] with h ⟨a, hg, hl, e⟩ h2 u hu
  have hrun := start_runs hk.1 hb hr h
  obtain ⟨g1, g2⟩ := h2 [] _ [] rfl trivial hrun
  have hc : IsClosed ((chord K w h).run '' Icc 0 u) :=
    (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed
  have h0 : pt 0 ∈ ((chord K w h).run '' Icc 0 u)ᶜ := by
    rintro ⟨v, hv, hv0⟩
    rw [e] at hv0
    exact chord_ne hg hl ⟨hv.1, hv.2.trans_lt hu.2⟩ hv0
  obtain ⟨s, hs, s1, s2, s3⟩ := small_piece g1 g2 hc.isOpen_compl h0
  have ha : (st K w h).available (dual K) (φ, fun _ _ => (s : ℝ≥0∞)) :=
    ⟨hrun, ENNReal.coe_pos.2 hs.1, s1, s2⟩
  refine ⟨s, hs, al_single.2 ha, disjoint_left.2 fun z hz hz' => ?_⟩
  have h3 : z ∈ ((st K w h).run (dual K) (cs [(φ, s)])).past.trace := hz'
  unfold st at h3 ha
  rw [past_first ha g1 g2] at h3
  rcases h3 with h3 | h3
  · exact h0 (h3 ▸ hz)
  · exact s3 h3 hz

end IGBlueprint.Lib.N42_3Fin
