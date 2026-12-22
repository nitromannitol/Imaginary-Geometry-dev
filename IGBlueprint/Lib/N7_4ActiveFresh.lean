import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N20_0Given
import IGBlueprint.Lib.N5_3MarkedCondition
import IGBlueprint.Lib.N14_1Given
import IGBlueprint.Lib.N42_1ActiveKernelClose
import IGBlueprint.Lib.N42_1ActiveAEGeometry
import IGBlueprint.Lib.N4_5ConditionalAll
import IGBlueprint.Lib.N7_4SurviveField
import IGBlueprint.Lib.N4_5CompletedField

/-!
# Node 7.4, Module 31 (board draft): Ready-Word Active-Step Freshness at `a.life ≠ ⊤`
# and Full-Pocket GFF Freshness at `a.life = ⊤` (Without Requiring `w.legal`)

Proves strictly for ALL `ordinary k` (`0 < k ≤ 4`) and ALL `w.ready` (standard axioms only,
zero `sorry`, ZERO `w.legal` assumption!):
1. **`given_active_at_life`**: on `{p : Stage × HField | p.1.life ≠ ⊤}` under `coupled k w`,
   conditional on the killed stage `a`, the unzipped active field `a.active k h a.life.toNNReal`
   has EXACT law `(a.reword w a.life.toNNReal).field k`!
2. **`pocket_gff_of_life_top`**: for `(paired k w).map Prod.fst`-a.e. `c`, whenever the Borel stage
   reader `G` of `N4_5ObservableMean.exists_stage_reader` satisfies `(G c).life = ⊤`, EVERY
   pocket `p` with `p.ofChord c` (even when `¬ w.legal`!) satisfies
   `InteractingSLE.IsGFFWithBoundaryData ((paired k w).condKernel c) (p.inPocket k) (p.pocketHeights w k) (p.changes w)`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### 0. Reading the ordered words and the regular stages -/

theorem measurableSet_ordered_word : MeasurableSet {w : Word | w.ordered} := by
  have he : {w : Word | w.ordered} =
      ⋃ n : ℕ × ℕ, {w : Word | (w.left.length, w.right.length) = n} ∩
        (N2_3KK.encN n.1 n.2) ⁻¹' {v | InteractingSLE.IsOrderedForceWord v.1.1 v.1.2} := by
    ext w
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      refine ⟨(w.left.length, w.right.length), rfl, ?_⟩
      show InteractingSLE.IsOrderedForceWord (N2_3KK.encN w.left.length w.right.length w).1.1
        (N2_3KK.encN w.left.length w.right.length w).1.2
      rw [N2_3KK.encN_self]
      exact h
    · rintro ⟨_, rfl, h⟩
      have h' : InteractingSLE.IsOrderedForceWord
          (N2_3KK.encN w.left.length w.right.length w).1.1
          (N2_3KK.encN w.left.length w.right.length w).1.2 := h
      rw [N2_3KK.encN_self] at h'
      exact h'
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (N42_1WordReads.measurable_lengths (measurableSet_singleton n)).inter
      (N2_3KK.measurable_encN n.1 n.2
        (InteractingSLE.Exist.Param12.measurableSet_isOrderedForceWord _ _))

theorem measurableSet_continuous_stage :
    MeasurableSet {a : Stage | Continuous a.W ∧ ∀ d i, Continuous (a.V d i)} := by
  have hm : Measurable fun a : Stage => decide (Continuous a.W ∧ ∀ d i, Continuous (a.V d i)) :=
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp N2_3.measurable_driveObs))).comp
      N2_3.measurable_toDrive
  have e : {a : Stage | Continuous a.W ∧ ∀ d i, Continuous (a.V d i)} =
      (fun a : Stage => decide (Continuous a.W ∧ ∀ d i, Continuous (a.V d i))) ⁻¹' {true} := by
    ext a; simp
  rw [e]
  exact hm (measurableSet_singleton _)

theorem measurable_life_toNNReal : Measurable fun a : Stage => a.life.toNNReal :=
  ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life

theorem measurable_reword_life (w : Word) :
    Measurable fun a : Stage => N42_1WordReads.rewordC a w a.life.toNNReal :=
  N42_1WordReads.measurable_rewordC.comp
    ((measurable_id.prodMk measurable_life_toNNReal).prodMk measurable_const)

theorem rewordC_of_continuous {a : Stage} (h : Continuous a.W ∧ ∀ d i, Continuous (a.V d i))
    (w : Word) (t : ℝ≥0) : N42_1WordReads.rewordC a w t = a.reword w t := by
  unfold N42_1WordReads.rewordC Stage.reword
  simp_rw [StageLaw.reg_eq h.1, StageLaw.reg_eq (h.2 _ _)]
  rfl

theorem life_pos_of_path {k : ℝ} {w : Word} {W : ℝ≥0 → ℝ} {VL : Fin w.left.length → ℝ≥0 → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {l : ℝ≥0∞} (hw : w.ready)
    (h : InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR W VL VR b l) : 0 < l := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, -⟩ := h
  exact pos_iff_ne_zero.2 fun hz => hw.2 (h0 hz)

/-- Almost every sampled stage is continuous, starts at the origin and has an ordered word at
its killing time. -/
theorem ae_coupled_regular {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready) :
    ∀ᵐ q ∂coupled k w, (Continuous q.1.W ∧ ∀ d i, Continuous (q.1.V d i)) ∧ q.1.W 0 = 0 ∧
      (q.1.life ≠ ⊤ → (N42_1WordReads.rewordC q.1 w q.1.life.toNNReal).ordered) := by
  have hcpl : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (N2_3.existsUnique_isCoupledLaw hk hw.1).exists
  obtain ⟨e, X, h, F, B, -, hXm, hC, hreg, hlaw⟩ := N2_3.isCoupledLaw_data hcpl
  have h1 : MeasurableSet {q : Stage × HField | Continuous q.1.W ∧ ∀ d i, Continuous (q.1.V d i)} :=
    measurable_fst measurableSet_continuous_stage
  have h2 : MeasurableSet {q : Stage × HField | q.1.W 0 = 0} :=
    measurableSet_eq_fun ((N4_1Stage.measurable_W_at 0).comp measurable_fst) measurable_const
  have h3 : MeasurableSet {q : Stage × HField | q.1.life ≠ ⊤ →
      (N42_1WordReads.rewordC q.1 w q.1.life.toNNReal).ordered} := by
    have e : {q : Stage × HField | q.1.life ≠ ⊤ →
        (N42_1WordReads.rewordC q.1 w q.1.life.toNNReal).ordered} =
        {q : Stage × HField | q.1.life = ⊤} ∪
          {q | (N42_1WordReads.rewordC q.1 w q.1.life.toNNReal).ordered} := by
      ext q
      simp only [mem_setOf_eq, mem_union, ne_eq]
      tauto
    rw [e]
    exact ((PathMeasurable.measurable_life.comp measurable_fst) (measurableSet_singleton ⊤)).union
      (((measurable_reword_life w).comp measurable_fst) measurableSet_ordered_word)
  rw [hlaw]
  refine (ae_map_iff (hXm.prodMk hC.2.1).aemeasurable (h1.inter (h2.inter h3))).2 ?_
  filter_upwards [hreg, hC.1.2.2.2.2] with ω hr hp
  have hc : Continuous (X ω).W ∧ ∀ d i, Continuous ((X ω).V d i) := ⟨hr.1.1, fun d i => hr.1.2.1 d i⟩
  refine ⟨hc, hr.2.2.1, fun hfin => ?_⟩
  show (N42_1WordReads.rewordC (X ω) w (X ω).life.toNNReal).ordered
  rw [rewordC_of_continuous hc]
  exact (N4_1.terminal_force_order hr.1 hp
    (ENNReal.toNNReal_pos (life_pos_of_path hw hp).ne' hfin) (ENNReal.coe_toNNReal hfin).le).1

/-- A conditional law that only depends on a reading of the record is the conditional law given
that reading. -/
theorem given_coarse {Ω X A Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (h : Given P F G K) {g : X → A} (hg : Measurable g) (L : Kernel A Y) [IsMarkovKernel L]
    (hL : ∀ᵐ ω ∂P, K (F ω) = L (g (F ω))) : Given P (fun ω => g (F ω)) G L := by
  refine ⟨hg.comp_aemeasurable h.1, h.2.1, L.measurable.aemeasurable,
    ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩
  refine (h.2.2.2.2 (g ⁻¹' A) B (hg hA) hB).trans (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae hL] with ω hω
  show K (F ω) B = L (g (F ω)) B
  rw [hω]

/-! ### 1. Active-field freshness at finite killing time `a.life ≠ ⊤` for any `w.ready` -/

/-- Deterministic equality `a.active k g a.life.toNNReal = recField k (recOf ⊤ (regularize ⊤ (a.W, a.life))) g`
for every stage `a` with continuous `a.W`, `a.W 0 = 0`, and `a.life ≠ ⊤`. -/
theorem active_eq_recField_regularize {k : ℝ} {a : Stage} (hW : Continuous a.W)
    (h0 : a.W 0 = 0) (hfin : a.life ≠ ⊤) (g : HField) :
    a.active k g a.life.toNNReal =
      InteractingSLE.Exist.StagedLaw.recField k
        (InteractingSLE.Exist.StagedLaw.recOf ⊤
          (InteractingSLE.Theorem14.StagedReg.regularize ⊤ (a.W, a.life))) g := by
  set E := InteractingSLE.Theorem14.StagedReg.regularize ⊤ (a.W, a.life)
  set R := InteractingSLE.Exist.StagedLaw.recOf ⊤ E
  set t := a.life.toNNReal
  have hEl : E.2 = a.life := InteractingSLE.Theorem14.StagedReg.regularize_snd ⊤ _
  have ht : InteractingSLE.Exist.StagedLaw.rtime R = (t : ℝ) := by
    change (((min ⊤ E.2).toNNReal : ℝ≥0) : ℝ) = _
    rw [min_eq_right le_top, hEl]
  have he : EqOn a.toDrive.realDriver (InteractingSLE.Exist.StagedLaw.rdrv R) (Icc 0 (t : ℝ)) := by
    intro s hs
    have hs_le : (s.toNNReal : ℝ≥0∞) ≤ a.life := by
      rw [← ENNReal.coe_toNNReal hfin]
      exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)
    have hE_eq : E.1 s.toNNReal = a.W s.toNNReal :=
      InteractingSLE.Theorem14.StagedReg.regularize_eq_of_le (t := ⊤) h0 hW.continuousOn (by simpa using hs_le)
    have hmin : min s.toNNReal t = s.toNNReal := min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)
    have hm : (min ⊤ E.2).toNNReal = t := by rw [min_eq_right le_top, hEl]
    have hfE : min ⊤ E.2 ≠ ⊤ := by rw [min_eq_right le_top, hEl]; exact hfin
    have hcE : ContinuousOn E.1 {r : ℝ≥0 | (r : ℝ≥0∞) ≤ min ⊤ E.2} := by
      refine hW.continuousOn.congr fun r hr => ?_
      have hr' : (r : ℝ≥0∞) ≤ min ⊤ E.2 := hr
      rw [hEl] at hr'
      exact InteractingSLE.Theorem14.StagedReg.regularize_eq_of_le (t := ⊤) h0
        hW.continuousOn hr'
    have hr := InteractingSLE.Theorem14.GW2TipSystem.Gm.rdrv_recOf_eq
      (InteractingSLE.Theorem14.StagedReg.isRegularDriver_regularize ⊤ (a.W, a.life))
      hfE hcE s.toNNReal
    rw [Real.coe_toNNReal s hs.1, hm, hmin, hE_eq] at hr
    exact hr.symm
  have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using h0
  have hInv : EqOn (a.unzip t) (QuantumZipper.fwdMapInv
      (InteractingSLE.Exist.StagedLaw.rdrv R) (InteractingSLE.Exist.StagedLaw.rtime R)) QuantumZipper.H := by
    intro z hz
    rw [ht]
    exact InteractingSLE.LP.fwdMapInv_eq_of_eqOn_Icc hc
      (InteractingSLE.Exist.StagedLaw.continuous_rdrv R) hW0
      (InteractingSLE.Exist.StagedLaw.rdrv_zero R) t.coe_nonneg he hz
  have hLog (z : ℂ) : QuantumZipper.logDerivFwd a.toDrive.realDriver t z =
      QuantumZipper.logDerivFwd (InteractingSLE.Exist.StagedLaw.rdrv R)
        (InteractingSLE.Exist.StagedLaw.rtime R) z := by
    rw [ht]
    unfold QuantumZipper.logDerivFwd
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    rw [InteractingSLE.Ito.fwdMap_congr_of_eqOn_of_le he hs.2]
  have hfields : a.active k g t = pullAdd hWin
      (QuantumZipper.fwdMapInv (InteractingSLE.Exist.StagedLaw.rdrv R)
        (InteractingSLE.Exist.StagedLaw.rtime R))
      (fun z => chi k * (QuantumZipper.logDerivFwd (InteractingSLE.Exist.StagedLaw.rdrv R)
        (InteractingSLE.Exist.StagedLaw.rtime R)
        (QuantumZipper.fwdMapInv (InteractingSLE.Exist.StagedLaw.rdrv R)
          (InteractingSLE.Exist.StagedLaw.rtime R) z)).im) g := by
    unfold Stage.active
    apply N4_6FieldRead.pullAdd_congr_on g hInv
    intro z hz; dsimp only; rw [hInv hz, hLog]
  rw [hfields]
  change pullAdd hWin _ (fun z => chi k * N37_3.logTerm (InteractingSLE.Exist.StagedLaw.rdrv R)
    (InteractingSLE.Exist.StagedLaw.rtime R) z) g = InteractingSLE.Exist.StagedLaw.recField k R g
  rw [N37_3.pullAdd_eq_chartTransport (InteractingSLE.Exist.StagedLaw.continuous_rdrv R)
    (InteractingSLE.Exist.StagedLaw.rdrv_zero R) (InteractingSLE.Exist.StagedLaw.rtime_nonneg R)]
  unfold InteractingSLE.Exist.StagedLaw.recField
  simp only [InteractingSLE.Exist.StagedLaw.recChart_eq]
  rfl

set_option maxHeartbeats 1000000 in
/-- For every `k > 0` and every `w.ready`, on the killed event `{p | p.1.life ≠ ⊤}` of
`coupled k w`, conditional on the stage `p.1`, the active field `p.1.active k p.2 p.1.life.toNNReal`
has exact law `(p.1.reword w p.1.life.toNNReal).field k`. -/
theorem given_active_at_life {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready) :
    Given ((coupled k w).restrict {p : Stage × HField | p.1.life ≠ ⊤})
      Prod.fst
      (fun p => p.1.active k p.2 p.1.life.toNNReal)
      (fun a => (a.reword w a.life.toNNReal).field k) := by
  have hcpl : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (N2_3.existsUnique_isCoupledLaw hk hw.1).exists
  obtain ⟨e, X, h, F, B, hP, hXm, hC, hreg, hlaw⟩ := N2_3.isCoupledLaw_data hcpl
  letI : IsProbabilityMeasure e.law := hP
  have hSC : SignedCoupling k w e.law F X B h := ⟨hP, hC, hreg.mono fun _ hr => hr.2.1.1⟩
  let r := N2_2.recordedDrive_of_coupling hSC
  obtain ⟨E, hEm, hEr, hEl, hEq, r', hFil, hC'⟩ :=
    N42_1RegularDriver.exists_regular_driver hSC hXm hreg r
  have htr0 : ∀ ω, InteractingSLE.IsTranslateAddConst 0 (0 * QuantumZipper.chiC k) (h ω) (h ω) := by
    intro ω φ φ' hφ
    have heq : φ' = φ := by ext z; simpa using hφ z
    rw [heq]; simp
  let T : e.space → ℝ≥0∞ := fun _ => ⊤
  have hTm : Measurable T := measurable_const
  have hT_r' : IsStoppingTime (InteractingSLE.drivingFiltration e.law r') (T : e.space → WithTop ℝ≥0) :=
    fun i => by
      have hemp : ∀ s : Set e.space, (∀ ω ∈ s, False) →
          MeasurableSet[(InteractingSLE.drivingFiltration e.law r') i] s := fun s hs => by
        rw [Set.eq_empty_of_forall_notMem fun ω h => hs ω h]
        exact @MeasurableSet.empty e.space ((InteractingSLE.drivingFiltration e.law r') i)
      exact hemp _ fun ω (h : (⊤ : ℝ≥0∞) ≤ ((i : ℝ≥0) : ℝ≥0∞)) =>
        absurd h (not_le.2 ENNReal.coe_lt_top)
  have hT_r : IsStoppingTime (driveInfo e.law w X r) T := hFil ▸ hT_r'
  let xLp : ℕ → ℝ := fun i => if hi : i < w.left.length then w.xL ⟨i, hi⟩ else 0
  let xRp : ℕ → ℝ := fun j => if hj : j < w.right.length then w.xR ⟨j, hj⟩ else 0
  let ρLp : ℕ → ℝ := fun i => if hi : i < w.left.length then w.ρL ⟨i, hi⟩ else 0
  let ρRp : ℕ → ℝ := fun j => if hj : j < w.right.length then w.ρR ⟨j, hj⟩ else 0
  have hxL : ∀ i : Fin w.left.length, xLp i = w.xL i := fun i => dif_pos i.2
  have hxR : ∀ j : Fin w.right.length, xRp j = w.xR j := fun j => dif_pos j.2
  have hρL : ∀ i : Fin w.left.length, ρLp i = w.ρL i := fun i => dif_pos i.2
  have hρR : ∀ j : Fin w.right.length, ρRp j = w.ρR j := fun j => dif_pos j.2
  obtain ⟨σ, hσ, R', -, hsup, -, hchar⟩ :=
    N42_1ActiveAnnounced.exists_closed_active_character hk (0 : ℝ) e.law h E hEm hEr htr0 hC'
      hw.2 r' hTm hT_r' hρL hρR hxL hxR
  have hreg_pos : ∀ᵐ ω ∂e.law, N2_3.Regular w (X ω) ∧ 0 < (X ω).life := by
    filter_upwards [hreg, hC.1.2.2.2.2] with ω hr hp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, -⟩ := hp
    exact ⟨hr, pos_iff_ne_zero.2 fun hz => hw.2 (h0 hz)⟩
  obtain ⟨R, hRG, -, hread, hτζ, hlim⟩ :=
    N42_1ActiveClosedLaw.exists_announced_event r hXm hreg_pos (test := fun _ => ⊤)
      measurable_const hT_r hEl hFil hT_r' hσ hsup
  have hgood_all := InteractingSLE.Theorem14.GW2KM2.ae_isGoodStopPath_all hk hEr hC'.1 hw.2
  have hgeom0 := N42_1ActiveClosedLaw.ae_closed_geometry hw hreg hEq hEl hC.1.2.2.2.2
    hgood_all (hread.mono fun _ hr => hr.1) hτζ hlim hxL hxR hρL hρR h
  let S : Set e.space := R ⁻¹' {ev : N42_1LaunchClosedLaw.Event | (N42_1LaunchClosedLaw.stage ev).life ≠ ⊤}
  have hS_obs : MeasurableSet[observed R] S := by
    have hme : MeasurableSet {ev : N42_1LaunchClosedLaw.Event | (N42_1LaunchClosedLaw.stage ev).life ≠ ⊤} :=
      ((PathMeasurable.measurable_life.comp N42_1LaunchClosedLaw.measurable_stage)
        (MeasurableSet.singleton ⊤)).compl
    exact ⟨_, hme, rfl⟩
  have hGm : InteractingSLE.Theorem14.GW2KM2.annSigmaR hT_r' hσ.1 ≤ e.sigma := InteractingSLE.Theorem14.GW2KM2.annSigmaR_le hT_r' hσ.1
  have hRm : @Measurable e.space N42_1LaunchClosedLaw.Event e.sigma _ R := hRG.mono hGm le_rfl
  let Y : e.space → HField := fun ω =>
    InteractingSLE.Exist.StagedLaw.recField k (InteractingSLE.Exist.StagedLaw.recOf (T ω) (E ω)) (h ω)
  have hYm : @Measurable e.space HField e.sigma _ Y := by
    have hrec_m : Measurable (fun ω => InteractingSLE.Exist.StagedLaw.recOf (T ω) (E ω)) :=
      InteractingSLE.Theorem14.GW2Schedule.measurable_recOf_joint hEm hEr hTm
    exact InteractingSLE.Exist.StagedLaw.measurable_recField_comp k hrec_m hC.2.1
  let A : e.space → HField := fun ω => (X ω).active k (h ω) (X ω).life.toNNReal
  let C : e.space → InteractingSLE.Restart.BoundaryWord := fun ω =>
    InteractingSLE.Exist.StagedLaw.forceWord k w.left.length w.right.length
      (fun i => InteractingSLE.Exist.StagedLaw.markPosL
        (InteractingSLE.Exist.StagedLaw.rdrv (InteractingSLE.Exist.StagedLaw.recOf (T ω) (E ω)))
        (InteractingSLE.Exist.StagedLaw.rtime (InteractingSLE.Exist.StagedLaw.recOf (T ω) (E ω))) (xLp i))
      (fun j => InteractingSLE.Exist.StagedLaw.markPos
        (InteractingSLE.Exist.StagedLaw.rdrv (InteractingSLE.Exist.StagedLaw.recOf (T ω) (E ω)))
        (InteractingSLE.Exist.StagedLaw.rtime (InteractingSLE.Exist.StagedLaw.recOf (T ω) (E ω))) (xRp j))
      ρLp ρRp 0
  have hS_iff : ∀ᵐ ω ∂e.law, ω ∈ S ↔ (X ω).life ≠ ⊤ := by
    filter_upwards [hread] with ω hr
    change (N42_1LaunchClosedLaw.stage (R ω)).life ≠ ⊤ ↔ (X ω).life ≠ ⊤
    rw [hr.1]
    by_cases htop : (X ω).life = ⊤
    · simp [T, htop]
    · simp [T, htop, RootData.stopped, ENNReal.coe_toNNReal htop]
  have hgeom_S : ∀ᵐ ω ∂e.law, ω ∈ S →
      (N42_1ActiveClosedLaw.wordRead w (R ω)).ordered ∧ Y ω = A ω ∧
      EqOn ((N42_1ActiveClosedLaw.wordRead w (R ω)).mean k) (C ω).mean H := by
    filter_upwards [hS_iff, hgeom0] with ω hiff hg hωS
    have hfin : min (T ω) (X ω).life ≠ ⊤ := by simpa [T] using hiff.1 hωS
    simpa [T, Y, A, C] using hg hfin
  have hchar_S : ∀ φ : HTest, ∀ᵐ ω ∂e.law, ω ∈ S →
      e.law[fun ω' => Complex.exp (Complex.I * (Y ω' φ : ℂ)) |
          InteractingSLE.Theorem14.GW2KM2.annSigmaR hT_r' hσ.1] ω =
        InteractingSLE.Restart.gaussCF (C ω) φ := fun φ => by
    filter_upwards [hS_iff, hchar φ] with ω hiff hc hωS
    have hfin : min (T ω) (E ω).2 ≠ ⊤ := by simpa [T, hEl ω] using hiff.1 hωS
    simpa [T, Y, C, zero_mul] using hc hfin
  have hGiven_R := N42_1ActiveClosedLaw.given_closed_active_character hk w hGm hRG hS_obs hYm C hgeom_S hchar_S
  have hSm : MeasurableSet S := hRm.comap_le _ hS_obs
  have hS_eq : e.law.restrict S = e.law.restrict {ω | (X ω).life ≠ ⊤} := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [hS_iff] with ω hiff; exact propext hiff
  have hX_eq_stage : ∀ᵐ ω ∂e.law.restrict S, N42_1LaunchClosedLaw.stage (R ω) = X ω ∧
      N42_1ActiveClosedLaw.wordRead w (R ω) = (X ω).reword w (X ω).life.toNNReal ∧
      ((X ω).reword w (X ω).life.toNNReal).ordered ∧
      (Continuous (X ω).W ∧ ∀ d i, Continuous ((X ω).V d i)) ∧ (X ω).W 0 = 0 ∧ (X ω).life ≠ ⊤ := by
    rw [ae_restrict_iff' hSm]
    filter_upwards [hS_iff, hread, hreg, hgeom_S] with ω hiff hr hrg hg hωS
    have hfin : (X ω).life ≠ ⊤ := hiff.1 hωS
    have hst : N42_1LaunchClosedLaw.stage (R ω) = RootData.stopped (X ω) (X ω).life.toNNReal := by
      simpa [T, hfin] using hr.1
    have hstop_eq : RootData.stopped (X ω) (X ω).life.toNNReal = X ω := by
      apply N2_3.stage_ext
      · apply N2_3.drive_ext
        · funext t
          change (X ω).W (min (X ω).life.toNNReal t) = (X ω).W t
          by_cases hle : t ≤ (X ω).life.toNNReal
          · rw [min_eq_right hle]
          · push_neg at hle
            have hlt : (X ω).life < (t : ℝ≥0∞) := by
              rw [← ENNReal.coe_toNNReal hfin]; exact ENNReal.coe_lt_coe.2 hle
            rw [min_eq_left hle.le, (hrg.1.2.2.2 t hlt.le).1]
        · funext d i t
          change (X ω).V d i (min (X ω).life.toNNReal t) = (X ω).V d i t
          by_cases hle : t ≤ (X ω).life.toNNReal
          · rw [min_eq_right hle]
          · push_neg at hle
            have hlt : (X ω).life < (t : ℝ≥0∞) := by
              rw [← ENNReal.coe_toNNReal hfin]; exact ENNReal.coe_lt_coe.2 hle
            rw [min_eq_left hle.le, (hrg.1.2.2.2 t hlt.le).2 d i]
        · exact ENNReal.coe_toNNReal hfin
      · funext t
        change (X ω).η (min (X ω).life.toNNReal t) = (X ω).η t
        by_cases hle : t ≤ (X ω).life.toNNReal
        · rw [min_eq_right hle]
        · push_neg at hle
          have hlt : (X ω).life < (t : ℝ≥0∞) := by
            rw [← ENNReal.coe_toNNReal hfin]; exact ENNReal.coe_lt_coe.2 hle
          rw [min_eq_left hle.le, hrg.2.1.2.2.1 t hlt.le]
    have hst_X : N42_1LaunchClosedLaw.stage (R ω) = X ω := hst.trans hstop_eq
    have hw_eq : N42_1ActiveClosedLaw.wordRead w (R ω) = (X ω).reword w (X ω).life.toNNReal := by
      unfold N42_1ActiveClosedLaw.wordRead
      rw [hst, show (RootData.stopped (X ω) (X ω).life.toNNReal).life.toNNReal = (X ω).life.toNNReal by
        simp [RootData.stopped]]
      exact N42_1StoppedRecord.reword_stopped_eq hrg.1.1 (fun d i => hrg.1.2.1 d i) w (X ω).life.toNNReal
    exact ⟨hst_X, hw_eq, hw_eq ▸ (hg hωS).1, ⟨hrg.1.1, fun d i => hrg.1.2.1 d i⟩, hrg.2.2.1, hfin⟩
  -- transfer the law to the coupled law of the stage and the field
  have hXh_m : Measurable (fun ω => (X ω, h ω)) := hXm.prodMk hC.2.1
  have hfin_m : MeasurableSet {p : Stage × HField | p.1.life ≠ ⊤} :=
    ((PathMeasurable.measurable_life.comp measurable_fst) (MeasurableSet.singleton ⊤)).compl
  have hμ : (coupled k w).restrict {p : Stage × HField | p.1.life ≠ ⊤} =
      (e.law.restrict S).map (fun ω => (X ω, h ω)) := by
    rw [hS_eq, hlaw, Measure.restrict_map hXh_m hfin_m]; rfl
  let Lst : Kernel Stage HField := (N5_3.orderedWordKernel k hk).comap
    (fun a => N42_1WordReads.rewordC a w a.life.toNNReal) (measurable_reword_life w)
  have hLst : ∀ a : Stage, (Continuous a.W ∧ ∀ d i, Continuous (a.V d i)) →
      (a.reword w a.life.toNNReal).ordered →
      Lst a = (a.reword w a.life.toNNReal).field k := fun a hc ho => by
    show N5_3.orderedWordKernel k hk (N42_1WordReads.rewordC a w a.life.toNNReal) = _
    rw [rewordC_of_continuous hc]
    exact N5_3.orderedWordKernel_spec hk ho
  haveI : IsMarkovKernel Lst := by unfold Lst; infer_instance
  let F_act : Stage × HField → HField := fun p =>
    InteractingSLE.Exist.StagedLaw.recField k (InteractingSLE.Exist.StagedLaw.recOf ⊤
      (InteractingSLE.Theorem14.StagedReg.regularize ⊤ (p.1.W, p.1.life))) p.2
  have hreg_m : Measurable (fun p : Stage × HField =>
      InteractingSLE.Theorem14.StagedReg.regularize ⊤ (p.1.W, p.1.life)) :=
    (InteractingSLE.Theorem14.StagedReg.measurable_regularize ⊤).comp
      ((measurable_pi_iff.2 fun t => (N4_1Stage.measurable_W_at t).comp measurable_fst).prodMk
        (PathMeasurable.measurable_life.comp measurable_fst))
  have hF_m : Measurable F_act :=
    InteractingSLE.Exist.StagedLaw.measurable_recField_comp k
      (InteractingSLE.Theorem14.GW2Schedule.measurable_recOf_joint hreg_m
        (fun p => InteractingSLE.Theorem14.StagedReg.isRegularDriver_regularize ⊤ _)
        measurable_const) measurable_snd
  have h1 : Given (e.law.restrict S) (fun ω => N42_1LaunchClosedLaw.stage (R ω)) A Lst := by
    refine given_coarse hGiven_R N42_1LaunchClosedLaw.measurable_stage Lst ?_
    filter_upwards [hX_eq_stage] with ω ⟨g1, g2, g3, g4, _⟩
    rw [g1, g2, hLst _ g4 g3]
  have h2 : Given (e.law.restrict S) (fun ω => X ω) (fun ω => F_act (X ω, h ω)) Lst := by
    refine RMk.given_congr h1 (hX_eq_stage.mono fun ω g => g.1) ?_
    filter_upwards [hX_eq_stage] with ω g
    exact active_eq_recField_regularize g.2.2.2.1.1 g.2.2.2.2.1 g.2.2.2.2.2 (h ω)
  have h3 : Given ((coupled k w).restrict {p : Stage × HField | p.1.life ≠ ⊤})
      Prod.fst F_act Lst := by
    rw [hμ]
    exact N14_1.given_map hXh_m measurable_fst hF_m h2
  have hreg' : ∀ᵐ p ∂(coupled k w).restrict {p : Stage × HField | p.1.life ≠ ⊤},
      ((Continuous p.1.W ∧ ∀ d i, Continuous (p.1.V d i)) ∧
        (N42_1WordReads.rewordC p.1 w p.1.life.toNNReal).ordered) ∧
        p.1.W 0 = 0 ∧ p.1.life ≠ ⊤ := by
    filter_upwards [ae_restrict_of_ae (ae_coupled_regular hk hw), ae_restrict_mem hfin_m] with
      p g1 g2
    exact ⟨⟨g1.1, g1.2.2 g2⟩, g1.2.1, g2⟩
  have h4 := RMk.given_congr h3 Filter.EventuallyEq.rfl (hreg'.mono fun p g =>
    (active_eq_recField_regularize g.1.1.1 g.2.1 g.2.2 p.2).symm)
  refine N14_1.given_kernel_congr h4 ?_
  have h5 := (ae_map_iff measurable_fst.aemeasurable (measurableSet_continuous_stage.inter
    ((measurable_reword_life w) measurableSet_ordered_word))).2 (hreg'.mono fun p g => g.1)
  filter_upwards [h5] with a ha
  have h6 : (N42_1WordReads.rewordC a w a.life.toNNReal).ordered := ha.2
  rw [rewordC_of_continuous ha.1] at h6
  exact hLst a ha.1 h6

/-! ### 2. Full-pocket GFF freshness at `a.life = ⊤` for ANY `w.ready` (no `w.legal` required!; `closing_eq_of_life_top` reused from `N7_4SurviveField`) -/

/-- When `a.life = ⊤`, `meanObs k w (·, a)` has `PointMean k w p` and is continuous on `points p.dom`
for EVERY pocket `p.ofChord a.path` (without requiring `w.legal`!). -/
theorem meanObs_pointMean_of_life_top {k : ℝ} {w : Word} {a : Stage} {p : Pocket}
    (ha : a.generated) (hf : a.toDrive.frozen w) (hs : N2_8.SimpleStage a)
    (hW0 : a.W 0 = 0) (htr : a.toDrive.transports w) (hlife : a.life = ⊤)
    (hp : p.ofChord a.path) :
    N4_5J.PointMean k w p (fun z => N4_5MeanObserve.meanObs k w (z, a)) ∧
    ContinuousOn (fun z => N4_5MeanObserve.meanObs k w (z, a)) (points p.dom) := by
  have hF := N4_5ZL.frozen_good k w ha hf hs hW0 htr hp (Or.inl (Or.inl hlife))
  have hpos := N4_5ClosingMean.closeTime_pos ha hs hp (Or.inl (Or.inl hlife))
  have heq_cl : EqOn (fun z => N4_5MeanObserve.meanObs k w (z, a))
      (N4_5ClosingMean.closingMean k w a) (points p.dom) := by
    intro z hz
    have hzH := (N4_5ZR.pocket_sub_offTr hp hz).1
    have hclose := closing_eq_of_life_top ha hs hlife hp hF hz
    have hT : 0 < N4_5ClosingMean.closing a z := hclose.symm ▸ hpos
    have hle : N4_5ClosingMean.closing a z ≤ a.life := min_le_left _ _
    have he : (fun n => N4_5MeanObserve.meanStep k w n (z, a)) =
        (fun n => N4_5W.stageMean k w a (N4_5ClosingMean.approach (N4_5ClosingMean.closing a z) n) z) := by
      funext n
      rw [N4_5MeanObserve.meanStep_eq, N4_5MeanObserve.closeObs_eq hf.1 hzH]
      have ht := N4_5ClosingMean.approach_lt hT n
      have ht' := ht.trans_le hle
      have hz' : z ∈ QuantumZipper.H \ QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal)
          (N4_5ClosingMean.approach (N4_5ClosingMean.closing a z) n : ℝ) := ⟨hzH, fun h => Set.disjoint_left.1
            (N4_5ZM.disjoint_hull hp hF (hclose ▸ ht)) hz h⟩
      exact N4_5MeanObserve.stageMeanObs_eq hf.1 ht' hz'
        (N4_5MeanObserveCorrect.mark_order htr ht').1 (N4_5MeanObserveCorrect.mark_order htr ht').2
    unfold N4_5MeanObserve.meanObs N4_5ClosingMean.closingMean
    exact congrArg (fun f : ℕ → ℝ => limsup f atTop) he
  obtain ⟨m, hm⟩ := N4_5PointMean.exists_pointMean hp k w
  have hm_eq : EqOn (N4_5ClosingMean.closingMean k w a) m (points p.dom) := by
    intro z hz
    have hclose := closing_eq_of_life_top ha hs hlife hp hF hz
    obtain ⟨u, hu, hconv⟩ := hF.2.2
    obtain ⟨u', hu', hm'⟩ := hm
    have hEq := InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension
      (N4_5J.changes_finite hp w) hu hu'
    rw [← (N4_5J.pocket_facts hp).2.2.2.1] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [N4_5ClosingMean.closingMean, hclose]
    have hlim : Tendsto (fun n => N4_5W.stageMean k w a
        (N4_5ClosingMean.approach (N4_5ZE.closeTime a p) n) (localCoord p.chart y))
        atTop (𝓝 (u y + chi k * p.arg y)) :=
      (hconv.tendsto_at hy).comp (N4_5ClosingMean.approach_tendsto hpos)
    rw [hlim.limsup_eq, hm' y hy, hEq hy]
  have hpm : N4_5J.PointMean k w p (fun z => N4_5MeanObserve.meanObs k w (z, a)) := by
    obtain ⟨u, hu, h⟩ := hm
    refine ⟨u, hu, fun y hy => ?_⟩
    have hy' : localCoord p.chart y ∈ points p.dom := by
      rw [← (N4_5J.pocket_facts hp).2.2.2.1]; exact mem_image_of_mem _ hy
    exact (heq_cl hy').trans ((hm_eq hy').trans (h y hy))
  exact ⟨hpm, N4_5PointMean.continuousOn_pointMean hp hpm⟩

/-- **Full-pocket GFF freshness at `a.life = ⊤` for ANY `ordinary k` and `w.ready` (ZERO `w.legal`!)**:
for `(paired k w).map Prod.fst`-a.e. `c`, whenever the stage reader `G` of `N4_5ObservableMean.exists_stage_reader`
satisfies `(G c).life = ⊤`, EVERY pocket `p` with `p.ofChord c` has conditional law
`InteractingSLE.IsGFFWithBoundaryData ((paired k w).condKernel c) (p.inPocket k) (p.pocketHeights w k) (p.changes w)`! -/
theorem pocket_gff_of_life_top {k : ℝ} {w : Word} [IsFiniteMeasure (paired k w)] (hk : ordinary k) (hw : w.ready) :
    ∃ G : Curve → Stage, Measurable G ∧ (chordal k w).map G = stageLaw k w ∧
      (∀ᵐ c ∂(paired k w).map Prod.fst, (G c).path = c ∧ (G c).toDrive.frozen w ∧
        (G c).generated ∧ N2_8.SimpleStage (G c) ∧ (G c).W 0 = 0 ∧
        (G c).toDrive.transports w) ∧
      ∀ᵐ c ∂(paired k w).map Prod.fst, (G c).life = ⊤ →
        ∀ p : Pocket, p.ofChord c →
          InteractingSLE.IsGFFWithBoundaryData ((paired k w).condKernel c)
            (p.inPocket k) (p.pocketHeights w k) (p.changes w) := by
  haveI : IsProbabilityMeasure (paired k w) := N4_5K.isProb_paired hk hw
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hw.1).1.exists
  haveI : IsProbabilityMeasure e.law := hSC.1
  have hhm := hSC.2.1.2.1
  obtain ⟨-, r, hann, hstop⟩ := n2_2 k w hk.1 hw.1 e.law F X B h hSC
  obtain ⟨R, hR, hRae⟩ := hann hw
  let S := N4_5L.runMax R
  have hS := N4_5L.runMax_stop hR
  have hmono := N4_5L.runMax_le_succ R
  have hSl : ∀ n, ∀ᵐ ω ∂e.law, S n ω < (X ω).life := fun n => by
    filter_upwards [hRae] with ω hω
    exact N4_5L.runMax_lt (fun j => (hω.2.1 j).1) n
  have hSt : ∀ᵐ ω ∂e.law, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life) := by
    filter_upwards [hRae] with ω hω
    have he : (fun n => S n ω) = fun n => R n ω := funext (N4_5L.runMax_eq hω.1)
    rw [he]; exact hω.2.2
  have hA : ∀ n, ∃ Mn : e.space → HField, GreenGiven e.law (hS n).measurableSpace h Mn
      fun ω => N4_5L.offAt (X ω) (S n ω) := fun n => by
    obtain ⟨-, -, -, Mn, hG, -⟩ := hstop (S n) (hS n) (hSl n)
    exact ⟨Mn, hG⟩
  choose Mn hG using hA
  obtain ⟨Z, hZA, hZe⟩ := N4_5N.exists_path_measurable hSC hXm hfg r S hS hmono hSl hSt
  have hle : (⨆ n, (hS n).measurableSpace) ≤ e.sigma := iSup_le fun n => (hS n).measurableSpace_le
  have hZm : Measurable Z := hZA.mono hle le_rfl
  have hPair : e.law.map (fun ω => (Z ω, h ω)) = paired k w := by
    have ha := N4_5K.aem_pair hk.1 hw.1
    rw [← hlaw] at ha
    unfold paired
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable ha (hXm.prodMk hhm).aemeasurable]
    apply Measure.map_congr
    filter_upwards [hZe] with ω hω; simp only [Function.comp_apply, hω]
  have hZlaw : e.law.map Z = (paired k w).map Prod.fst := by
    rw [← hPair, Measure.map_map measurable_fst (hZm.prodMk hhm)]; rfl
  obtain ⟨G, hGm, hGmap, hGa⟩ := N4_5ObservableMean.exists_stage_reader hk hw
  rw [← N4_5ZT.paired_fst hk.1 hw.1] at hGa
  have hGsample := ae_of_ae_map hZm.aemeasurable (hZlaw.symm ▸ hGa)
  have hXlaw := N4_5ZN.map_stageLaw hk.1 hw.1 hSC hXm hfg
  have hsimple := n2_8 k w hk hw
  rw [← hXlaw] at hsimple
  have htr := N2_1.ae_reciprocal_transports (X := Stage.toDrive ∘ X) (F := F) (B := B) ⟨hSC.1, hSC.2.1.1⟩
  have hGZ : X =ᵐ[e.law] G ∘ Z := by
    filter_upwards [hGsample, hfg, hSC.2.1.1.2.2.2.2, ae_of_ae_map hXm.aemeasurable hsimple,
      htr, hZe, hSl 0] with ω hGω hfgω hinit hs htr he hpos
    obtain ⟨hp, hf, hg, hsG, hW0, htrG, -⟩ := hGω
    have he' : (X ω).path = (G (Z ω)).path := he.symm.trans hp.symm
    have hlife := (N4_5CapacityRead.life_eta_eq_of_path_eq hfgω.2 hg hs.1 hsG.1 hfgω.1.1 hf.1
      hinit.1 hW0 he').1
    have hposG : (0 : ℝ≥0∞) < (G (Z ω)).life := hlife ▸ (bot_le.trans_lt hpos)
    have hregX : N2_3.Regular w (X ω) := ⟨hfgω.1, hfgω.2, hinit.1, hinit.2.1, hinit.2.2.1⟩
    have hregG : N2_3.Regular w (G (Z ω)) := by
      refine ⟨hf, hg, hW0, ?_, ?_⟩
      · intro i
        obtain ⟨v, hv, heq⟩ := (htrG 0 (by simpa only [ENNReal.coe_zero] using hposG)).1 i
        exact (heq ⟨le_rfl, le_rfl⟩).trans (InteractingSLE.Certify2426.IsLeftForceImage.apply_zero hv)
      · intro j
        obtain ⟨v, hv, heq⟩ := (htrG 0 (by simpa only [ENNReal.coe_zero] using hposG)).2 j
        exact (heq ⟨le_rfl, le_rfl⟩).trans (InteractingSLE.Certify2426.IsRightForceImage.apply_zero hv)
    exact N4_5CapacityRead.stage_eq_of_path_eq hregX hregG hs hsG htr.2 htrG he'
  let M : Curve → ℂ → ℝ := fun c z => N4_5MeanObserve.meanObs k w (z, G c)
  have hFD := N4_5EndChord.driveInfo_le_chord_null hXm r hZm hGm hGZ
  -- Step A: Conditional characteristic function at every test `Φ` (verbatim from `N4_5ConditionalAll.C2`)!
  have hchar (Φ : HTest) : ∀ᵐ c ∂(paired k w).map Prod.fst,
      ∫ u, cis (u Φ) ∂(paired k w).condKernel c =
        charGaussian (N4_5KernelMean.kernelMean k w Φ c)
          (QuantumZipper.zeroGFFTestCov (N4_5K.offTr c) Φ Φ) := by
    let f : HField → ℂ := fun u => cis (u Φ)
    have hf : Measurable f := by
      convert N4_5K.measurable_cexp Φ using 1; funext u; simp [f, cis, mul_comm]
    have hfi : Integrable (f ∘ h) e.law := Integrable.of_bound (hf.comp hhm).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => N4_5L.norm_cis_le (h ω Φ))
    have hi := N4_5T.integrable_eval hSC Φ
    have hce := N4_5EndChord.condExp_end_eq_chord hk hw hSC hXm hfg r hS hZA hZe hfi
    have hJ := (N4_5EndChord.condExp_end_eq_chord hk hw hSC hXm hfg r hS hZA hZe hi).trans
      (N4_5KernelMean.condExp_kernelMean hZm hhm hPair Φ hi)
    have hK := condExp_ae_eq_integral_condDistrib hZm hhm.aemeasurable hf.stronglyMeasurable hfi
    have hKD (μ ν : Measure (Curve × HField)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
        (heq : μ = ν) : μ.condKernel = ν.condKernel := by subst ν; rfl
    have heK : condDistrib h Z e.law = (paired k w).condKernel := by
      rw [condDistrib]; exact hKD _ _ hPair
    rw [heK] at hK
    have hχ := N4_5ZR.condChar_end hSC hfg r hS hmono hSl hSt hG Φ
    rw [← hZlaw]
    refine (ae_map_iff hZm.aemeasurable (measurableSet_eq_fun
      (hf.stronglyMeasurable.integral_kernel (κ := (paired k w).condKernel)).measurable
      (N4_5L.continuous_charGaussian.measurable.comp ((N4_5KernelMean.measurable_kernelMean Φ).prodMk
        (N4_5M.measurable_cov_offTr Φ Φ))))).2 ?_
    filter_upwards [hce.trans hK, hχ, hJ, hZe] with ω h1 h2 h3 he
    exact h1.symm.trans (h2.trans (by rw [h3, ← he]; rfl))
  -- Step B: For each connected compact `Kc s ⊆ H` and each test `Φ` supported in `Kc s`,
  -- when `(G c).life = ⊤`, `kernelMean k w Φ c = ∫ z, M c z * Φ z` for EVERY `p.ofChord c` with `Kc s ⊆ points p.dom`!
  have hmean_Kc : ∀ (s : Finset (ℚ × ℚ × ℚ)) (Φ : HTest),
      tsupport Φ ⊆ N4_5ZQ.Kc s → N4_5ZQ.Kc s ⊆ QuantumZipper.H →
      IsPreconnected (N4_5ZQ.Kc s) → (N4_5ZQ.Kc s).Nonempty →
      ∀ᵐ c ∂(paired k w).map Prod.fst, (G c).life = ⊤ →
        ∀ p : Pocket, p.ofChord c → N4_5ZQ.Kc s ⊆ points p.dom →
          N4_5KernelMean.kernelMean k w Φ c = ∫ z, M c z * Φ z := by
    intro s Φ hΦ hKH hKp ⟨z₀, hz₀⟩
    have hK := N4_5ZQ.isCompact_Kc s
    obtain ⟨τ, hτ, hτlim, hlimit⟩ := N4_5CompactMeanLimit.exists_compact_mean_limit hk hw hSC hXm hfg r
      hS hmono hSl hSt Φ hK hKp hKH hz₀ hΦ
    choose TS hTS hTSe using fun n => N4_5StopRead.exists_stop_read hFD (hS n)
    choose Tτ hTτ hTτe using fun n => N4_5StopRead.exists_stop_read hFD (hτ n)
    let C : Curve → ℝ≥0∞ := fun c => N4_5MeanObserve.closeObs (z₀, G c)
    have hCm : Measurable C := N4_5MeanObserve.measurable_closeObs.comp (measurable_const.prodMk hGm)
    let U : ℕ → Curve → ℝ≥0∞ := fun n c => if C c < (G c).life then Tτ n c else TS n c
    have hUm (n : ℕ) : Measurable (U n) := Measurable.ite
      (measurableSet_lt hCm ((N2_3.measurable_drive_life.comp N2_3.measurable_toDrive).comp hGm))
      (hTτ n) (hTS n)
    let A : ℕ → Curve → ℝ := fun n c => N4_5MeanAtTime.pairAtTime k w Φ (G c, (U n c).toNNReal)
    have hAm (n : ℕ) : Measurable (A n) := (N4_5MeanAtTime.measurable_pairAtTime k w Φ).comp
      (hGm.prodMk (ENNReal.measurable_toNNReal.comp (hUm n)))
    have hUae : ∀ᵐ ω ∂e.law, C (Z ω) = N4_5ClosingMean.closing (X ω) z₀ ∧ ∀ n, U n (Z ω) =
        if N4_5ClosingMean.closing (X ω) z₀ < (X ω).life then τ n ω else S n ω := by
      filter_upwards [hfg, hGZ, ae_all_iff.2 hTSe, ae_all_iff.2 hTτe] with ω hf he hs ht
      change X ω = G (Z ω) at he
      have hCeq : C (Z ω) = N4_5ClosingMean.closing (X ω) z₀ := by
        change N4_5MeanObserve.closeObs (z₀, G (Z ω)) = _
        rw [← he, N4_5MeanObserve.closeObs_eq hf.1.1 (hKH hz₀)]
      exact ⟨hCeq, fun n => by
        simp only [U, hCeq, ← he, hs n, ht n]
        rfl⟩
    have hULim : ∀ᵐ c ∂(paired k w).map Prod.fst,
        (∀ n, U n c < C c) ∧ Tendsto (fun n => U n c) atTop (𝓝 (C c)) := by
      rw [← hZlaw]
      have hm : MeasurableSet {c | (∀ n, U n c < C c) ∧ Tendsto (fun n => U n c) atTop (𝓝 (C c))} := by
        rw [setOf_and, setOf_forall]
        exact (MeasurableSet.iInter fun n => measurableSet_lt (hUm n) hCm).inter
          (measurableSet_tendsto_fun (l := atTop) hUm hCm)
      refine (ae_map_iff hZm.aemeasurable hm).2 ?_
      filter_upwards [hUae, hτlim, ae_all_iff.2 hSl, hSt] with ω hU hτ hSlt hSlimit
      by_cases hc : N4_5ClosingMean.closing (X ω) z₀ < (X ω).life
      · simpa only [hU.1, hU.2, if_pos hc] using hτ
      · have he : N4_5ClosingMean.closing (X ω) z₀ = (X ω).life := le_antisymm (min_le_left _ _) (not_lt.1 hc)
        simpa only [hU.1, hU.2, if_neg hc, he, lt_irrefl, if_false] using And.intro hSlt hSlimit
    have hi := N4_5T.integrable_eval hSC Φ
    have hJ := (N4_5EndChord.condExp_end_eq_chord hk hw hSC hXm hfg r hS hZA hZe hi).trans
      (N4_5KernelMean.condExp_kernelMean hZm hhm hPair Φ hi)
    have hALim : ∀ᵐ c ∂(paired k w).map Prod.fst, N4_5ZQ.Kc s ⊆ (N4_5K.offTr c : Set ℂ) →
        Tendsto (fun n => A n c) atTop (𝓝 (N4_5KernelMean.kernelMean k w Φ c)) := by
      rw [← hZlaw]
      have hm : MeasurableSet {c : Curve | N4_5ZQ.Kc s ⊆ (N4_5K.offTr c : Set ℂ) →
          Tendsto (fun n => A n c) atTop (𝓝 (N4_5KernelMean.kernelMean k w Φ c))} := by
        have e : {c : Curve | N4_5ZQ.Kc s ⊆ (N4_5K.offTr c : Set ℂ) →
            Tendsto (fun n => A n c) atTop (𝓝 (N4_5KernelMean.kernelMean k w Φ c))} =
            {c | N4_5ZQ.Kc s ⊆ (N4_5K.offTr c : Set ℂ)}ᶜ ∪
            {c | Tendsto (fun n => A n c) atTop (𝓝 (N4_5KernelMean.kernelMean k w Φ c))} := by
          ext c; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
        rw [e]
        exact (N4_5ZV.measurableSet_compact_subset_offTr hK).compl.union
          (measurableSet_tendsto_fun (l := atTop) hAm (N4_5KernelMean.measurable_kernelMean Φ))
      refine (ae_map_iff hZm.aemeasurable hm).2 ?_
      filter_upwards [hlimit, hZe, hGZ, hUae, hJ] with ω hl he hg hU hj hKT
      have hKT' : N4_5ZQ.Kc s ⊆ QuantumZipper.H \ (X ω).path.finiteTrace := by rwa [← he]
      have h := hl hKT'
      rw [hj] at h
      refine h.congr fun n => ?_
      change X ω = G (Z ω) at hg
      simp only [A, hU.2, ← hg]
      rfl
    filter_upwards [hGa, hULim, hALim] with c hGω hU hA hlife p hp hKp'
    obtain ⟨hpath, hf, hg, hs, hW0, htr, -⟩ := hGω
    have hp' : p.ofChord (G c).path := by rwa [hpath]
    have hF := N4_5ZL.frozen_good k w hg hf hs hW0 htr hp' (Or.inl (Or.inl hlife))
    have hpm := (meanObs_pointMean_of_life_top (k := k) hg hf hs hW0 htr hlife hp').1
    have hc : C c = N4_5ZE.closeTime (G c) p := by
      change N4_5MeanObserve.closeObs (z₀, G c) = _
      rw [N4_5MeanObserve.closeObs_eq hf.1 (hKH hz₀), closing_eq_of_life_top hg hs hlife hp' hF (hKp' hz₀)]
    have hU' (n : ℕ) : U n c < N4_5ZE.closeTime (G c) p := hc ▸ hU.1 n
    have hseq : Tendsto (fun n => (U n c).toNNReal) atTop
        (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] N4_5ZE.closeTime (G c) p)) := by
      rw [tendsto_comap_iff]
      have e : ((fun s : ℝ≥0 => (s : ℝ≥0∞)) ∘ fun n => (U n c).toNNReal) = fun n => U n c :=
        funext fun n => ENNReal.coe_toNNReal (ne_top_of_lt (hU' n))
      rw [e]; exact tendsto_nhdsWithin_iff.2 ⟨hc ▸ hU.2, Eventually.of_forall hU'⟩
    have hlim := N4_5ZM.tendsto_pair_frozen k w (hf.1.comp continuous_real_toNNReal)
      hW0 hp' hF hpm Φ (hΦ.trans hKp')
    have hfin : Tendsto (fun n => A n c) atTop (𝓝 (∫ z, M c z * Φ z)) := by
      refine (hlim.comp hseq).congr fun n => ?_
      have ht : ((U n c).toNNReal : ℝ≥0∞) < N4_5ZE.closeTime (G c) p := by
        rw [ENNReal.coe_toNNReal (ne_top_of_lt (hU' n))]; exact hU' n
      have hd := (N4_5ZM.disjoint_hull hp' hF ht).mono_left (hΦ.trans hKp')
      exact (N4_5MeanAtTime.pairAtTime_eq hf htr (ht.trans_le hF.1) Φ hd).symm
    exact tendsto_nhds_unique (hA (hKp'.trans (N4_5ZR.pocket_sub_offTr hp))) hfin
  -- Step C: Assemble on the countable family `ψt s j` for every pocket `p.ofChord c`!
  have hmean_all : ∀ Φ : HTest, ∀ᵐ c ∂(paired k w).map Prod.fst, (G c).life = ⊤ →
      ∀ p : Pocket, p.ofChord c → tsupport Φ ⊆ points p.dom →
        N4_5KernelMean.kernelMean k w Φ c = ∫ z, M c z * Φ z := fun Φ => by
    have hall : ∀ s : Finset (ℚ × ℚ × ℚ), ∀ᵐ c ∂(paired k w).map Prod.fst,
        tsupport Φ ⊆ N4_5ZQ.Kc s → N4_5ZQ.Kc s ⊆ QuantumZipper.H →
        IsPreconnected (N4_5ZQ.Kc s) → (N4_5ZQ.Kc s).Nonempty →
        (G c).life = ⊤ → ∀ p : Pocket, p.ofChord c → N4_5ZQ.Kc s ⊆ points p.dom →
          N4_5KernelMean.kernelMean k w Φ c = ∫ z, M c z * Φ z := fun s => by
      by_cases hs : tsupport Φ ⊆ N4_5ZQ.Kc s ∧ N4_5ZQ.Kc s ⊆ QuantumZipper.H ∧
          IsPreconnected (N4_5ZQ.Kc s) ∧ (N4_5ZQ.Kc s).Nonempty
      · filter_upwards [hmean_Kc s Φ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2] with c hc _ _ _ _ using hc
      · exact ae_of_all _ fun c h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hs
    filter_upwards [ae_all_iff.2 hall] with c hc hlife p hp hΦ
    obtain ⟨z, hz, e⟩ := hp.2.2.2.1
    have hpo : IsOpen (points p.dom) := p.dom.isOpen
    have hpc : IsPreconnected (points p.dom) := e ▸ isPreconnected_connectedComponentIn
    have hzp : z ∈ points p.dom := e ▸ mem_connectedComponentIn hz
    have hpH : points p.dom ⊆ QuantumZipper.H := e ▸ (connectedComponentIn_subset _ _).trans sdiff_subset
    obtain ⟨s, hKs, hsp, hsc, hzs⟩ := N4_5ZQ.exists_Kc hpo hpc hzp Φ.hasCompactSupport hΦ
    exact hc s hKs (hsp.trans hpH) hsc ⟨z, hzs⟩ hlife p hp hsp
  have hchar_ctbl : ∀ᵐ c ∂(paired k w).map Prod.fst, (G c).life = ⊤ →
      ∀ (p : Pocket) (s : Finset (ℚ × ℚ × ℚ)) (j : InteractingSLE.Restart.RatComb),
        p.ofChord c → N4_5ZR.ob s ⊆ points p.dom →
        ∫ u, Complex.exp (Complex.I * (u (N4_5ZR.ψt s j) : ℂ)) ∂(paired k w).condKernel c =
          N4_5K.gCF (N4_5K.offTr c) (M c) (N4_5ZR.ψt s j) := by
    have h1 : ∀ (s : Finset (ℚ × ℚ × ℚ)) (j : InteractingSLE.Restart.RatComb), ∀ᵐ c ∂(paired k w).map Prod.fst, (G c).life = ⊤ →
        ∀ p : Pocket, p.ofChord c → N4_5ZR.ob s ⊆ points p.dom →
          ∫ u, Complex.exp (Complex.I * (u (N4_5ZR.ψt s j) : ℂ)) ∂(paired k w).condKernel c =
            N4_5K.gCF (N4_5K.offTr c) (M c) (N4_5ZR.ψt s j) := fun s j => by
      filter_upwards [hchar (N4_5ZR.ψt s j), hmean_all (N4_5ZR.ψt s j)] with c hc hm hlife p hp hsub
      have hts : tsupport (N4_5ZR.ψt s j) ⊆ points p.dom := (N4_5ZR.tsupport_ψt s j).trans hsub
      rw [N4_5L.gCF_eq, ← hm hlife p hp hts]
      simpa only [cis, mul_comm] using hc
    have h2 := ae_all_iff.2 fun s => ae_all_iff.2 fun j => h1 s j
    filter_upwards [h2] with c hc hlife p s j hp hsub
    exact hc s j hlife p hp hsub
  refine ⟨G, hGm, hGmap, hGa.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩, ?_⟩
  filter_upwards [hGa, hchar_ctbl] with c hGω hc hlife p hp
  obtain ⟨hpath, hf, hg, hs, hW0, htr, -⟩ := hGω
  have hp' : p.ofChord (G c).path := by rwa [hpath]
  obtain ⟨hpm, -⟩ := meanObs_pointMean_of_life_top (k := k) hg hf hs hW0 htr hlife hp'
  exact N4_5CompletedField.pocket_field_of_char hp hpm
    fun s j hsub => hc hlife p s j hp hsub

end IGBlueprint.Lib.N7_4
