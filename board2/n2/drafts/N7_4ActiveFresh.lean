import IGBlueprint.Lib.N7_4OppFactor
import IGBlueprint.Lib.N42_1ActiveKernelClose
import IGBlueprint.Lib.N42_1ActiveAEGeometry
import IGBlueprint.Lib.N4_5ConditionalAll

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

/-! ### 1. Active-field freshness at finite killing time `a.life ≠ ⊤` for any `w.ready` -/

/-- Deterministic equality `a.active k g a.life.toNNReal = recField k (recOf ⊤ (regularize ⊤ (a.W, a.life))) g`
for every stage `a` with continuous `a.W`, `a.W 0 = 0`, and `a.life ≠ ⊤`. -/
theorem active_eq_recField_regularize {k : ℝ} {a : Stage} (hW : Continuous a.W)
    (h0 : a.W 0 = 0) (hfin : a.life ≠ ⊤) (g : HField) :
    a.active k g a.life.toNNReal =
      InteractingSLE.Theorem14.GW2KM2.recField k
        (InteractingSLE.Theorem14.GW2KM2.recOf ⊤
          (InteractingSLE.Theorem14.StagedReg.regularize ⊤ (a.W, a.life))) g := by
  set E := InteractingSLE.Theorem14.StagedReg.regularize ⊤ (a.W, a.life)
  set R := InteractingSLE.Theorem14.GW2KM2.recOf ⊤ E
  set t := a.life.toNNReal
  have hEl : E.2 = a.life := InteractingSLE.Theorem14.StagedReg.regularize_snd ⊤ _
  have ht : InteractingSLE.Theorem14.GW2KM2.rtime R = (t : ℝ) := by
    simp [R, t, InteractingSLE.Theorem14.GW2KM2.rtime, InteractingSLE.Theorem14.GW2KM2.recOf, hEl]
  have he : EqOn a.toDrive.realDriver (InteractingSLE.Theorem14.GW2KM2.rdrv R) (Icc 0 (t : ℝ)) := by
    intro s hs
    have hs_le : (s.toNNReal : ℝ≥0∞) ≤ a.life := by
      rw [← ENNReal.coe_toNNReal hfin]
      exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)
    have hE_eq : E.1 s.toNNReal = a.W s.toNNReal :=
      InteractingSLE.Theorem14.StagedReg.regularize_eq_of_le (t := ⊤) h0 hW.continuousOn (by simpa using hs_le)
    have hmin : min t s.toNNReal = s.toNNReal := min_eq_right (Real.toNNReal_le_iff_le_coe.2 hs.2)
    change a.W s.toNNReal = E.1 (min (min ⊤ E.2).toNNReal s.toNNReal)
    simp only [hEl, min_top_left, hmin, hE_eq]
  have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using h0
  have hInv : EqOn (a.unzip t) (QuantumZipper.fwdMapInv
      (InteractingSLE.Theorem14.GW2KM2.rdrv R) (InteractingSLE.Theorem14.GW2KM2.rtime R)) QuantumZipper.H := by
    intro z hz
    rw [ht]
    exact InteractingSLE.LP.fwdMapInv_eq_of_eqOn_Icc hc
      (InteractingSLE.Theorem14.GW2KM2.continuous_rdrv R) hW0
      (InteractingSLE.Theorem14.GW2KM2.rdrv_zero R) t.coe_nonneg he hz
  have hLog (z : ℂ) : QuantumZipper.logDerivFwd a.toDrive.realDriver t z =
      QuantumZipper.logDerivFwd (InteractingSLE.Theorem14.GW2KM2.rdrv R)
        (InteractingSLE.Theorem14.GW2KM2.rtime R) z := by
    rw [ht]
    unfold QuantumZipper.logDerivFwd
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    rw [InteractingSLE.Ito.fwdMap_congr_of_eqOn_of_le he hs.2]
  have hfields : a.active k g t = pullAdd hWin
      (QuantumZipper.fwdMapInv (InteractingSLE.Theorem14.GW2KM2.rdrv R)
        (InteractingSLE.Theorem14.GW2KM2.rtime R))
      (fun z => chi k * (QuantumZipper.logDerivFwd (InteractingSLE.Theorem14.GW2KM2.rdrv R)
        (InteractingSLE.Theorem14.GW2KM2.rtime R)
        (QuantumZipper.fwdMapInv (InteractingSLE.Theorem14.GW2KM2.rdrv R)
          (InteractingSLE.Theorem14.GW2KM2.rtime R) z)).im) g := by
    unfold Stage.active
    apply N4_6FieldRead.pullAdd_congr_on g hInv
    intro z hz; dsimp only; rw [hInv hz, hLog]
  rw [hfields]
  change pullAdd hWin _ (fun z => chi k * N37_3.logTerm (InteractingSLE.Theorem14.GW2KM2.rdrv R)
    (InteractingSLE.Theorem14.GW2KM2.rtime R) z) g = InteractingSLE.Theorem14.GW2KM2.recField k R g
  rw [N37_3.pullAdd_eq_chartTransport (InteractingSLE.Theorem14.GW2KM2.continuous_rdrv R)
    (InteractingSLE.Theorem14.GW2KM2.rdrv_zero R) (InteractingSLE.Theorem14.GW2KM2.rtime_nonneg R)]
  unfold InteractingSLE.Theorem14.GW2KM2.recField
  simp only [InteractingSLE.Theorem14.GW2KM2.recChart_eq]
  rfl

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
    isStoppingTime_const _ ⊤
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
    exact ⟨hr, hp.life_pos⟩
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
  let G := InteractingSLE.Theorem14.GW2KM2.annSigmaR hT_r' hσ.1
  have hGm : G ≤ e.sigma := InteractingSLE.Theorem14.GW2KM2.annSigmaR_le hT_r' hσ.1
  have hRm : @Measurable e.space N42_1LaunchClosedLaw.Event e.sigma _ R := hRG.mono hGm le_rfl
  let Y : e.space → HField := fun ω =>
    InteractingSLE.Theorem14.GW2KM2.recField k (InteractingSLE.Theorem14.GW2KM2.recOf (T ω) (E ω)) (h ω)
  have hYm : @Measurable e.space HField e.sigma _ Y := by
    have hrec_m : Measurable (fun ω => InteractingSLE.Theorem14.GW2KM2.recOf (T ω) (E ω)) :=
      InteractingSLE.Theorem14.GW2KM2.GW2Schedule.measurable_recOf_joint hEm hEr hTm
    exact (InteractingSLE.Theorem14.GW2KM2.measurable_recField k).comp (hrec_m.prodMk hC.2.1)
  let A : e.space → HField := fun ω => (X ω).active k (h ω) (X ω).life.toNNReal
  let C : e.space → InteractingSLE.BoundaryWord := fun ω =>
    InteractingSLE.Theorem14.GW2KM2.forceWord k w.left.length w.right.length
      (fun i => InteractingSLE.Theorem14.GW2KM2.markPosL
        (InteractingSLE.Theorem14.GW2KM2.rdrv (InteractingSLE.Theorem14.GW2KM2.recOf (T ω) (E ω)))
        (InteractingSLE.Theorem14.GW2KM2.rtime (InteractingSLE.Theorem14.GW2KM2.recOf (T ω) (E ω))) (xLp i))
      (fun j => InteractingSLE.Theorem14.GW2KM2.markPos
        (InteractingSLE.Theorem14.GW2KM2.rdrv (InteractingSLE.Theorem14.GW2KM2.recOf (T ω) (E ω)))
        (InteractingSLE.Theorem14.GW2KM2.rtime (InteractingSLE.Theorem14.GW2KM2.recOf (T ω) (E ω))) (xRp j))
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
      e.law[fun ω' => Complex.exp (Complex.I * (Y ω' φ : ℂ)) | G] ω =
        InteractingSLE.Theorem14.GW2KM2.gaussCF (C ω) φ := fun φ => by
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
            rw [min_eq_left hle.le, (hrg.1.2.2.2 t hlt).1]
        · funext d i t
          change (X ω).V d i (min (X ω).life.toNNReal t) = (X ω).V d i t
          by_cases hle : t ≤ (X ω).life.toNNReal
          · rw [min_eq_right hle]
          · push_neg at hle
            have hlt : (X ω).life < (t : ℝ≥0∞) := by
              rw [← ENNReal.coe_toNNReal hfin]; exact ENNReal.coe_lt_coe.2 hle
            rw [min_eq_left hle.le, (hrg.1.2.2.2 t hlt).2.1 d i]
        · exact ENNReal.coe_toNNReal hfin
      · funext t
        change (X ω).η (min (X ω).life.toNNReal t) = (X ω).η t
        by_cases hle : t ≤ (X ω).life.toNNReal
        · rw [min_eq_right hle]
        · push_neg at hle
          have hlt : (X ω).life < (t : ℝ≥0∞) := by
            rw [← ENNReal.coe_toNNReal hfin]; exact ENNReal.coe_lt_coe.2 hle
          rw [min_eq_left hle.le, (hrg.1.2.2.2 t hlt).2.2]
    have hst_X : N42_1LaunchClosedLaw.stage (R ω) = X ω := hst.trans hstop_eq
    have hw_eq : N42_1ActiveClosedLaw.wordRead w (R ω) = (X ω).reword w (X ω).life.toNNReal := by
      unfold N42_1ActiveClosedLaw.wordRead
      rw [hst, show (RootData.stopped (X ω) (X ω).life.toNNReal).life.toNNReal = (X ω).life.toNNReal by
        simp [RootData.stopped]]
      exact N42_1StoppedRecord.reword_stopped_eq hrg.1.1 (fun d i => hrg.1.2.1 d i) w (X ω).life.toNNReal
    exact ⟨hst_X, hw_eq, hw_eq ▸ (hg hωS).1, ⟨hrg.1.1, fun d i => hrg.1.2.1 d i⟩, hrg.2.2.1, hfin⟩
  -- Build a Borel kernel `K_st : Stage → Measure HField` matching `(a.reword w a.life.toNNReal).field k`!
  obtain ⟨L, hLm, hLe⟩ := N5_3.exists_word_field_kernel k hk
  let rewordB : Stage → Word := fun a => N42_1WordReads.rewordC a w a.life.toNNReal
  have hreB_m : Measurable rewordB :=
    N42_1WordReads.measurable_rewordC.comp
      ((measurable_id.prodMk (ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life)).prodMk measurable_const)
  let K_st : Stage → Measure HField := fun a => L (rewordB a)
  have hKst_m : Measurable K_st := hLm.comp hreB_m
  have hcont_m : MeasurableSet {a : Stage | Continuous a.W ∧ ∀ d i, Continuous (a.V d i)} := by
    have hm : Measurable fun a : Stage =>
        decide (Continuous a.W ∧ ∀ d i, Continuous (a.V d i)) :=
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp N2_3.measurable_driveObs))).comp
        N2_3.measurable_toDrive
    have e : {a : Stage | Continuous a.W ∧ ∀ d i, Continuous (a.V d i)} =
        (fun a : Stage => decide (Continuous a.W ∧ ∀ d i, Continuous (a.V d i))) ⁻¹' {true} := by
      ext a; simp
    rw [e]; exact hm (measurableSet_singleton _)
  have hord_m : MeasurableSet {a : Stage | (rewordB a).ordered} := by
    let D := N2_3KK.encN w.left.length w.right.length ∘ rewordB
    have hDm := (N2_3KK.measurable_encN w.left.length w.right.length).comp hreB_m
    have heq : {a : Stage | (rewordB a).ordered} =
        D ⁻¹' {v | InteractingSLE.IsOrderedForceWord v.1.1 v.1.2} := by
      ext a; change (rewordB a).ordered ↔ _
      have hL : (rewordB a).left.length = w.left.length := List.length_ofFn
      have hR : (rewordB a).right.length = w.right.length := List.length_ofFn
      rw [← hL, ← hR, N2_3KK.encN_self]; rfl
    rw [heq]; exact hDm (InteractingSLE.Exist.Param12.measurableSet_isOrderedForceWord _ _)
  have hXh_m : Measurable (fun ω => (X ω, h ω)) := hXm.prodMk hC.2.1
  have hfin_m : MeasurableSet {p : Stage × HField | p.1.life ≠ ⊤} :=
    ((PathMeasurable.measurable_life.comp measurable_fst) (MeasurableSet.singleton ⊤)).compl
  set μ := (coupled k w).restrict {p : Stage × HField | p.1.life ≠ ⊤}
  have hμ_eq : μ = (e.law.restrict S).map (fun ω => (X ω, h ω)) := by
    rw [hS_eq, hlaw, Measure.restrict_map hXh_m hfin_m]; rfl
  have hμ_fst : μ.map Prod.fst = (e.law.restrict S).map X := by
    rw [hμ_eq, Measure.map_map measurable_fst hXh_m]; rfl
  have hreB_eq_of_cont : ∀ a : Stage, Continuous a.W → (∀ d i, Continuous (a.V d i)) →
      rewordB a = a.reword w a.life.toNNReal := fun a hW hV => by
    unfold rewordB N42_1WordReads.rewordC Stage.reword
    simp_rw [StageLaw.reg_eq hW, StageLaw.reg_eq (hV _ _)]
    rfl
  have hStage_reg_ae : ∀ᵐ a ∂μ.map Prod.fst,
      (Continuous a.W ∧ ∀ d i, Continuous (a.V d i)) ∧ (rewordB a).ordered := by
    rw [hμ_fst]
    refine (ae_map_iff hXm.aemeasurable (hcont_m.inter hord_m)).2 ?_
    filter_upwards [hX_eq_stage] with ω ⟨_, _, ho, hc, _, _⟩
    exact ⟨hc, (hreB_eq_of_cont _ hc.1 hc.2).symm ▸ ho⟩
  have hKst_ae : ∀ᵐ a ∂μ.map Prod.fst,
      K_st a = (a.reword w a.life.toNNReal).field k ∧
        IsProbabilityMeasure ((a.reword w a.life.toNNReal).field k) := by
    filter_upwards [hStage_reg_ae] with a ⟨hc, ho⟩
    have heq := hreB_eq_of_cont a hc.1 hc.2
    have ho' : (a.reword w a.life.toNNReal).ordered := heq ▸ ho
    exact ⟨by simp [K_st, heq, hLe _ ho'], N7_1F.isProb_word k _⟩
  -- Measurable active-field representative `F_act` agreeing with `p.1.active k p.2 p.1.life.toNNReal` a.e. on `μ`!
  let F_act : Stage × HField → HField := fun p =>
    InteractingSLE.Theorem14.GW2KM2.recField k
      (InteractingSLE.Theorem14.GW2KM2.recOf ⊤ (InteractingSLE.Theorem14.StagedReg.regularize ⊤ (p.1.W, p.1.life))) p.2
  have hreg_m : Measurable (fun p : Stage × HField =>
      InteractingSLE.Theorem14.StagedReg.regularize ⊤ (p.1.W, p.1.life)) :=
    (InteractingSLE.Theorem14.StagedReg.measurable_regularize ⊤).comp
      ((measurable_pi_iff.2 fun t => (N4_1Stage.measurable_W_at t).comp measurable_fst).prodMk
        (PathMeasurable.measurable_life.comp measurable_fst))
  have hF_m : Measurable F_act :=
    (InteractingSLE.Theorem14.GW2KM2.measurable_recField k).comp
      ((InteractingSLE.Theorem14.GW2KM2.GW2Schedule.measurable_recOf_joint hreg_m
        (fun p => InteractingSLE.Theorem14.StagedReg.isRegularDriver_regularize ⊤ _) measurable_const).prodMk
        measurable_snd)
  have hT_m : MeasurableSet {p : Stage × HField |
      (Continuous p.1.W ∧ ∀ d i, Continuous (p.1.V d i)) ∧ p.1.W 0 = 0 ∧ p.1.life ≠ ⊤} :=
    (measurable_fst hcont_m).inter
      ((measurableSet_eq_fun ((N4_1Stage.measurable_W_at 0).comp measurable_fst) measurable_const).inter hfin_m)
  have hT_ae : ∀ᵐ p ∂μ, (Continuous p.1.W ∧ ∀ d i, Continuous (p.1.V d i)) ∧ p.1.W 0 = 0 ∧ p.1.life ≠ ⊤ := by
    rw [hμ_eq]
    refine (ae_map_iff hXh_m.aemeasurable hT_m).2 ?_
    filter_upwards [hX_eq_stage] with ω ⟨_, _, _, hc, h0, hfin⟩
    exact ⟨hc, h0, hfin⟩
  have hact_ae : F_act =ᵐ[μ] fun p => p.1.active k p.2 p.1.life.toNNReal := by
    filter_upwards [hT_ae] with p ⟨hc, h0, hfin⟩
    exact (active_eq_recField_regularize hc.1 h0 hfin p.2).symm
  have hact_am : AEMeasurable (fun p : Stage × HField => p.1.active k p.2 p.1.life.toNNReal) μ :=
    hF_m.aemeasurable.congr hact_ae
  refine ⟨measurable_fst.aemeasurable, hact_am, hKst_m.aemeasurable.congr (hKst_ae.mono fun _ h => h.1),
    hKst_ae.mono fun _ h => h.2, fun U V hU hV => ?_⟩
  -- Evaluate LHS and RHS by transferring through `hμ_eq` and `hGiven_R`!
  have hLHS : μ (Prod.fst ⁻¹' U ∩ (fun p : Stage × HField => p.1.active k p.2 p.1.life.toNNReal) ⁻¹' V) =
      (e.law.restrict S) (R ⁻¹' (N42_1LaunchClosedLaw.stage ⁻¹' U) ∩ A ⁻¹' V) := by
    have h1 : μ (Prod.fst ⁻¹' U ∩ (fun p : Stage × HField => p.1.active k p.2 p.1.life.toNNReal) ⁻¹' V) =
        μ (Prod.fst ⁻¹' U ∩ F_act ⁻¹' V) := by
      refine measure_congr ?_
      filter_upwards [hact_ae] with p hp
      change (p.1 ∈ U ∧ p.1.active k p.2 p.1.life.toNNReal ∈ V) = (p.1 ∈ U ∧ F_act p ∈ V)
      rw [hp]
    rw [h1, hμ_eq, Measure.map_apply hXh_m ((measurable_fst hU).inter (hF_m hV))]
    refine measure_congr ?_
    filter_upwards [hX_eq_stage] with ω ⟨hst, _, _, hc, h0, hfin⟩
    change (X ω ∈ U ∧ F_act (X ω, h ω) ∈ V) = (N42_1LaunchClosedLaw.stage (R ω) ∈ U ∧ A ω ∈ V)
    rw [hst, ← active_eq_recField_regularize hc.1 h0 hfin (h ω)]
  rw [hLHS, hGiven_R.2.2.2.2 (N42_1LaunchClosedLaw.stage ⁻¹' U) V
    (N42_1LaunchClosedLaw.measurable_stage hU) hV]
  have hRHS_eq : ∫⁻ ev in N42_1LaunchClosedLaw.stage ⁻¹' U, (N42_1ActiveClosedLaw.wordRead w ev).field k V
        ∂(e.law.restrict S).map R =
      ∫⁻ a in U, K_st a V ∂(e.law.restrict S).map (N42_1LaunchClosedLaw.stage ∘ R) := by
    rw [← Measure.map_map N42_1LaunchClosedLaw.measurable_stage hRm,
      setLIntegral_map hU ((Measure.measurable_coe hV).comp hKst_m) N42_1LaunchClosedLaw.measurable_stage]
    refine setLIntegral_congr_fun (N42_1LaunchClosedLaw.measurable_stage hU) ?_
    refine (ae_map_iff hRm.aemeasurable (N42_1ActiveClosedLaw.measurableSet_ordered_wordRead w)).2 ?_
    rw [ae_restrict_iff' hSm]
    filter_upwards [hgeom_S] with ω hg hωS
    intro _
    have ho := (hg hωS).1
    change (N42_1ActiveClosedLaw.wordRead w (R ω)).field k V = L (N42_1ActiveClosedLaw.wordRead w (R ω)) V
    rw [hLe _ ho]
  rw [hRHS_eq, show (e.law.restrict S).map (N42_1LaunchClosedLaw.stage ∘ R) = μ.map Prod.fst by
    rw [hμ_fst]; exact Measure.map_congr (hX_eq_stage.mono fun _ hx => hx.1)]
  refine setLIntegral_congr_fun hU ?_
  filter_upwards [hKst_ae] with a ha _
  rw [ha.1]

/-! ### 2. Full-pocket GFF freshness at `a.life = ⊤` for ANY `w.ready` (no `w.legal` required!) -/

/-- When `a.life = ⊤`, `closing a z = closeTime a p` for EVERY pocket `p.ofChord a.path` (without
requiring `w.legal` or `p.eligible w a.path`!). -/
theorem closing_eq_of_life_top {k : ℝ} {w : Word} {a : Stage} {p : Pocket}
    (ha : a.generated) (hs : N2_8.SimpleStage a) (hlife : a.life = ⊤)
    (hp : p.ofChord a.path) (hF : N4_5ZL.Frozen k w a p) {z : ℂ}
    (hz : z ∈ points p.dom) : N4_5ClosingMean.closing a z = N4_5ZE.closeTime a p := by
  have hH : z ∈ QuantumZipper.H := (N4_5ZR.pocket_sub_offTr hp hz).1
  have hs₁ : N4_5ZE.closeTime a p ≤ QuantumZipper.swallowTime (fun s : ℝ => a.W s.toNNReal) z := by
    refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
    have hd := N4_5ZM.disjoint_hull hp hF ht
    have hn : z ∉ QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal) (t : ℝ) :=
      fun h => Set.disjoint_left.1 hd hz h
    have hi : ENNReal.ofReal (t : ℝ) < QuantumZipper.swallowTime (fun s : ℝ => a.W s.toNNReal) z :=
      lt_of_not_ge fun h => hn ⟨hH, h⟩
    rw [ENNReal.ofReal_coe_nnreal] at hi
    exact hi.le
  refine le_antisymm ?_ (le_min hF.1 hs₁)
  rcases hF.1.eq_or_lt with he | he
  · exact (min_le_left _ _).trans_eq he.symm
  · have h := (N4_5ZQ.pocket_sub_hull ha hs hp (Or.inl (Or.inl hlife)) he hz).2
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (ne_top_of_lt he)] at h
    exact (min_le_right _ _).trans h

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
    rw [he]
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
theorem pocket_gff_of_life_top {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) :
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
        exact (heq ⟨le_rfl, le_rfl⟩).trans (InteractingSLE.IsLeftForceImage.apply_zero hv)
      · intro j
        obtain ⟨v, hv, heq⟩ := (htrG 0 (by simpa only [ENNReal.coe_zero] using hposG)).2 j
        exact (heq ⟨le_rfl, le_rfl⟩).trans (InteractingSLE.IsRightForceImage.apply_zero hv)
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
      exact ⟨hCeq, fun n => by simp only [U, hCeq, ← he, hs n, ht n]⟩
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
    filter_upwards [hGa, hULim, hALim] with c hGω hU hA hlife p hp hKp'
    obtain ⟨hpath, hf, hg, hs, hW0, htr, -⟩ := hGω
    have hp' : p.ofChord (G c).path := by rwa [hpath]
    have hF := N4_5ZL.frozen_good k w hg hf hs hW0 htr hp' (Or.inl (Or.inl hlife))
    have hpm := (meanObs_pointMean_of_life_top hg hf hs hW0 htr hlife hp').1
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
      ∀ (p : Pocket) (s : Finset (ℚ × ℚ × ℚ)) (j : ℕ),
        p.ofChord c → N4_5ZR.ob s ⊆ points p.dom →
        ∫ u, Complex.exp (Complex.I * (u (N4_5ZR.ψt s j) : ℂ)) ∂(paired k w).condKernel c =
          N4_5K.gCF (N4_5K.offTr c) (M c) (N4_5ZR.ψt s j) := by
    have h1 : ∀ (s : Finset (ℚ × ℚ × ℚ)) (j : ℕ), ∀ᵐ c ∂(paired k w).map Prod.fst, (G c).life = ⊤ →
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
  obtain ⟨hpm, hcont⟩ := meanObs_pointMean_of_life_top hg hf hs hW0 htr hlife hp'
  have hloc : LocallyIntegrableOn (M c) (points p.dom) := hcont.locallyIntegrableOn p.dom.isOpen.measurableSet
  have hsub_off : p.dom ≤ N4_5K.offTr c := N4_5ZR.pocket_sub_offTr hp
  have hopen_diff : IsOpen ((N4_5K.offTr c : Set ℂ) \ points p.dom) :=
    N4_5J.isOpen_diff_comp (N4_5K.offTr c).isOpen hp.2.2.2.1
  have hG_zbgff := N4_5ZR.zbgff_of_char (U := N4_5K.offTr c) (W := p.dom) (N4_5K.offTr_sub c)
    hsub_off hopen_diff hloc (fun s j hsub => hc hlife p s j hp hsub)
  have hPmean : N4_5J.PocketMean k w p (M c) := N4_5J.pocketMean_of_point hp hpm
  have hcon := N4_5J.pc_conformal hp
  have hdom : ((N4_5J.pc p).dom : Set ℂ) = points p.dom := N4_5J.coe_pc_dom hp
  have hpull := N4_5J.zbgff_pull hcon (by rw [hdom]) (fun z hz => (N4_5K.offTr_sub c) (hsub_off (hdom ▸ hz)))
    (chi k) (M c) hG_zbgff
  -- Convert `IsZBGFFProcess` of pulled field + `PocketMean` into `IsGFFWithBoundaryData`!
  have hm_inp : Measurable (p.inPocket k) := by
    have heq : p.inPocket k = fun g => pullAdd hWin (localCoord p.chart) (fun z => -chi k * p.arg z) g :=
      funext (N4_5J.inPocket_eq p k)
    rw [heq]
    have hf := N4_5J.pocket_facts hp
    exact N4_1.measurable_pullAdd hf.1 hf.2.1
      (fun z hz => (N4_5K.offTr_sub c) (hsub_off (hf.2.2.2.1 ▸ mem_image_of_mem _ hz)))
      (fun z hz => (hf.2.2.1.2 z hz).1) (continuousOn_const.mul hf.2.2.1.1)
  refine ⟨hm_inp, fun u₀ hu₀ => ?_⟩
  have heq : (fun φ : HTest => fun g : HField => p.inPocket k g φ - ∫ z, u₀ z * φ z) =
      fun φ g => pullAdd hWin (localCoord p.chart) (fun z => -chi k * p.arg z) g φ -
        N4_5J.pmean (localCoord p.chart) p.arg (chi k) (M c) φ := by
    funext φ g
    rw [N4_5J.inPocket_eq p k g, hPmean u₀ hu₀ φ]
  rw [heq]
  exact hpull

end IGBlueprint.Lib.N7_4
