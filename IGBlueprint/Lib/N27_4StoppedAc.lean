import IGBlueprint.S27OrderData
import IGBlueprint.S02Path
import IGBlueprint.S04Local
import IGBlueprint.S05
import IGBlueprint.Lib.N4_6BoundaryFamily
import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N4_6ReceivingCode
import IGBlueprint.Lib.N4_6Receiving
import IGBlueprint.Lib.N4_6HistoryRead
import IGBlueprint.Lib.N4_6HistoryForward
import IGBlueprint.Lib.N4_6Active
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N4_1Rec
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N61_1L
import IGBlueprint.Lib.N5_2FixedGraph
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N27_4LocalCapConstruct
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.Lib.N27_4_HistRead
import IGBlueprint.Lib.N27_4_HistStage
import IGBlueprint.Lib.N4_6TipClass
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N4_6LandingStop
import IGBlueprint.Lib.N5_2

/-!
# Node 27.4: the receiver of a stopped branch avoids null sets, and caps on histories

* `ae_boundary_receiving_null`: for jointly Borel chart data `(F, arg)` on histories and a null set of the
  local reference law, almost surely every landing whose matched launch agrees with the chart data has its
  local segment and field outside the null set.
* `exists_hist_localRec_F_arg`: the chart and the angle of an observed local record are jointly Borel
  functions of the history.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6Receiving IGBlueprint.Lib.N4_6ReceivingCode
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6HistoryForward IGBlueprint.Lib.N4_6Active
open IGBlueprint.Lib.N4_6LandingStop IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N4_6BoundaryFamily
open IGBlueprint.Lib.N2_3KK
open InteractingSLE.LocalExt InteractingSLE.Sec2.Assembly InteractingSLE.Exist.Param12
open QuantumZipper (H Hbar)

theorem word_one_shifted_ordered (s : Side) (m : ℝ) : (Word.one s s.sign m).ordered := by
  cases s
  · refine ⟨fun i j _ => ?_, fun i => ?_, fun i => i.elim0, fun i => i.elim0⟩
    · fin_cases i
      fin_cases j
      exact le_rfl
    · fin_cases i
      simp [Word.xL, Word.one, Side.select, Side.sign]
  · refine ⟨fun i => i.elim0, fun i => i.elim0, fun i j _ => ?_, fun i => ?_⟩
    · fin_cases i
      fin_cases j
      exact le_rfl
    · fin_cases i
      simp [Word.xR, Word.one, Side.select, Side.sign]

theorem measurable_cast_fld {U V : Window} (h : U = V) :
    Measurable (fun u : Fld U => (h ▸ u : Fld V)) := by
  subst h
  exact measurable_id

/-! ### 2. Receiving null-set theorem on `coupled k w_q` -/

/-- Exact null-set counterpart of `N4_6BoundaryFamily.ae_boundary_receiving_family`:
for ANY jointly measurable `(F, arg)` on `DrivingHist w_q.left.length w_q.right.length × ℂ`
and ANY Borel set `S_null ⊆ Curve × Fld (hCap 2)` with `localReference k w_p S_null = 0`,
almost surely under `coupled k w_q`, EVERY genuine landing end `τ` of `p.1` whose valid matched
launch `L` on `N6_3Nest.semiNest 1` agrees with `(F K, arg K)` satisfies
`(L.segment (semiNest 1) (p.1.liftedFuture τ), castCap (L.localField (semiNest 1) k (p.1.active k p.2 τ))) ∉ S_null`! -/
theorem ae_boundary_receiving_null {k d : ℝ} {e : Side} (hk : flowing k) (hd : 0 < d)
    (F : DrivingHist (Word.one e.opp e.opp.sign (d / lam k - 2)).left.length
          (Word.one e.opp e.opp.sign (d / lam k - 2)).right.length → ℂ → ℂ)
    (arg : DrivingHist (Word.one e.opp e.opp.sign (d / lam k - 2)).left.length
            (Word.one e.opp e.opp.sign (d / lam k - 2)).right.length → ℂ → ℝ)
    (hF : Measurable fun p : DrivingHist _ _ × ℂ => F p.1 p.2)
    (harg : Measurable fun p : DrivingHist _ _ × ℂ => arg p.1 p.2)
    {S_null : Set (Curve × Fld (hCap 2))} (hS_m : MeasurableSet S_null)
    (hS_0 : localReference k (Word.one e.opp 0 (d / lam k - 2)) S_null = 0) :
    let w_q := Word.one e.opp e.opp.sign (d / lam k - 2)
    let w_p := Word.one e.opp 0 (d / lam k - 2)
    let N := N6_3Nest.semiNest 1
    let castCap : Fld N.middle.inside → Fld (hCap 2) := fun u =>
      (show N.middle.inside = hCap 2 by change hCap (2 * 1) = hCap 2; norm_num) ▸ u
    ∀ᵐ p ∂coupled k w_q, ∀ τ : ℝ≥0, p.1.landingEnd w_q e.opp (d / lam k - 2) τ →
      ∃ K : DrivingHist w_q.left.length w_q.right.length,
        (histTime K = τ ∧ ∀ s, (histStage K).η s = p.1.η (min s τ)) ∧
        histPrefix K = p.1.segment τ ∧ histChart K = N37_3.lchart p.1.toDrive.realDriver τ ∧
        ∀ L : Launch, L.word = p.1.reword w_q τ → L.word = w_p → L.valid N →
          (Launch.mk w_p id (fun _ => 0)).matchesOn N k L →
          EqOn (F K) (localCoord L.embed) (points N.middle.inside) →
          EqOn (arg K) L.arg (points N.middle.inside) →
          (∀ z ∈ closure (onSphere N.outer.inside), value z ∈ Hbar ∧
            Tendsto (fun u => pt (F K u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
          (L.segment N (p.1.liftedFuture τ), castCap (L.localField N k (p.1.active k p.2 τ))) ∉ S_null := by
  intro w_q w_p N castCap
  have hm : -2 < d / lam k - 2 := by linarith [div_pos hd (N4_3.lam_pos hk.1)]
  have hwq_ord : w_q.ordered := word_one_shifted_ordered e.opp _
  have hN_val : N.valid := N6_3Nest.semiNest_valid one_pos
  have hcast_eq : N.middle.inside = hCap 2 := by change hCap (2 * 1) = hCap 2; norm_num
  have hcast_m : Measurable castCap := measurable_cast_fld hcast_eq
  -- 1. Build Borel receiving code `(S_c, E_c)` for `(F, arg)` on `N = semiNest 1`!
  obtain ⟨S_c, E_c, hSm, hEm, hEc⟩ := exists_receiving_code hN_val k hF harg
  -- 2. Set up the canonical coupling probability space `P = liftμ π` (identical to `N4_6BoundaryFamily`)!
  obtain ⟨ν, hπ⟩ := exists_canonCond (ρL := w_q.ρL) (ρR := w_q.ρR) hk.1 hwq_ord
  let πc : Measure (XCode w_q.left.length w_q.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  haveI : IsProbabilityMeasure πc := by unfold πc; infer_instance
  let P := liftμ.{0} πc
  let Ω := ULift.{0} (XCode w_q.left.length w_q.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  haveI : StandardBorelSpace Ω := standardBorel_lift _ _
  haveI : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let W (t : ℝ≥0) (p : Ω) := Wl t p.1
  let VL (i : Fin w_q.left.length) (t : ℝ≥0) (p : Ω) := cvL p.1.down i t
  let VR (j : Fin w_q.right.length) (t : ℝ≥0) (p : Ω) := cvR p.1.down j t
  let B (t : ℝ≥0) (p : Ω) := cb p.1.down t
  let ζ (p : Ω) := cζ p.1.down
  let Q := stageOfC w_q W VL VR ζ
  let h : Ω → HField := fun p => p.2
  have hC := isOptionalHullCoupling_canon hk.1 hπ
  have hX : IsMeasurableKilledDriving W VL VR ζ :=
    InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  let T (i : ℚ × ℕ) (ω : Ω) := landingStopN (Q ω) (i.1 : ℝ).toNNReal i.2
  have hs (i : ℚ × ℕ) : IsStoppingTime (drivingFiltration P hX) fun ω => (T i ω : WithTop ℝ≥0) :=
    isStoppingTime_landingStopN hk.1 hwq_ord hC hX _ _
  choose K hKm R hR using fun i => restart_identified_with_history hk.1 hwq_ord hC hX (T i) (hs i)
  -- 3. Apply `N4_6Receiving.ae_receiving_tests` to the Borel avoidance set `D`!
  let D : Set (DrivingHist w_q.left.length w_q.right.length × (Curve × HField)) :=
    {p | p.2.1.start = pt 0 ∧ p.2.1.trace ⊆ closure half ∧
      (S_c (p.1, p.2.1), castCap (E_c (p.1, p.2.2))) ∉ S_null}
  have hD_m : MeasurableSet D := by
    have hgeom : MeasurableSet {c : Curve | c.start = pt 0 ∧ c.trace ⊆ closure half} :=
      (N4_3Start.measurableSet_start (pt 0)).inter
        (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
    have hobs_m : Measurable (fun p : DrivingHist _ _ × (Curve × HField) =>
        (S_c (p.1, p.2.1), castCap (E_c (p.1, p.2.2)))) :=
      (hSm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (hcast_m.comp (hEm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
    refine (((measurable_fst.comp measurable_snd) hgeom).inter (hobs_m hS_m).compl).congr ?_
    ext q
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have hTests := ae_receiving_tests (m := fun i : ℚ × ℕ => (hs i).measurableSpace) R K hKm
    (fun _ => D) (fun _ => hD_m)
  have hA (ω : Ω) : Q ω = (canonPair w_q (ω.1.down, ω.2)).1 := by unfold Q canonPair stageOfC stageN; congr 1
  have hGen := ae_stageOfC_gen hk.1 hwq_ord hC
  have hGood := ae_good_stageOfC hk.1 hC
  have hlift : ∀ᵐ ω ∂P, ∀ τ : ℝ≥0, (Q ω).landingEnd w_q e.opp (d / lam k - 2) τ →
      ∃ K₀ : DrivingHist w_q.left.length w_q.right.length,
        (histTime K₀ = τ ∧ ∀ s, (histStage K₀).η s = (Q ω).η (min s τ)) ∧
        histPrefix K₀ = (Q ω).segment τ ∧ histChart K₀ = N37_3.lchart (Q ω).toDrive.realDriver τ ∧
        ∀ L : Launch, L.word = (Q ω).reword w_q τ → L.word = w_p → L.valid N →
          (Launch.mk w_p id (fun _ => 0)).matchesOn N k L →
          EqOn (F K₀) (localCoord L.embed) (points N.middle.inside) →
          EqOn (arg K₀) L.arg (points N.middle.inside) →
          (∀ z ∈ closure (onSphere N.outer.inside), value z ∈ Hbar ∧
            Tendsto (fun u => pt (F K₀ u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
          (L.segment N ((Q ω).liftedFuture τ), castCap (L.localField N k ((Q ω).active k (h ω) τ))) ∉ S_null := by
    filter_upwards [ae_all_iff.2 hR, hTests, hGen, hGood, hC.1.2.2.2.2] with ω hRω hTω hg hgood hp τ hτ
    have hgen := generated_of_mem hg
    obtain ⟨hτ0, hτalive, j, hj⟩ := exists_landing_stop_index hgen hτ
    have hTe : T j ω = τ := hj
    obtain ⟨hK, -, -, -, -, -, hRF, hRu, hRY⟩ := hRω j (hTe.symm ▸ hτ0) (hTe.symm ▸ hτalive)
    rw [hTe] at hRu hRY
    have hp' : IsIntegratedSLEPath k w_q.xL w_q.xR w_q.ρL w_q.ρR (fun t => W t ω)
        (fun i t => VL i t ω) (fun i t => VR i t ω) (fun t => B t ω) (ζ ω) := hp
    have hprefix := histPrefix_eq (T := T j) hgen hp' hgood (hTe.symm ▸ hτ0) (hTe.symm ▸ hτalive)
    have hchart := histChart_eq_stage (T := T j) hp' hgood (hTe.symm ▸ hτalive)
    have hstage := histStage_read (T := T j) hgen hp' hgood (hTe.symm ▸ hτalive)
    rw [← hK, hTe] at hprefix hchart hstage
    refine ⟨K j ω, hstage, hprefix, hchart, fun L hword hLwp hLval hLmatch hF' harg' hlim => ?_⟩
    obtain ⟨hSeg, hField⟩ := hEc (K j ω) L hLval hF' harg' hlim
    -- Under `paired k w_p`, `(L.segment, castCap ∘ L.localField)` has law `≪ localReference k w_p`, hence misses `S_null` a.e.!
    have hfull : ∀ᵐ z ∂paired k ((R j).u ω), (K j ω, z) ∈ D := by
      have hu_eq : (R j).u ω = L.word := hRu.trans hword.symm
      rw [hu_eq]
      have hac := launch_experiment_ac_localReference hk hm hLwp hLval hLmatch
      have h0_exp : ((L.experiment N k).map (Prod.map id castCap)) S_null = 0 := hac hS_0
      have hobs_aem : AEMeasurable (fun z : Curve × HField => (L.segment N z.1, L.localField N k z.2))
          (paired k L.word) := N4_1.experiment_aemeasurable hN_val hLval hk.1
      have hcomp_aem : AEMeasurable (fun z : Curve × HField => (L.segment N z.1, castCap (L.localField N k z.2)))
          (paired k L.word) := (measurable_id.prodMap hcast_m).aemeasurable.comp_aemeasurable hobs_aem
      have h0_pair : (paired k L.word).map (fun z : Curve × HField => (L.segment N z.1, castCap (L.localField N k z.2))) S_null = 0 := by
        unfold Launch.experiment at h0_exp
        rwa [AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap hcast_m).aemeasurable hobs_aem] at h0_exp
      have hnotS : ∀ᵐ z ∂paired k L.word, (L.segment N z.1, castCap (L.localField N k z.2)) ∉ S_null := by
        rw [ae_iff]
        have h1 : {z : Curve × HField | ¬ (L.segment N z.1, castCap (L.localField N k z.2)) ∉ S_null} =
            (fun z : Curve × HField => (L.segment N z.1, castCap (L.localField N k z.2))) ⁻¹' S_null := by
          ext z; simp
        rw [h1, ← Measure.map_apply_of_aemeasurable hcomp_aem hS_m]
        exact h0_pair
      filter_upwards [N4_1.ae_paired_geom hk.1 hLval.1.1, hnotS] with z hz hzn
      refine ⟨hz.1, hz.2, ?_⟩
      rwa [hSeg z.1 hz.1 hz.2, hField z.2]
    have hu_ord : ((R j).u ω).ordered := by rw [hRu, ← hword]; exact hLval.1.1
    obtain ⟨hc0, hct, hnotS⟩ := hTω j hRF hu_ord hfull
    rw [hSeg ((R j).Y ω).1 hc0 hct, hField ((R j).Y ω).2, hRY] at hnotS
    exact hnotS
  refine ae_coupled_of_canon hk.1 hwq_ord hπ ?_
  have hLift := hlift
  simp only [hA] at hLift
  unfold P at hLift
  rw [Exist.Param12.liftμ, Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hLift
  exact hLift

/-! ### 3. The chart and the angle of an observed record on histories -/

variable {g : GatePair} {δ_col : ℝ} {p : CorridorNestSpec g δ_col} (Ψ : Fld p.obsWin → Curve × Curve)

theorem localRec_mapK_eq_hullMap (j : LocalRecSpec p) (w : Fld p.obsWin) :
    localRec_mapK Ψ j w = hullMap (localRec_Ksafe Ψ j w) := by
  funext ζ
  by_cases hz : ζ ∈ H \ InteractingSLE.fillH (localRec_Ksafe Ψ j w)
  · have hmem : w ∈ {w' | ζ ∈ H \ InteractingSLE.fillH (localRec_Ksafe Ψ j w')} := hz
    rw [localRec_mapK, indicator_of_mem hmem, hullMap, if_pos hz]
  · have hmem : w ∉ {w' | ζ ∈ H \ InteractingSLE.fillH (localRec_Ksafe Ψ j w')} := hz
    rw [localRec_mapK, indicator_of_notMem hmem, hullMap, if_neg hz]

theorem localRec_xTip_eq_hullTip (j : LocalRecSpec p) (w : Fld p.obsWin) :
    localRec_xTip Ψ j w = hullTip (localRec_Ksafe Ψ j w)
      (rotMobiusDiskToH j.D (pythUnit j.u) (value ((Ψ w).2.run (localRec_tRec Ψ j w)))) := by
  have h := localRec_mapK_eq_hullMap Ψ j w
  unfold localRec_xTip hullTip
  rw [h]

theorem localRec_ζInv_eq_hullInv (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) :
    localRec_ζInv Ψ j w z =
      hullInv (localRec_Ksafe Ψ j w) (localRec_xTip Ψ j w) (j.q_scale : ℂ) z := by
  have h := localRec_mapK_eq_hullMap Ψ j w
  unfold localRec_ζInv hullInv
  rw [h]

theorem continuous_histStage_eta {nL nR : ℕ} (K : DrivingHist nL nR) : Continuous (histStage K).η :=
  StageLaw.continuous_creg _

/-- The hits of a compact set by the image of a path prefix, read over an open set `V` on which the
reading map is continuous. -/
theorem measurableSet_prefix_hits_open {Ω : Type*} [MeasurableSpace Ω] {η : Ω → ℝ≥0 → ℂ}
    {T : Ω → ℝ≥0} (hc : ∀ K, Continuous (η K)) (hη : ∀ t, Measurable fun K => η K t)
    (hT : Measurable T) {A B V : Set ℂ} (hB : IsCompact B) (hV : IsOpen V) {m g : ℂ → ℂ}
    (hm : ContinuousOn m B) (hg : ContinuousOn g V) {C : Set ℂ} (hC : IsCompact C) :
    MeasurableSet {K | (C ∩ m '' (B ∩ (A ∪ g '' (V ∩ η K '' Icc 0 (T K))))).Nonempty} := by
  have hBC : IsClosed (B ∩ m ⁻¹' C) := hm.preimage_isClosed_of_isClosed hB.isClosed hC.isClosed
  obtain ⟨F, hFc, hFV, hFu, hFm⟩ := hV.exists_iUnion_isClosed
  let E : ℕ → Set ℂ := fun n => Metric.closedBall 0 (n : ℝ) ∩ F n
  have hE : ∀ n, IsCompact (E n) := fun n => (isCompact_closedBall _ _).inter_right (hFc n)
  have hEV : ∀ n, E n ⊆ V := fun n ζ hζ => hFV n hζ.2
  have hL : ∀ n, IsCompact (E n ∩ g ⁻¹' (B ∩ m ⁻¹' C)) := fun n =>
    (hE n).of_isClosed_subset
      ((hg.mono (hEV n)).preimage_isClosed_of_isClosed (hE n).isClosed hBC) inter_subset_left
  have heq : {K | (C ∩ m '' (B ∩ (A ∪ g '' (V ∩ η K '' Icc 0 (T K))))).Nonempty} =
      {_K | (C ∩ m '' (B ∩ A)).Nonempty} ∪
        ⋃ n, {K | (η K '' Icc 0 (T K) ∩ (E n ∩ g ⁻¹' (B ∩ m ⁻¹' C))).Nonempty} := by
    ext K
    constructor
    · rintro ⟨_, hyC, z, ⟨hzB, hzA | ⟨ζ, ⟨hζV, hζ⟩, rfl⟩⟩, rfl⟩
      · exact Or.inl ⟨m z, hyC, z, ⟨hzB, hzA⟩, rfl⟩
      · obtain ⟨n₁, hn₁⟩ : ∃ n, ζ ∈ F n := by
          rw [← hFu] at hζV
          exact mem_iUnion.1 hζV
        obtain ⟨n₂, hn₂⟩ := exists_nat_gt ‖ζ‖
        refine Or.inr (mem_iUnion.2 ⟨max n₁ n₂, ζ, hζ, ⟨?_, ?_⟩, hzB, hyC⟩)
        · rw [Metric.mem_closedBall, dist_zero_right]
          exact hn₂.le.trans (by exact_mod_cast le_max_right n₁ n₂)
        · exact hFm (le_max_left n₁ n₂) hn₁
    · rintro (⟨_, hyC, z, ⟨hzB, hzA⟩, rfl⟩ | h)
      · exact ⟨m z, hyC, z, ⟨hzB, Or.inl hzA⟩, rfl⟩
      · obtain ⟨n, ζ, hζ, hζE, hζB, hζC⟩ := mem_iUnion.1 h
        exact ⟨m (g ζ), hζC, g ζ, ⟨hζB, Or.inr ⟨ζ, ⟨hEV n hζE, hζ⟩, rfl⟩⟩, rfl⟩
  rw [heq]
  exact (MeasurableSet.const _).union
    (MeasurableSet.iUnion fun n => measurableSet_path_hits hc hη hT (hL n))

/-- The image of a past history together with the observed receiver in the half-plane coordinate of a
local record. The history is read over the open set `V`. This also keeps its contacts with the part
of the receiver that is not observed. -/
def histPre (j : LocalRecSpec p) (a : Curve) (f : ℂ → ℂ) (V : Set ℂ) {nL nR : ℕ}
    (K : DrivingHist nL nR) : Set ℂ :=
  rotMobiusDiskToH j.D (pythUnit j.u) ''
    (rotCompactBase j.D (pythUnit j.u) ∩
      (value '' (a.run '' Icc 0 1) ∪ f '' (V ∩ (histStage K).η '' Icc 0 (histTime K))))

/-- The safe hull of `histPre`. -/
def histHull (j : LocalRecSpec p) (a : Curve) (f : ℂ → ℂ) (V : Set ℂ) {nL nR : ℕ}
    (K : DrivingHist nL nR) : Set ℂ :=
  safeHull (closure (histPre j a f V K))

theorem measurable_histStage_eta (nL nR : ℕ) (t : ℝ≥0) :
    Measurable fun K : DrivingHist nL nR => (histStage K).η t :=
  (PathMeasurable.measurable_eta_at t).comp (measurable_histStage nL nR)

theorem histHull_spec (nL nR : ℕ) (j : LocalRecSpec p) (a : Curve) {f : ℂ → ℂ} {V : Set ℂ}
    (hV : IsOpen V) (hf : ContinuousOn f V) :
    Restart.IsDyadicHitMeasurable (fun K : DrivingHist nL nR => histHull j a f V K) ∧
      (∀ K : DrivingHist nL nR, IsCompact (histHull j a f V K)) ∧
      ∀ K : DrivingHist nL nR, IsPreconnected (histHull j a f V K ∪ Restart.lowerHalf) := by
  have hmob_c := continuousOn_rotMobiusDiskToH j.hDv (norm_pythUnit j.u)
    (rotPole_notMem_rotCompactBase j.hDv (pythUnit j.u))
  have hbase := isCompact_rotCompactBase j.D (pythUnit j.u)
  have hcl_d : Restart.IsDyadicHitMeasurable fun K : DrivingHist nL nR => closure (histPre j a f V K) :=
    isDyadicHitMeasurable_closure fun C hC =>
      measurableSet_prefix_hits_open (fun K => continuous_histStage_eta K)
        (measurable_histStage_eta nL nR) measurable_histTime hbase hV hmob_c hf hC
  have hcl_c : ∀ K : DrivingHist nL nR, IsCompact (closure (histPre j a f V K)) := fun K =>
    (hbase.image_of_continuousOn hmob_c).closure_of_subset (image_mono inter_subset_left)
  exact ⟨isDyadicHitMeasurable_safeHull hcl_d hcl_c, fun K => safeHull_isCompact (hcl_c K),
    fun K => safeHull_preconnected _⟩

/-- When the history produces the observed prefix and tip, the inverse of its hull map is the inverse
of the observed record. -/
theorem hullInv_histHull_eq {nL nR : ℕ} (j : LocalRecSpec p) (a : Curve) (f : ℂ → ℂ) (V : Set ℂ)
    (K : DrivingHist nL nR) (w : Fld p.obsWin) {t : ℂ}
    (hpre : localRec_Kpre Ψ j w = histPre j a f V K)
    (htip : value ((Ψ w).2.run (localRec_tRec Ψ j w)) = t) (z : ℂ) :
    hullInv (histHull j a f V K)
      (hullTip (histHull j a f V K) (rotMobiusDiskToH j.D (pythUnit j.u) t)) (j.q_scale : ℂ) z =
      localRec_ζInv Ψ j w z := by
  have hKh : histHull j a f V K = localRec_Ksafe Ψ j w := by
    show safeHull (closure (histPre j a f V K)) = safeHull (localRec_Kpre Ψ j w)
    rw [← hpre, (localRec_Kpre_isCompact Ψ j w).isClosed.closure_eq]
  rw [localRec_ζInv_eq_hullInv, localRec_xTip_eq_hullTip, hKh, htip]

/-- A chart with the coordinate values of a launch near the origin has the boundary limits of the launch. -/
theorem chart_boundary_limit {E : SphereMap} {F : ℂ → ℂ}
    (hfin : ∀ z ∈ closure (onSphere (N6_3Nest.semiNest 1).outer.inside), E z ≠ pole)
    (hE4 : DifferentiableOn ℂ (localCoord E) (Metric.ball 0 4))
    (hF4 : EqOn F (localCoord E) (halfDisk 4)) :
    ∀ z ∈ closure (onSphere (N6_3Nest.semiNest 1).outer.inside), value z ∈ Hbar ∧
      Tendsto (fun u => pt (F u)) (𝓝[H] (value z)) (𝓝 (E z)) := by
  intro z hz
  have hU3 : onSphere (N6_3Nest.semiNest 1).outer.inside = pt '' halfDisk 3 := by
    show onSphere (hCap (3 * 1)) = _
    rw [mul_one, N6_3Nest.onSphere_hCap]
  have hcpt : IsCompact (closure (halfDisk 3)) :=
    (Metric.isBounded_ball.subset (fun u (hu : u ∈ halfDisk 3) => hu.2)).isCompact_closure
  have hcl3 : closure (onSphere (N6_3Nest.semiNest 1).outer.inside) ⊆ pt '' closure (halfDisk 3) := by
    rw [hU3]
    exact closure_minimal (image_mono subset_closure) (hcpt.image OnePoint.continuous_coe).isClosed
  obtain ⟨w₀, hw₀, rfl⟩ := hcl3 hz
  have hw₀_bar : w₀ ∈ Hbar := closure_minimal (fun u hu => QuantumZipper.H_subset_Hbar hu.1)
    QuantumZipper.isClosed_Hbar hw₀
  have hw₀_4 : w₀ ∈ Metric.ball (0 : ℂ) 4 :=
    Metric.closedBall_subset_ball (by norm_num)
      (closure_minimal (fun u hu => Metric.ball_subset_closedBall hu.2) Metric.isClosed_closedBall hw₀)
  have hlim : Tendsto (fun u => pt (localCoord E u)) (𝓝[H] w₀) (𝓝 (E (pt w₀))) := by
    have hc4 : ContinuousAt (fun u => pt (localCoord E u)) w₀ :=
      OnePoint.continuous_coe.continuousAt.comp
        (hE4.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hw₀_4))
    have hpt : pt (localCoord E w₀) = E (pt w₀) := N74_1Full.pt_value (hfin _ hz)
    rw [← hpt]
    exact hc4.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨hw₀_bar, hlim.congr' ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hw₀_4), self_mem_nhdsWithin] with u hu4 huH
  exact congrArg pt (hF4 ⟨huH, hu4⟩).symm

theorem halfDisk_two_subset_four : halfDisk 2 ⊆ halfDisk 4 := fun _ hz =>
  ⟨hz.1, Metric.ball_subset_ball (by norm_num) hz.2⟩

/-- The derivative argument of a chart that agrees with the coordinate of a launch on `halfDisk 4`. -/
theorem chart_arg_eq {E : SphereMap} {F : ℂ → ℂ} {θ : ℂ → ℝ}
    (hE4 : DifferentiableOn ℂ (localCoord E) (Metric.ball 0 4))
    (hF4 : EqOn (gridLim F) (localCoord E) (halfDisk 4))
    (hθ : ∀ z ∈ halfDisk 2, θ z = vertDerivArgLift (deriv (localCoord E)) z) :
    EqOn (vertDerivArgLift (gridDeriv (gridLim F))) θ (halfDisk 2) := by
  have hD4 : EqOn (gridDeriv (gridLim F)) (deriv (localCoord E)) (halfDisk 4) :=
    gridDeriv_eqOn (N26_2.isOpen_halfDisk 4) hF4 (hE4.mono fun z hz => hz.2)
  intro z hz
  rw [hθ z hz]
  exact vertDerivArgLift_congr hz.1 fun y hy =>
    hD4 (halfDisk_two_subset_four (vertical_mem_halfDisk hz hy))

/-- The inverse coordinate of a local record computed from a history. -/
def histPull (j : LocalRecSpec p) (a : Curve) (f₀Inv Φ_qInv : ℂ → ℂ) (V : Set ℂ) {nL nR : ℕ}
    (K : DrivingHist nL nR) (z : ℂ) : ℂ :=
  rotMobiusHToDisk j.D (pythUnit j.u)
    (hullInv (histHull j a (f₀Inv ∘ Φ_qInv) V K)
      (hullTip (histHull j a (f₀Inv ∘ Φ_qInv) V K)
        (rotMobiusDiskToH j.D (pythUnit j.u) (f₀Inv (Φ_qInv ((histStage K).η (histTime K))))))
      (j.q_scale : ℂ) z)

theorem measurable_histStage_uncurry (nL nR : ℕ) :
    Measurable (Function.uncurry fun (t : ℝ≥0) (K : DrivingHist nL nR) => (histStage K).η t) :=
  measurable_uncurry_of_continuous_of_measurable
    (u := fun (t : ℝ≥0) (K : DrivingHist nL nR) => (histStage K).η t)
    (fun K => continuous_histStage_eta K) (fun t => measurable_histStage_eta nL nR t)

theorem measurable_read_at {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {F : ℝ≥0 → X → E} (hF : Measurable (Function.uncurry F)) {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => F (T x) x :=
  hF.comp (hT.prodMk measurable_id)

theorem measurable_histStage_tip (nL nR : ℕ) :
    Measurable fun K : DrivingHist nL nR => (histStage K).η (histTime K) := by
  exact measurable_read_at (F := fun (t : ℝ≥0) (K : DrivingHist nL nR) => (histStage K).η t)
    (measurable_histStage_uncurry nL nR) measurable_histTime

theorem measurable_histTip_point {nL nR : ℕ} {f₀Inv Φ_qInv : ℂ → ℂ}
    (hΦqInv_m : Measurable Φ_qInv) (hf₀Inv_m : Measurable f₀Inv) :
    Measurable fun K : DrivingHist nL nR => f₀Inv (Φ_qInv ((histStage K).η (histTime K))) := by
  have h1 := measurable_histStage_tip nL nR
  have h2 : Measurable fun K : DrivingHist nL nR => Φ_qInv ((histStage K).η (histTime K)) :=
    hΦqInv_m.comp h1
  exact hf₀Inv_m.comp h2

theorem measurable_histPull (nL nR : ℕ) (j : LocalRecSpec p) (a : Curve) {f₀Inv Φ_qInv : ℂ → ℂ}
    {V : Set ℂ} (hV : IsOpen V)
    (hΦqInv_m : Measurable Φ_qInv) (hf₀Inv_m : Measurable f₀Inv)
    (hΦf_cont : ContinuousOn (f₀Inv ∘ Φ_qInv) V) (z : ℂ) :
    Measurable fun K : DrivingHist nL nR => histPull j a f₀Inv Φ_qInv V K z := by
  obtain ⟨hKh_d, hKh_c, hKh_p⟩ := histHull_spec nL nR j a hV hΦf_cont
  have hmob_m : Measurable (rotMobiusDiskToH j.D (pythUnit j.u)) := by
    unfold rotMobiusDiskToH mobiusDiskToH rotToNorth
    fun_prop
  have hmobInv_m : Measurable (rotMobiusHToDisk j.D (pythUnit j.u)) := by
    unfold rotMobiusHToDisk rotFromNorth mobiusHToDisk
    fun_prop
  have hxT_m := measurable_hullTip hKh_d hKh_c hKh_p
    (hmob_m.comp (measurable_histTip_point (nL := nL) (nR := nR) hΦqInv_m hf₀Inv_m))
  exact hmobInv_m.comp (measurable_hullInv hKh_d hKh_c hKh_p hxT_m (j.q_scale : ℂ) z)

theorem histPull_eq {nL nR : ℕ} (j : LocalRecSpec p) (a : Curve) (f₀Inv Φ_qInv : ℂ → ℂ) (V : Set ℂ)
    (K : DrivingHist nL nR) (w : Fld p.obsWin)
    (hpre : localRec_Kpre Ψ j w = histPre j a (f₀Inv ∘ Φ_qInv) V K)
    (htip : value ((Ψ w).2.run (localRec_tRec Ψ j w)) = f₀Inv (Φ_qInv ((histStage K).η (histTime K))))
    (z : ℂ) : histPull j a f₀Inv Φ_qInv V K z = localRec_F Ψ j w z :=
  congrArg (rotMobiusHToDisk j.D (pythUnit j.u))
    (hullInv_histHull_eq Ψ j a (f₀Inv ∘ Φ_qInv) V K w hpre htip z)

/-- A measurable family that agrees with the coordinate of a launch on the half disk of radius four gives
jointly measurable chart and angle data with the values and the boundary limits of the launch. -/
theorem exists_grid_chart {Ω : Type*} [MeasurableSpace Ω] {F₀ : Ω → ℂ → ℂ}
    (hF₀_m : ∀ z, Measurable fun K => F₀ K z) :
    ∃ (F_hist : Ω → ℂ → ℂ) (arg_hist : Ω → ℂ → ℝ),
      Measurable (fun q : Ω × ℂ => F_hist q.1 q.2) ∧
      Measurable (fun q : Ω × ℂ => arg_hist q.1 q.2) ∧
      ∀ (K : Ω) (L_tr : Launch), L_tr.valid (N6_3Nest.semiNest 1) →
        DifferentiableOn ℂ (localCoord L_tr.embed) (Metric.ball 0 4) →
        EqOn (F₀ K) (localCoord L_tr.embed) (halfDisk 4) →
        (∀ z ∈ halfDisk 2, L_tr.arg z = vertDerivArgLift (deriv (localCoord L_tr.embed)) z) →
        EqOn (F_hist K) (localCoord L_tr.embed) (points (N6_3Nest.semiNest 1).middle.inside) ∧
        EqOn (arg_hist K) L_tr.arg (points (N6_3Nest.semiNest 1).middle.inside) ∧
        (∀ z ∈ closure (onSphere (N6_3Nest.semiNest 1).outer.inside), value z ∈ Hbar ∧
          Tendsto (fun u => pt (F_hist K u)) (𝓝[H] (value z)) (𝓝 (L_tr.embed z))) := by
  have hF_m : Measurable fun q : Ω × ℂ => gridLim (F₀ q.1) q.2 := measurable_gridLim hF₀_m
  have hD_m : Measurable fun q : Ω × ℂ => gridDeriv (gridLim (F₀ q.1)) q.2 :=
    measurable_gridDeriv (F := fun K => gridLim (F₀ K)) hF_m
  refine ⟨fun K => gridLim (F₀ K), fun K => vertDerivArgLift (gridDeriv (gridLim (F₀ K))), hF_m,
    measurable_vertDerivArgLift (D := fun K => gridDeriv (gridLim (F₀ K))) hD_m, ?_⟩
  intro K L_tr hLval hL4 hF0 hLarg
  have hF4 : EqOn (gridLim (F₀ K)) (localCoord L_tr.embed) (halfDisk 4) :=
    gridLim_eqOn (N26_2.isOpen_halfDisk 4) hF0 (hL4.continuousOn.mono fun z hz => hz.2)
  have hmid : ∀ z ∈ points (N6_3Nest.semiNest 1).middle.inside, z ∈ halfDisk 2 := fun z hz => by
    have h1 : z ∈ points (hCap (2 * 1)) := hz
    rw [mul_one] at h1
    exact mem_points_hCap.1 h1
  exact ⟨fun z hz => hF4 (halfDisk_two_subset_four (hmid z hz)),
    fun z hz => chart_arg_eq hL4 hF4 hLarg (hmid z hz),
    chart_boundary_limit (fun z hz hp => hLval.2.2.2.2.2.1 ⟨z, hz, hp⟩) hL4 hF4⟩

/-- With the maps of the past and the observed receiver fixed, the chart and the angle of an observed local
record are jointly Borel functions of the history. -/
theorem exists_hist_localRec_F_arg (nL nR : ℕ) (j : LocalRecSpec p)
    {Φ_q Φ_qInv f₀ f₀Inv : ℂ → ℂ}
    (hΦq_m : Measurable Φ_q) (hΦqInv_m : Measurable Φ_qInv)
    (hf₀_m : Measurable f₀) (hf₀Inv_m : Measurable f₀Inv)
    {V : Set ℂ} (hV : IsOpen V) (hΦf_cont : ContinuousOn (f₀Inv ∘ Φ_qInv) V)
    (a_fixed : Curve) :
    ∃ (F_hist : DrivingHist nL nR → ℂ → ℂ) (arg_hist : DrivingHist nL nR → ℂ → ℝ),
      Measurable (fun q : DrivingHist nL nR × ℂ => F_hist q.1 q.2) ∧
      Measurable (fun q : DrivingHist nL nR × ℂ => arg_hist q.1 q.2) ∧
      ∀ (K : DrivingHist nL nR) (Ψ : Fld p.obsWin → Curve × Curve) (w : Fld p.obsWin) (L_tr : Launch),
        localRec_Kpre Ψ j w =
          rotMobiusDiskToH j.D (pythUnit j.u) ''
            (rotCompactBase j.D (pythUnit j.u) ∩
              (value '' (a_fixed.run '' Icc 0 1) ∪
               (f₀Inv ∘ Φ_qInv) '' (V ∩ (histStage K).track (histTime K)))) →
        value ((Ψ w).2.run (localRec_tRec Ψ j w)) = f₀Inv (Φ_qInv ((histStage K).η (histTime K))) →
        L_tr.valid (N6_3Nest.semiNest 1) →
        DifferentiableOn ℂ (localCoord L_tr.embed) (Metric.ball 0 4) →
        (∀ z ∈ halfDisk 4, Φ_q (f₀ (localRec_F Ψ j w z)) ∈ (histChart K).dom ∧
          localCoord L_tr.embed z = (histChart K).1 (Φ_q (f₀ (localRec_F Ψ j w z)))) →
        (∀ z ∈ halfDisk 2, L_tr.arg z = vertDerivArgLift (deriv (localCoord L_tr.embed)) z) →
        EqOn (F_hist K) (localCoord L_tr.embed) (points (N6_3Nest.semiNest 1).middle.inside) ∧
        EqOn (arg_hist K) L_tr.arg (points (N6_3Nest.semiNest 1).middle.inside) ∧
        (∀ z ∈ closure (onSphere (N6_3Nest.semiNest 1).outer.inside), value z ∈ Hbar ∧
          Tendsto (fun u => pt (F_hist K u)) (𝓝[H] (value z)) (𝓝 (L_tr.embed z))) := by
  obtain ⟨G_fwd, hGfwd_m, hGfwd_eq, -⟩ := exists_history_forward nL nR
  obtain ⟨F_hist, arg_hist, h1, h2, h3⟩ := exists_grid_chart (Ω := DrivingHist nL nR)
    (F₀ := fun K z => G_fwd K (Φ_q (f₀ (histPull j a_fixed f₀Inv Φ_qInv V K z)))) fun z =>
      hGfwd_m.comp (measurable_id.prodMk (hΦq_m.comp (hf₀_m.comp
        (measurable_histPull nL nR j a_fixed hV hΦqInv_m hf₀Inv_m hΦf_cont z))))
  refine ⟨F_hist, arg_hist, h1, h2, fun K Ψ w L_tr hKpre htip hLval hL4 hLF hLarg => ?_⟩
  refine h3 K L_tr hLval hL4 (fun z hz => ?_) hLarg
  have h4 := histPull_eq Ψ j a_fixed f₀Inv Φ_qInv V K w hKpre htip z
  show G_fwd K (Φ_q (f₀ (histPull j a_fixed f₀Inv Φ_qInv V K z))) = localCoord L_tr.embed z
  rw [h4]
  exact (hGfwd_eq K _ (hLF z hz).1).trans (hLF z hz).2.symm

end IGBlueprint.Lib.N27_4
