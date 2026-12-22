import IGBlueprint.Lib.N7_4RandomLocality
import IGBlueprint.Lib.N62_4ReadyCarrier
import IGBlueprint.Lib.N7_4OppFactor
import IGBlueprint.Lib.N7_4DownFiber
import IGBlueprint.Lib.N7_4TwoWallOrderB
import IGBlueprint.Lib.N7_4ZipConj
import IGBlueprint.Lib.N7_4SampleStage
import IGBlueprint.Lib.N7_4PocketReader
import IGBlueprint.Lib.N42_1StrandGeometry
import IGBlueprint.Lib.N42_1OutwardCode
import IGBlueprint.Lib.N4_5CapacityRead
import IGBlueprint.Lib.N6_1Thr
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N30_1Subparts
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N14_3Strict
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N5_3FieldShift
import IGBlueprint.Lib.N6_4Bank
import IGBlueprint.Lib.N42_1UpdateExact
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N42_1StageCurve
import IGBlueprint.Lib.LiftedFuture
import IGBlueprint.Lib.N4_5E
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N6_4Tip
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1PhysicalMarks
import IGBlueprint.Lib.N42_1SurvivingMarks
import InteractingSLE.Spec.Supplement.GB7aB
import IGBlueprint.S05
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N7_4RootMarks
import IGBlueprint.Lib.N7_4SideAvoid
import IGBlueprint.Lib.N7_4PrefixTower
import IGBlueprint.Lib.N7_4OpenGeom
import IGBlueprint.Lib.N7_4OpenTwoAngle
import IGBlueprint.Lib.N7_4OpenInv
import IGBlueprint.Lib.N7_4PocketCursor
import IGBlueprint.Lib.N7_4PocketConj
import IGBlueprint.Lib.N7_4StepCoupling

/-!
# Node 7.4: The paths of matched active steps agree
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open QuantumZipper (H Hbar)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-- **Tower-disintegration step-`n` active match (`ae_match_step_of_tower_disintegrate`)**:
applies `ae_of_tower_disintegrate` on `μ_r := (restrictedPaired p k).restrict S_rdy` with
`Z_enc = encodeAmbHist n`, `X_enc = (Prod.fst, encodePocHist n)` (using `opening_two_angle_trace_sub`
with `sd = s` at `n = 0`, `opening_prefix_match_at_zero_inv` at `n ≥ 1`, `pocket_prefix_continue (sd := s)`,
`ae_ambGoodStep`, `finite_life_endpoint_on_side`, and `ae_trace_ne_bad_and_marks`) to prove that
`E_match` (`U_A (n + 1) = U_P (n + 1).map q_M.chart`) holds `μ_r`-a.s.! -/
theorem ae_match_step_of_tower_disintegrate {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (hsamp : Sampler sampleStage) {R_inp_s : Curve × HField → HField} (hRm : Measurable R_inp_s)
    (hReq : ∀ M h, M.Simple → halfChord M → Disjoint M.realTrace s.ray →
      R_inp_s (M, h) = (incident M s.sign).inPocket k h)
    {n : ℕ}
    [IsFiniteMeasure (paired k (p.actual k))] [IsFiniteMeasure (restrictedPaired p k)]
    (hμ_prob : IsProbabilityMeasure (restrictedPaired p k))
    (hμ_ac : restrictedPaired p k ≪ paired k (p.actual k))
    (hAmb_term_μ : ∀ᵐ z ∂restrictedPaired p k,
      (∀ m : ℕ,
        (ambCodeN p k s m z.2).1.2.2.1 = (ambCursor p k s z.2 m).done ∧
        (ambCodeN p k s m z.2).1.2.1 = (ambCursor p k s z.2 m).w ∧
        (ambCodeN p k s m z.2).2 = (ambCursor p k s z.2 m).h ∧
        (ambCodeN p k s m z.2).1.2.2.2 = (ambCursor p k s z.2 m).past ∧
        (ambCursor p k s z.2 m).w.ordered ∧
        (∀ r : ℝ, 0 ≤ r → avoid k ≤ (ambCursor p k s z.2 m).w.cum s.opp r) ∧
        ((ambCursor p k s z.2 m).done = false →
          cardSitesSide (ambCursor p k s z.2 m).w s + m ≤ (p.wall s).steps.length) ∧
        ContinuousOn (ambCursor p k s z.2 m).chart (closure half) ∧
        MapsTo (ambCursor p k s z.2 m).chart (closure half) (closure half) ∧
        (∀ ζ : N42_1ChartRead.K, (ambCodeN p k s m z.2).1.1 ζ = (ambCursor p k s z.2 m).chart ζ) ∧
        ((ambCursor p k s z.2 m).done = false →
          (ambCursor p k s z.2 m).past.finish = (ambCursor p k s z.2 m).chart (pt 0)) ∧
        ((ambCursor p k s z.2 m).done = false → (ambCursor p k s z.2 m).w.ready →
          let a := sampleStage (k, (ambCursor p k s z.2 m).w, (ambCursor p k s z.2 m).h)
          a ∈ N4_6Gen.Gen ∧ a ∈ N2_8Transfer.G8 ∧ 0 < a.life ∧
          Disjoint a.path.realTrace s.opp.ray ∧
          (a.life ≠ ⊤ →
            let T := a.life.toNNReal
            let w := (ambCursor p k s z.2 m).w
            ¬ (a.reword w T).ready ∧
            (∀ i : Fin w.left.length,
              a.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
                (fun r => -a.toDrive.realDriver r) (-w.xL i) T) ∧
            (∀ j : Fin w.right.length,
              a.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
                a.toDrive.realDriver (w.xR j) T)))) ∧
      (ambCursor p k s z.2 (ambTermBound p s)).done = true ∧
      ambArc p k s z.2 = ambArcCode p k s z.2)
    (hPoc_term : ∀ᵐ z ∂restrictedPaired p k,
      let q_M := incident z.1 s.sign
      let u_M := (p.wall s).inSide q_M
      let c_P : ℕ → Cursor := fun m => (fun c : Cursor => c.step k s)^[m] (Cursor.beginPass k s u_M (shift (R_inp_s z) (-s.sign * (2 * lp k))))
      z.1.Simple ∧ halfChord z.1 ∧ Disjoint z.1.realTrace s.ray ∧ u_M.valid ∧
      (∀ m : ℕ,
        (pocCodeN k p s R_inp_s m z).1.2.2.1 = (c_P m).done ∧
        (pocCodeN k p s R_inp_s m z).1.2.1 = (c_P m).w ∧
        (pocCodeN k p s R_inp_s m z).2 = (c_P m).h ∧
        (pocCodeN k p s R_inp_s m z).1.2.2.2 = (c_P m).past ∧
        (c_P m).w.ordered ∧
        (∀ r : ℝ, 0 ≤ r → avoid k ≤ (c_P m).w.cum s.opp r) ∧
        ((c_P m).done = false → cardSitesSide (c_P m).w s + m ≤ (p.wall s).steps.length) ∧
        ContinuousOn (c_P m).chart (closure half) ∧
        MapsTo (c_P m).chart (closure half) (closure half) ∧
        (∀ ζ : N42_1ChartRead.K, (pocCodeN k p s R_inp_s m z).1.1 ζ = (c_P m).chart ζ) ∧
        ((c_P m).done = false → (c_P m).past.finish = (c_P m).chart (pt 0)) ∧
        ((c_P m).done = false → (c_P m).w.ready →
          let b := sampleStage (k, (c_P m).w, (c_P m).h)
          b ∈ N4_6Gen.Gen ∧ b ∈ N2_8Transfer.G8 ∧ 0 < b.life ∧
          Disjoint b.path.realTrace s.opp.ray ∧
          (b.life ≠ ⊤ →
            let T := b.life.toNNReal
            let w := (c_P m).w
            ¬ (b.reword w T).ready ∧
            (∀ i : Fin w.left.length,
              b.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
                (fun r => -b.toDrive.realDriver r) (-w.xL i) T) ∧
            (∀ j : Fin w.right.length,
              b.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
                b.toDrive.realDriver (w.xR j) T)))) ∧
      (c_P (ambTermBound p s)).done = true ∧
      (pocCodeN k p s R_inp_s (ambTermBound p s) z).1.2.2.2 =
        upArcCode k s (inSideCode s (p.wall s, z.1), shift (R_inp_s z) (-s.sign * (2 * lp k))))
    (hcp_n : ∀ᵐ z ∂restrictedPaired p k,
      StepPocketCoupling k s z.1 n (ambCursor p k s z.2 n)
        ((fun c : Cursor => c.step k s)^[n] (Cursor.beginPass k s ((p.wall s).inSide (incident z.1 s.sign))
          (shift (R_inp_s z) (-s.sign * (2 * lp k))))))
    {Φ_n : Curve × (Fin (n + 1) → CursorCodeSB) → (Fin (n + 1) → CursorCodeSB)}
    (hΦn_m : Measurable Φ_n)
    (hdet_r : (fun z : Curve × HField => fun i => encodeCursorCode (ambHistCode p k s n z.2 i)) =ᵐ[
      (restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready})]
      Φ_n ∘ (fun z : Curve × HField => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i))))
    (hmapZ_ac : ((restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready})).map
        (fun z : Curve × HField => fun i => encodeCursorCode (ambHistCode p k s n z.2 i)) ≪
      ((paired k (p.actual k)).restrict {z | (ambCodeN p k s n z.2).1.2.2.1 = false}).map
        (fun z : Curve × HField => fun i => encodeCursorCode (ambHistCode p k s n z.2 i)))
    (hκZ_ac : ∀ᵐ z_c ∂((restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready})).map
        (fun z : Curve × HField => fun i => encodeCursorCode (ambHistCode p k s n z.2 i)),
      ((((restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready})).map
          (fun ω => ((fun i => encodeCursorCode (ambHistCode p k s n ω.2 i)), ω))).condKernel z_c) ≪
      ((((paired k (p.actual k)).restrict {z | (ambCodeN p k s n z.2).1.2.2.1 = false}).map
          (fun ω => ((fun i => encodeCursorCode (ambHistCode p k s n ω.2 i)), ω))).condKernel z_c))
    (hκZ_law_ν : ∀ᵐ z_c ∂((paired k (p.actual k)).restrict {z | (ambCodeN p k s n z.2).1.2.2.1 = false}).map
        (fun z : Curve × HField => fun i => encodeCursorCode (ambHistCode p k s n z.2 i)),
      (((((paired k (p.actual k)).restrict {z | (ambCodeN p k s n z.2).1.2.2.1 = false}).map
          (fun ω => ((fun i => encodeCursorCode (ambHistCode p k s n ω.2 i)), ω))).condKernel z_c).map
          (fun ω => (ambCodeN p k s n ω.2).2)) =
        (decodeCursorCode (z_c (Fin.last n))).2.1.field k)
    (hκX_ac_poc : ∀ᵐ x_c ∂((restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready})).map
        (fun z : Curve × HField => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i))),
      ((((restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready})).map
          (fun ω => ((ω.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n ω i)), ω))).condKernel x_c) ≪
      ((((restrictedPaired p k).restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}).map
          (fun ω => ((ω.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n ω i)), ω))).condKernel x_c))
    (hκX_law_poc : ∀ᵐ x_c ∂((restrictedPaired p k).restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}).map
        (fun z : Curve × HField => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i))),
      (((((restrictedPaired p k).restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}).map
          (fun ω => ((ω.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n ω i)), ω))).condKernel x_c).map
          (fun ω => (pocCodeN k p s R_inp_s n ω).2)) =
        (decodeCursorCode (x_c.2 (Fin.last n))).2.1.field k)
    (h41 : N4_6.Launch41 k)
    (G_int : N4_6ReceiverSample.ReferenceGraphs)
    (hGint_m : ∀ c, Measurable (G_int c))
    (hGint : ∀ (c : N4_6ReceiverIndex.FlaredIndex × ℤ) (L : Launch),
      L.valid (N4_6ReceiverIndex.nest c.1) →
      (N4_6TurnGraph.turnLaunch (Word.one s 0 0) c.2).matchesOn (N4_6ReceiverIndex.nest c.1) k L →
      ∀ᵐ z ∂paired k L.word, G_int c (L.localField (N4_6ReceiverIndex.nest c.1) k z.2) =
        L.segment (N4_6ReceiverIndex.nest c.1) z.1) :
    ∀ᵐ z ∂(restrictedPaired p k).restrict ({z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready}),
      (ambCodeN p k s (n + 1) z.2).1.2.2.2 =
        N42_1RecordOperations.mapCurve (wallChart s z.1) (pocCodeN k p s R_inp_s (n + 1) z).1.2.2.2 := by
  haveI : IsProbabilityMeasure (restrictedPaired p k) := hμ_prob
  set S_rdy : Set (Curve × HField) :=
    {z | (ambCodeN p k s n z.2).1.2.2.1 = false} ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready}
  set μ_r := (restrictedPaired p k).restrict S_rdy
  let Z_enc : Curve × HField → (Fin (n + 1) → CursorCodeSB) :=
    fun z i => encodeCursorCode (ambHistCode p k s n z.2 i)
  let X_enc : Curve × HField → Curve × (Fin (n + 1) → CursorCodeSB) :=
    fun z => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i))
  have hZm : Measurable Z_enc :=
    measurable_pi_lambda fun i => measurable_encodeCursorCode.comp
      ((measurable_pi_apply i).comp ((measurable_ambHistCode p s hsamp n).comp measurable_snd))
  have hXm : Measurable X_enc :=
    measurable_fst.prodMk (measurable_pi_lambda fun i => measurable_encodeCursorCode.comp
      ((measurable_pi_apply i).comp (measurable_pocHistCode p s hsamp hRm n)))
  let E_match : Set (Curve × HField) :=
    {z | (ambCodeN p k s (n + 1) z.2).1.2.2.2 =
      N42_1RecordOperations.mapCurve (wallChart s z.1) (pocCodeN k p s R_inp_s (n + 1) z).1.2.2.2}
  have hEmatch_m : MeasurableSet E_match :=
    measurableSet_eq_fun (measurable_fst.snd.snd.snd.comp ((measurable_ambCodeN p s hsamp (n + 1)).comp measurable_snd))
      (N42_1RecordOperations.measurable_mapCurve.comp
        (((N3_2.measurable_wallChart s).comp measurable_fst).prodMk
          (measurable_fst.snd.snd.snd.comp (measurable_pocCodeN p s hsamp hRm (n + 1)))))
  -- Apply `ae_of_tower_disintegrate` on `(μ_r, Z_enc, X_enc)`!
  haveI : IsFiniteMeasure μ_r := by dsimp only [μ_r]; infer_instance
  suffices h : ∃ (B_Z : (Fin (n + 1) → CursorCodeSB) → Set (Curve × HField))
      (B_X : Curve × (Fin (n + 1) → CursorCodeSB) → Set (Curve × HField)),
      (∀ᵐ z_c ∂μ_r.map Z_enc, ∀ᵐ ω ∂(μ_r.map (fun ω => (Z_enc ω, ω))).condKernel z_c, ω ∈ B_Z z_c) ∧
      (∀ᵐ x_c ∂μ_r.map X_enc, ∀ᵐ ω ∂(μ_r.map (fun ω => (X_enc ω, ω))).condKernel x_c, ω ∈ B_X x_c) ∧
      (∀ᵐ ω ∂μ_r, ω ∈ B_Z (Z_enc ω) → ω ∈ B_X (X_enc ω) → ω ∈ E_match) by
    obtain ⟨B_Z, B_X, h1, h2, h3⟩ := h
    exact ae_of_tower_disintegrate_ae (μ := μ_r) hXm hZm hΦn_m hdet_r hEmatch_m
      (P_Z := fun z ω => ω ∈ B_Z z) (P_X := fun x ω => ω ∈ B_X x) h1 h2 h3
  -- Build fiberwise `B_Z z_c` (for fixed `w_A`) and `B_X x_c` (for fixed `(M, w_P)`):
  -- For EVERY fixed `z_c` with `w_A := (decodeCursorCode (z_c (Fin.last n))).2.1` ready:
  -- choose fixed `G_real_A`, `D_poly_A`, `R_poly_A`, `D_real_A`, `R_real_A`, and `G_id_A` (for `n ≥ 1`) or `G_1, G_2, G₀, GoodR` (for `n = 0`)!
  -- First note `hmapX_ac : μ_r.map X_enc ≪ ((restrictedPaired p k).restrict S_nP).map X_enc`!
  have hSnA_m : MeasurableSet {z : Curve × HField | (ambCodeN p k s n z.2).1.2.2.1 = false} :=
    (measurable_fst.snd.snd.fst.comp ((measurable_ambCodeN p s hsamp n).comp measurable_snd)) (MeasurableSet.singleton false)
  have hSnP_m : MeasurableSet {z : Curve × HField | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false} :=
    (measurable_fst.snd.snd.fst.comp (measurable_pocCodeN p s hsamp hRm n)) (MeasurableSet.singleton false)
  have hSn_ae : ({z : Curve × HField | (ambCodeN p k s n z.2).1.2.2.1 = false} : Set _) =ᵐ[restrictedPaired p k]
      {z : Curve × HField | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false} := by
    filter_upwards [hcp_n, hAmb_term_μ, hPoc_term] with z hcp ⟨hAinv, _⟩ ⟨_, _, _, _, hPinv, _⟩
    exact propext (by rw [(hAinv n).1, (hPinv n).1, hcp.done_eq])
  have hmapX_ac : μ_r.map X_enc ≪ ((restrictedPaired p k).restrict {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}).map X_enc := by
    have h1 : μ_r ≪ (restrictedPaired p k).restrict {z | (ambCodeN p k s n z.2).1.2.2.1 = false} :=
      Measure.absolutelyContinuous_of_le (Measure.restrict_mono inter_subset_left le_rfl)
    rw [Measure.restrict_congr_set hSn_ae] at h1
    exact h1.map hXm
  -- Push all `μ_r`-a.e. global invariants into `κ_Z z_c` and `κ_X x_c`!
  let κ_Z := (μ_r.map (fun ω => (Z_enc ω, ω))).condKernel
  let κ_X := (μ_r.map (fun ω => (X_enc ω, ω))).condKernel
  have hpush_Z : ∀ {E : Set (Curve × HField)}, (∀ᵐ ω ∂μ_r, ω ∈ E) → ∀ᵐ z_c ∂μ_r.map Z_enc, ∀ᵐ ω ∂κ_Z z_c, ω ∈ E := by
    intro E hE
    have h1 : ∀ᵐ p' ∂μ_r.map (fun ω => (Z_enc ω, ω)), p'.2 ∈ E :=
      ae_map_of_ae (hZm.prodMk measurable_id) hE
    rw [← (μ_r.map (fun ω => (Z_enc ω, ω))).disintegrate κ_Z] at h1
    have hfst : (μ_r.map (fun ω => (Z_enc ω, ω))).fst = μ_r.map Z_enc := by
      rw [Measure.fst, Measure.map_map measurable_fst (show Measurable (fun ω : Curve × HField => (Z_enc ω, ω)) from hZm.prodMk measurable_id)]; rfl
    exact hfst ▸ Measure.ae_ae_of_ae_compProd h1
  have hpush_X : ∀ {E : Set (Curve × HField)}, (∀ᵐ ω ∂μ_r, ω ∈ E) → ∀ᵐ x_c ∂μ_r.map X_enc, ∀ᵐ ω ∂κ_X x_c, ω ∈ E := by
    intro E hE
    have h1 : ∀ᵐ p' ∂μ_r.map (fun ω => (X_enc ω, ω)), p'.2 ∈ E :=
      ae_map_of_ae (hXm.prodMk measurable_id) hE
    rw [← (μ_r.map (fun ω => (X_enc ω, ω))).disintegrate κ_X] at h1
    have hfst : (μ_r.map (fun ω => (X_enc ω, ω))).fst = μ_r.map X_enc := by
      rw [Measure.fst, Measure.map_map measurable_fst (show Measurable (fun ω : Curve × HField => (X_enc ω, ω)) from hXm.prodMk measurable_id)]; rfl
    exact hfst ▸ Measure.ae_ae_of_ae_compProd h1
  -- On `μ_r`, `Z_enc ω = z_c` (`κ_Z z_c`-a.s.), `X_enc ω = x_c` (`κ_X x_c`-a.s.), AND `ω ∈ S_rdy` (`μ_r`-a.s.)!
  have hS_rdy_ae : ∀ᵐ ω ∂μ_r, ω ∈ S_rdy := ae_restrict_mem (hSnA_m.inter (N62_4.measurableSet_ready_word.preimage
    (measurable_fst.snd.fst.comp ((measurable_ambCodeN p s hsamp n).comp measurable_snd))))
  have hZ_eq_fib : ∀ᵐ z_c ∂μ_r.map Z_enc, ∀ᵐ ω ∂κ_Z z_c, Z_enc ω = z_c := by
    have h1 : ∀ᵐ p' ∂μ_r.map (fun ω => (Z_enc ω, ω)), Z_enc p'.2 = p'.1 :=
      ae_map_of_ae (hZm.prodMk measurable_id) (Eventually.of_forall fun _ => rfl)
    rw [← (μ_r.map (fun ω => (Z_enc ω, ω))).disintegrate κ_Z] at h1
    have hfst : (μ_r.map (fun ω => (Z_enc ω, ω))).fst = μ_r.map Z_enc := by
      rw [Measure.fst, Measure.map_map measurable_fst (show Measurable (fun ω : Curve × HField => (Z_enc ω, ω)) from hZm.prodMk measurable_id)]; rfl
    exact hfst ▸ Measure.ae_ae_of_ae_compProd h1
  have hX_eq_fib : ∀ᵐ x_c ∂μ_r.map X_enc, ∀ᵐ ω ∂κ_X x_c, X_enc ω = x_c := by
    have h1 : ∀ᵐ p' ∂μ_r.map (fun ω => (X_enc ω, ω)), X_enc p'.2 = p'.1 :=
      ae_map_of_ae (hXm.prodMk measurable_id) (Eventually.of_forall fun _ => rfl)
    rw [← (μ_r.map (fun ω => (X_enc ω, ω))).disintegrate κ_X] at h1
    have hfst : (μ_r.map (fun ω => (X_enc ω, ω))).fst = μ_r.map X_enc := by
      rw [Measure.fst, Measure.map_map measurable_fst (show Measurable (fun ω : Curve × HField => (X_enc ω, ω)) from hXm.prodMk measurable_id)]; rfl
    exact hfst ▸ Measure.ae_ae_of_ae_compProd h1
  -- Case split on `n = 0` (`opening_two_angle_trace_sub`, `sd = s`) vs `n = m + 1` (`opening_prefix_match_at_zero_inv`)!
  cases n with
  | zero =>
    -- At `n = 0`, `w_A = ambientWord p k s` is CONSTANT, and `S_rdy` is nonempty ONLY when `0 < (p.wall s).bottom`!
    by_cases hbot : (p.wall s).bottom ≤ 0
    · -- `¬ (ambientWord p k s).ready`, so `S_rdy = ∅` and `μ_r = 0`!
      have hnr0 : ¬ (ambientWord p k s).ready := by rw [ambientWord_ready_iff hk hp hend hreq]; linarith
      have hemp : S_rdy = ∅ := by
        ext z; simp only [S_rdy, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        intro _; exact hnr0
      have hμ0 : μ_r = 0 := by simp [μ_r, hemp]
      refine ⟨fun _ => univ, fun _ => univ, by simp [hμ0], by simp [hμ0], by simp [hμ0]⟩
    · push_neg at hbot
      have hwA_rdy : (ambientWord p k s).ready := (ambientWord_ready_iff hk hp hend hreq).2 hbot
      have hw0_rdy : (p.actual k).ready :=
        N61_1.ready_of (Profile.wordFor_ordered hp k id) fun d => Profile.actual_cum_zero_gt_neg_two hk hp hend d
      -- Build the two-angle opening graphs `G_1, G_2, G₀, GoodR` for `sd = s` (`w_A_open = p.actual k`, `w_B_open = ambientWord p k s`)!
      have hmk_fin : (((p.actual k).marks ∪ (ambientWord p k s).marks) \ {0}).Finite :=
        ((N4_1.marks_finite _).union (N4_1.marks_finite _)).subset diff_subset
      obtain ⟨r_mk0, hr_mk0, hr_mk0_b⟩ := Metric.isOpen_iff.1 hmk_fin.isClosed.isOpen_compl (0 : ℝ) (by simp)
      have hpos_fin : (range (p.wall .left).pos ∪ range (p.wall .right).pos).Finite :=
        (finite_range _).union (finite_range _)
      obtain ⟨r_ps, hr_ps, hr_ps_b⟩ := Metric.isOpen_iff.1 hpos_fin.isClosed.isOpen_compl (0 : ℝ) (by
        rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · exact ((hp.1 .left).2 i).ne' hi
        · exact ((hp.1 .right).2 i).ne' hi)
      have hr_ps_pos : ∀ (d : Side) (i : (p.wall d).Idx), r_ps ≤ (p.wall d).pos i := fun d i => by
        by_contra hlt
        push_neg at hlt
        refine hr_ps_b (a := (p.wall d).pos i) ?_ ?_
        · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ((hp.1 d).2 i)]; exact hlt
        · cases d
          · exact Or.inl ⟨i, rfl⟩
          · exact Or.inr ⟨i, rfl⟩
      obtain ⟨r_mk, hr_mk, hr_mk_b, hr_col⟩ : ∃ r : ℝ, 0 < r ∧
          ball (0 : ℝ) r ⊆ (((p.actual k).marks ∪ (ambientWord p k s).marks) \ {0})ᶜ ∧
          ∀ (d : Side) (i : (p.wall d).Idx), r < (p.wall d).pos i :=
        ⟨min r_mk0 (r_ps / 2), lt_min hr_mk0 (by positivity), (ball_subset_ball (min_le_left _ _)).trans hr_mk0_b,
          fun d i => (min_le_right _ _).trans_lt (by linarith [hr_ps_pos d i])⟩
      set η : ℝ := r_mk / 4
      have hη : 0 < η := by positivity
      have h3η : 3 * η < r_mk := by dsimp [η]; linarith
      set N := N6_3Nest.semiNest η
      obtain ⟨wL, wR, hL, hR, hRL, hRR, hdiff, hA_m, hB_m, hw2_cum0⟩ :
          ∃ (wL wR : Word), wL.legal ∧ wR.legal ∧ Raywise wL ∧ Raywise wR ∧ DiffBy k (2 * lp k) wL wR ∧
            (N37_3.idLaunch (if s = .right then wL else wR)).matchesOn N k (N37_3.idLaunch (p.actual k)) ∧
            (N37_3.idLaunch (if s = .right then wR else wL)).matchesOn N k (N37_3.idLaunch (ambientWord p k s)) ∧
            (if s = .right then wR else wL).cum s 0 = (ambientWord p k s).cum s 0 := by
        cases s with
        | right =>
          obtain ⟨hL, hR, hRL, hRR, -, hdiff, -⟩ := raywise_opening_pair_right hk hp hend hreq hbot
          refine ⟨_, _, hL, hR, hRL, hRR, hdiff, ?_, ?_, ?_⟩
          · intro x hx
            have hx_I : x ∈ Ioo (-(3 * η)) (3 * η) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
            have hx_d : dist x 0 < r_mk := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
            refine ⟨by
              simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re, id_eq, OnePoint.elim_some, reduceCtorEq, ↓reduceIte]
              have hadj : ∀ a b : ℝ, (Word.adjacent a b).marks = {0} := fun a b => by
                ext u; simp [Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR, eq_comm]
              constructor
              · intro hm
                rw [hadj, mem_singleton_iff] at hm
                rw [hm]; exact mem_insert 0 _
              · intro hm; by_contra hne; exact hr_mk_b hx_d ⟨Or.inl hm, fun h0 => hne (by rw [h0]; exact mem_insert 0 _)⟩,
              ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun hnm => ?_⟩
            simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re, id_eq, OnePoint.elim_some, reduceCtorEq, ↓reduceIte] at hnm ⊢
            have hx0 : x ≠ 0 := fun h0 => hnm (by rw [h0]; exact mem_insert 0 _)
            exact (actual_heights_eq_opening_on_collar hp k hr_col hx0 (by rw [Real.dist_eq, sub_zero] at hx_d; exact hx_d)).symm
          · intro x hx
            have hx_I : x ∈ Ioo (-(3 * η)) (3 * η) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
            have hx_d : dist x 0 < r_mk := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
            refine ⟨by
              simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re, id_eq, OnePoint.elim_some, reduceCtorEq, ↓reduceIte]
              have hadj : ∀ a b : ℝ, (Word.adjacent a b).marks = {0} := fun a b => by
                ext u; simp [Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR, eq_comm]
              constructor
              · intro hm
                rw [hadj, mem_singleton_iff] at hm
                rw [hm]; exact mem_insert 0 _
              · intro hm; by_contra hne; exact hr_mk_b hx_d ⟨Or.inr hm, fun h0 => hne (by rw [h0]; exact mem_insert 0 _)⟩,
              ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun hnm => ?_⟩
            simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re, id_eq, OnePoint.elim_some, reduceCtorEq, ↓reduceIte] at hnm ⊢
            have hx0 : x ≠ 0 := fun h0 => hnm (by rw [h0]; exact mem_insert 0 _)
            exact (ambientWord_heights_eq_raywise_right hk.1 hp hreq hr_col hx0 (by rw [Real.dist_eq, sub_zero] at hx_d; exact hx_d)).symm
          · rw [ambientWord_cum_side hp k _ le_rfl]
            simp [Word.cum, Word.adjacent, Word.atSide, Side.select, Fin.sum_univ_one, Wall.val_zero (hp.1 .right)]
            show -(((1 : ℕ) : ℝ) * 2) + ((1 : ℕ) : ℝ) * (p.wall Side.right).bottom = -2 + (p.wall Side.right).bottom
            push_cast; ring
        | left =>
          obtain ⟨hL, hR, hRL, hRR, -, hdiff, -⟩ := raywise_opening_pair_left hk hp hend hreq hbot
          refine ⟨_, _, hR, hL, hRR, hRL, hdiff, ?_, ?_, ?_⟩
          · intro x hx
            have hx_I : x ∈ Ioo (-(3 * η)) (3 * η) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
            have hx_d : dist x 0 < r_mk := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
            refine ⟨by
              simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re, id_eq, OnePoint.elim_some, reduceCtorEq, ↓reduceIte]
              have hadj : ∀ a b : ℝ, (Word.adjacent a b).marks = {0} := fun a b => by
                ext u; simp [Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR, eq_comm]
              constructor
              · intro hm
                rw [hadj, mem_singleton_iff] at hm
                rw [hm]; exact mem_insert 0 _
              · intro hm; by_contra hne; exact hr_mk_b hx_d ⟨Or.inl hm, fun h0 => hne (by rw [h0]; exact mem_insert 0 _)⟩,
              ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun hnm => ?_⟩
            simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re, id_eq, OnePoint.elim_some, reduceCtorEq, ↓reduceIte] at hnm ⊢
            have hx0 : x ≠ 0 := fun h0 => hnm (by rw [h0]; exact mem_insert 0 _)
            exact (actual_heights_eq_opening_on_collar hp k hr_col hx0 (by rw [Real.dist_eq, sub_zero] at hx_d; exact hx_d)).symm
          · intro x hx
            have hx_I : x ∈ Ioo (-(3 * η)) (3 * η) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
            have hx_d : dist x 0 < r_mk := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
            refine ⟨by
              simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re, id_eq, OnePoint.elim_some, reduceCtorEq, ↓reduceIte]
              have hadj : ∀ a b : ℝ, (Word.adjacent a b).marks = {0} := fun a b => by
                ext u; simp [Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR, eq_comm]
              constructor
              · intro hm
                rw [hadj, mem_singleton_iff] at hm
                rw [hm]; exact mem_insert 0 _
              · intro hm; by_contra hne; exact hr_mk_b hx_d ⟨Or.inr hm, fun h0 => hne (by rw [h0]; exact mem_insert 0 _)⟩,
              ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun hnm => ?_⟩
            simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re, id_eq, OnePoint.elim_some, reduceCtorEq, ↓reduceIte] at hnm ⊢
            have hx0 : x ≠ 0 := fun h0 => hnm (by rw [h0]; exact mem_insert 0 _)
            exact (ambientWord_heights_eq_raywise_left hk.1 hp hreq hr_col hx0 (by rw [Real.dist_eq, sub_zero] at hx_d; exact hx_d)).symm
          · rw [ambientWord_cum_side hp k _ le_rfl]
            simp [Word.cum, Word.adjacent, Word.atSide, Side.select, Fin.sum_univ_one, Wall.val_zero (hp.1 .left)]
            show -(((1 : ℕ) : ℝ) * 2) + ((1 : ℕ) : ℝ) * (p.wall Side.left).bottom = -2 + (p.wall Side.left).bottom
            push_cast; ring
      obtain ⟨G_1, G_2, G₀, GoodR, hG1_m, hG2_m, hGoodR_m, hG0_spec, hG1_pair, hG2_pair, hGoodR_P, hunpack⟩ :=
        opening_two_angle_trace_sub hk hη s hL hR hRL hRR hdiff hw0_rdy hwA_rdy hA_m hB_m (ambient_shifted_field_law hk.1 hp hreq)
      -- Fixed `ambientWord p k s` continuation charts for `sd = s`:
      set wA := ambientWord p k s
      choose G_real hGreal_m hGreal using fun q : SideRealCapIndex wA s =>
        N4_6ReceiverCharts.exists_receiver_graphs hk.1 q.2.2.2.2 h41 s
      have D_poly := fun cs : GoodPolyIndex wA s => fun i : N6_4.IntDiskIndex N6_4.stdCap =>
        Classical.choice (
        N6_4.exists_int_disk_charts N6_4.stdCap_valid cs.2.choose_spec i)
      have R_poly := fun cs : GoodPolyIndex wA s => fun i : N6_4.IntChartIndex N6_4.stdCap =>
        Classical.choice (
        N6_4.exists_int_receiver_charts N6_4.stdCap_valid cs.2.choose_spec wA i (D_poly cs i.1))
      have D_real := fun qr : SideRealCapIndex wA s => fun i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap =>
        Classical.choice (
        N4_6ReceiverCharts.exists_disk_charts N6_4.stdCap_valid (N6_4.bankA_good hwA_rdy qr.2.1 qr.2.2.1 qr.2.2.2.1) i)
      have R_real := fun qr : SideRealCapIndex wA s => fun i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap =>
        Classical.choice (
        N4_6ReceiverCharts.exists_receiver_charts N6_4.stdCap_valid (N6_4.bankA_good hwA_rdy qr.2.1 qr.2.2.1 qr.2.2.2.1) wA i (D_real qr i.1))
      -- Define `B_Z z_c` (constant `ambientWord p k s` full-measure event on `κ_Z z_c`, transferring from `paired k (p.actual k)`!)
      -- and `B_X x_c` (fixed `(M, w_P)` full-measure event on `κ_X x_c`, transferring from `w_P.field k`!)!
      let B_Z : (Fin 1 → CursorCodeSB) → Set (Curve × HField) := fun _ =>
        {ω | (N37_3.idLaunch (p.actual k)).localField N k ω.2 ∈ GoodR ∧
          G_1 ((N37_3.idLaunch (p.actual k)).localField N k ω.2) = ω.1.through N.inner.edge.trace ∧
          let h_amb := shift ω.2 (-s.sign * (2 * lp k))
          let a := sampleStage (k, wA, h_amb)
          G_2 ((N37_3.idLaunch wA).localField N k h_amb) = a.path.through N.inner.edge.trace ∧
          FixedPolySamples k wA s G_int G_real D_poly R_poly D_real R_real a h_amb ∧
          (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, a.path.run t = realPt z → -2 < wA.cum s |z| ∧ z ∉ wA.marks)}
      let B_X : Curve × (Fin 1 → CursorCodeSB) → Set (Curve × HField) := fun x_c =>
        let M := x_c.1
        let q_M := incident M s.sign
        let w_P := (decodeCursorCode (x_c.2 (Fin.last 0))).2.1
        {ω | let h_poc := (pocCodeN k p s R_inp_s 0 ω).2
          let b := sampleStage (k, w_P, h_poc)
          (M.Simple → halfChord M → Disjoint M.realTrace s.ray → w_P.ready →
            (∀ x ∈ s.ray, x ∈ w_P.marks ↔ q_M.atReal x ∈ wA.marks) →
            (∀ x ∈ s.ray, w_P.cum s |x| = wA.cum s |q_M.atReal x|) →
            PocketCarrier k wA w_P s q_M G_int G_real b h_poc ∧
            (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, b.path.run t = realPt z → -2 < w_P.cum s |z| ∧ z ∉ w_P.marks) ∧
            (∀ (η' : ℚ) (hη' : 0 < η'),
              let N' := N6_3Nest.semiNest (η' : ℝ)
              let q_γ := incident (radialExtend (M.through N.inner.edge.trace)) s.sign
              let Ψ : SphereMap := InverseOn q_M.chart (closure half) ∘ q_γ.chart
              let L : Launch := ⟨w_P, Ψ, fun z => q_γ.arg z - q_M.arg (localCoord Ψ z)⟩
              L.valid N' → (N37_3.idLaunch (Word.adjacent (if s = .left then (if s = .right then wR else wL).cum .left 0 else avoid k)
                (if s = .right then (if s = .right then wR else wL).cum .right 0 else avoid k))).matchesOn N' k L →
              G₀ η' hη' (L.localField N' k h_poc) = L.segment N' b.path))}
      -- Both `B_Z` (on `κ_Z z_c`) and `B_X` (on `κ_X x_c`) hold a.s., and on `B_Z ∩ B_X` + global invariants, `pocket_prefix_continue (sd := s)` gives `E_match`!
      refine ⟨B_Z, B_X, ?_, ?_, ?_⟩
      · -- `∀ᵐ z_c ∂μ_r.map Z_enc, ∀ᵐ ω ∂κ_Z z_c, ω ∈ B_Z z_c`: holds `paired k (p.actual k)`-a.s., hence `μ_r`-a.s., hence `κ_Z`-a.s.!
        apply hpush_Z
        have h_pair : ∀ᵐ ω ∂paired k (p.actual k), ω ∈ B_Z (fun _ => encodeCursorCode (idCode, wA, false, .const (pt 0))) := by
          have h1 : ∀ᵐ ω ∂paired k (p.actual k), (N37_3.idLaunch (p.actual k)).localField N k ω.2 ∈ GoodR :=
            ae_of_ae_map measurable_snd.aemeasurable ((N37_3.paired_snd hk.1 hw0_rdy.1).symm ▸ hGoodR_P)
          have h2 : ∀ᵐ h' ∂wA.field k,
              let a := sampleStage (k, wA, h')
              G_2 ((N37_3.idLaunch wA).localField N k h') = a.path.through N.inner.edge.trace ∧
              FixedPolySamples k wA s G_int G_real D_poly R_poly D_real R_real a h' ∧
              (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, a.path.run t = realPt z → -2 < wA.cum s |z| ∧ z ∉ wA.marks) := by
            have hcs := hsamp.2 k hk wA hwA_rdy
            have hG2' := ae_sampleStage_of_paired hk hwA_rdy hsamp
              (Q := fun c h' => G_2 ((N37_3.idLaunch wA).localField N k h') = c.through N.inner.edge.trace) hG2_pair
            have hFix' := ae_sampleStage_of_coupled hk hwA_rdy hsamp (ae_coupled_fixedPolySamples hk hwA_rdy s G_int hGint_m hGint G_real hGreal_m hGreal D_poly R_poly D_real R_real)
            have hBad' := ae_sampleStage_of_coupled hk hwA_rdy hsamp (Q := fun a _ => ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, a.path.run t = realPt z → -2 < wA.cum s |z| ∧ z ∉ wA.marks) (ae_trace_ne_bad_and_marks hk hwA_rdy s)
            filter_upwards [hG2', hFix', hBad'] with h' h2a h2b h2c
            exact ⟨h2a, h2b, h2c⟩
          have hshl : ((p.actual k).field k).map (fun T => T + regular hWin fun _ => -s.sign * (2 * lp k)) = wA.field k :=
            ambient_shifted_field_law hk.1 hp hreq
          have h2_pair := ae_of_ae_map ((N25_2.measurable_add_fld (regular hWin fun _ => -s.sign * (2 * lp k))).comp measurable_snd).aemeasurable
            (by rw [← Measure.map_map (N25_2.measurable_add_fld _) measurable_snd, N37_3.paired_snd hk.1 hw0_rdy.1, hshl]; exact h2)
          filter_upwards [h1, hG1_pair, h2_pair] with ω h1ω hG1ω h2ω
          exact ⟨h1ω, hG1ω, h2ω⟩
        exact Measure.restrict_le_self.absolutelyContinuous (hμ_ac h_pair)
      · -- `∀ᵐ x_c ∂μ_r.map X_enc, ∀ᵐ ω ∂κ_X x_c, ω ∈ B_X x_c`: by `hκX_ac_poc` + `hκX_law_poc` (`h_poc ~ w_P.field k`)!
        filter_upwards [hκX_ac_poc, hmapX_ac hκX_law_poc, hX_eq_fib, hpush_X (Measure.restrict_le_self.absolutelyContinuous hcp_n),
            hpush_X (Measure.restrict_le_self.absolutelyContinuous hPoc_term), hpush_X hS_rdy_ae] with
          x_c hXac hXlaw hXeq hcpX hPocX hSrdyX
        set M := x_c.1
        set w_P := (decodeCursorCode (x_c.2 (Fin.last 0))).2.1
        -- Pull `coupled k w_P`-a.e. properties (`PocketPolySamples`, `ae_trace_ne_bad_and_marks`, `G₀`) along `h_poc ~ w_P.field k`!
        by_cases hgood_x : M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s.ray ∧ w_P.ready ∧
            (∀ x ∈ s.ray, x ∈ w_P.marks ↔ (incident M s.sign).atReal x ∈ wA.marks) ∧
            (∀ x ∈ s.ray, w_P.cum s |x| = wA.cum s |(incident M s.sign).atReal x|)
        · obtain ⟨hMs, hMh, hMf, hwP_rdy, hmk, hcum⟩ := hgood_x
          obtain ⟨-, hqM, hqM_s, -, -, -, -, hqM_b, -⟩ := incident_side_of_free hMs hMh hMf
          have hPoc_ev : ∀ᵐ h' ∂w_P.field k,
              let b := sampleStage (k, w_P, h')
              PocketCarrier k wA w_P s (incident M s.sign) G_int G_real b h' ∧
              (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, b.path.run t = realPt z → -2 < w_P.cum s |z| ∧ z ∉ w_P.marks) ∧
              (∀ (η' : ℚ) (hη' : 0 < η'),
                let N' := N6_3Nest.semiNest (η' : ℝ)
                let q_γ := incident (radialExtend (M.through N.inner.edge.trace)) s.sign
                let Ψ : SphereMap := InverseOn (incident M s.sign).chart (closure half) ∘ q_γ.chart
                let L : Launch := ⟨w_P, Ψ, fun z => q_γ.arg z - (incident M s.sign).arg (localCoord Ψ z)⟩
                L.valid N' → (N37_3.idLaunch (Word.adjacent (if s = .left then (if s = .right then wR else wL).cum .left 0 else avoid k)
                  (if s = .right then (if s = .right then wR else wL).cum .right 0 else avoid k))).matchesOn N' k L →
                G₀ η' hη' (L.localField N' k h') = L.segment N' b.path) := by
            have hcp_eq : (w_P.field k).map (fun h' => ((sampleStage (k, w_P, h')).path, h')) = paired k w_P :=
              paired_eq_map_sampleStage hk hwP_rdy hsamp
            have hP1 := ae_sampleStage_of_coupled hk hwP_rdy hsamp (ae_pocketCarrier hk hwP_rdy s (incident M s.sign) G_int hGint_m hGint
                  G_real hGreal_m hGreal)
            have hP2 := ae_sampleStage_of_coupled hk hwP_rdy hsamp (Q := fun a _ => ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, a.path.run t = realPt z → -2 < w_P.cum s |z| ∧ z ∉ w_P.marks) (ae_trace_ne_bad_and_marks hk hwP_rdy s)
            have hP3 : ∀ᵐ h' ∂w_P.field k, ∀ (η' : ℚ) (hη' : 0 < η'),
                let N' := N6_3Nest.semiNest (η' : ℝ)
                let q_γ := incident (radialExtend (M.through N.inner.edge.trace)) s.sign
                let Ψ : SphereMap := InverseOn (incident M s.sign).chart (closure half) ∘ q_γ.chart
                let L : Launch := ⟨w_P, Ψ, fun z => q_γ.arg z - (incident M s.sign).arg (localCoord Ψ z)⟩
                L.valid N' → (N37_3.idLaunch (Word.adjacent (if s = .left then (if s = .right then wR else wL).cum .left 0 else avoid k)
                  (if s = .right then (if s = .right then wR else wL).cum .right 0 else avoid k))).matchesOn N' k L →
                G₀ η' hη' (L.localField N' k h') = L.segment N' (sampleStage (k, w_P, h')).path := by
              refine ae_all_iff.2 fun η' => ?_
              by_cases hc : ∃ (hη' : 0 < η'),
                  let N' := N6_3Nest.semiNest (η' : ℝ)
                  let q_γ := incident (radialExtend (M.through N.inner.edge.trace)) s.sign
                  let Ψ : SphereMap := InverseOn (incident M s.sign).chart (closure half) ∘ q_γ.chart
                  let L : Launch := ⟨w_P, Ψ, fun z => q_γ.arg z - (incident M s.sign).arg (localCoord Ψ z)⟩
                  L.valid N' ∧ (N37_3.idLaunch (Word.adjacent (if s = .left then (if s = .right then wR else wL).cum .left 0 else avoid k)
                    (if s = .right then (if s = .right then wR else wL).cum .right 0 else avoid k))).matchesOn N' k L
              · obtain ⟨hη', hLv, hLm⟩ := hc
                have h0 := ae_of_ae_map (N4_5K.aem_pair hk.1 hwP_rdy.1) ((hG0_spec η' hη').2 _ hLv hLm)
                rw [← coupled_eq_map_sampleStage hk hwP_rdy hsamp] at h0
                have h1 := ae_of_ae_map (measurable_sampleStage_field hsamp k w_P).aemeasurable h0
                filter_upwards [h1] with h' hh'; intro _ _ _ _ _ _ _; exact hh'
              · exact Eventually.of_forall fun _ hη' hLv hLm => (hc ⟨hη', hLv, hLm⟩).elim
            filter_upwards [hP1, hP2, hP3] with h' h1 h2 h3; exact ⟨h1, h2, h3⟩
          have hpull := hXac (ae_of_ae_map (measurable_snd.comp (measurable_pocCodeN p s hsamp hRm 0)).aemeasurable (hXlaw.symm ▸ hPoc_ev))
          filter_upwards [hpull] with ω hω _ _ _ _ _ _; exact hω
        · exact Eventually.of_forall fun _ h1 h2 h3 h4 h5 h6 => (hgood_x ⟨h1, h2, h3, h4, h5, h6⟩).elim
      · -- Deterministic implication on `B_Z ∩ B_X` + global invariants: `b.path.map q_M.chart = a.path` → `ω ∈ E_match`!
        filter_upwards [Measure.restrict_le_self.absolutelyContinuous hAmb_term_μ,
            Measure.restrict_le_self.absolutelyContinuous hPoc_term,
            Measure.restrict_le_self.absolutelyContinuous hcp_n, hS_rdy_ae] with
          ω ⟨hAinv, _⟩ ⟨hMs, hMh, hMf, hv_v, hPinv, _⟩ hcp hSrdy hBZ hBX
        have hM_eq : (X_enc ω).1 = ω.1 := rfl
        have hwP_eq : (decodeCursorCode ((X_enc ω).2 (Fin.last 0))).2.1 = (pocCodeN k p s R_inp_s 0 ω).1.2.1 := by
          simp [X_enc, pocHistCode, decode_encodeCursorCode]
        obtain ⟨q_0, M_0, hM0s, hM0h, hM0f, hq0, hq0_s, hq0_b, hq0_0, hq0_1, hcomm0, hfld0, hmk0, hcum0, hcum0_s, -⟩ :=
          hcp.active_conj rfl
        obtain ⟨hspM, hqM, hqM_s, -, -, hqM0, hqM1, hqM_b, -⟩ := incident_side_of_free hMs hMh hMf
        set w_P := (pocCodeN k p s R_inp_s 0 ω).1.2.1
        have hwP_val : w_P = passWord k s ((p.wall s).inSide (incident ω.1 s.sign)) := (hPinv 0).2.1
        have hwP_rdy : w_P.ready := by
          have ewP : w_P = _ := (hPinv 0).2.1
          refine ⟨(congrArg Word.ordered ewP).mpr (hPinv 0).2.2.2.2.1, fun hth => ?_⟩
          rw [N15_1.threshold_iff_cum] at hth
          have hoppP0 : -2 < w_P.cum s.opp 0 := by
            have := (congrArg (fun w : Word => avoid k ≤ w.cum s.opp 0) ewP).mpr ((hPinv 0).2.2.2.2.2.1 0 le_rfl)
            unfold avoid at this; linarith [hk.1]
          have hA0 : -2 < wA.cum s 0 := by rw [ambientWord_cum_side hp k s le_rfl, Wall.val_zero (hp.1 s)]; linarith
          have hc0 : w_P.cum s 0 = wA.cum s 0 := hwP_val ▸ passWord_inSide_cum_zero_eq_ambientWord hp hreq hMs hMh hMf
          cases s with
          | left => change -2 < w_P.cum .right 0 at hoppP0; rcases hth with hL | hR <;> linarith
          | right => change -2 < w_P.cum .left 0 at hoppP0; rcases hth with hL | hR <;> linarith
        have hmk_M : ∀ x ∈ s.ray, x ∈ w_P.marks ↔ (incident ω.1 s.sign).atReal x ∈ wA.marks :=
          hwP_val ▸ passWord_inSide_marks_iff_ambientWord hp hreq hMs hMh hMf
        have hcum_M : ∀ x ∈ s.ray, w_P.cum s |x| = wA.cum s |(incident ω.1 s.sign).atReal x| :=
          hwP_val ▸ passWord_inSide_cum_eq_ambientWord hp hreq hMs hMh hMf
        obtain ⟨hGoodh, hG1h, hG2h, hFix_a, hBad_a⟩ := hBZ
        obtain ⟨⟨_, _, _, _, hPoc_b⟩, hBad_b, hG0_b⟩ := by
          have := hBX; simp only [B_X, Set.mem_setOf_eq, hM_eq, hwP_eq] at this; exact this hMs hMh hMf hwP_rdy hmk_M hcum_M
        set h_amb := shift ω.2 (-s.sign * (2 * lp k))
        set h_poc := (pocCodeN k p s R_inp_s 0 ω).2
        set a := sampleStage (k, wA, h_amb)
        set b := sampleStage (k, w_P, h_poc)
        obtain ⟨hga, hsa, hposa, hopp_a, hla⟩ := (hAinv 0).2.2.2.2.2.2.2.2.2.2.2 rfl hwA_rdy
        obtain ⟨hgb, hsb, hposb, hopp_b, hlb⟩ := (hPinv 0).2.2.2.2.2.2.2.2.2.2.2 rfl (by change (passWord k s ((p.wall s).inSide (incident ω.1 s.sign))).ready; rw [← hwP_val]; exact hwP_rdy)
        have hlbL : ZipConj.Lands b w_P := by
          have e3 := (hPinv 0).2.2.1
          have e2 := (hPinv 0).2.1
          show ZipConj.Lands (sampleStage (k, w_P, h_poc)) w_P
          rw [show h_poc = _ from e3, show w_P = _ from e2]
          exact hlb
        simp only [Function.iterate_zero_apply, Cursor.beginPass, ← hwP_val] at hgb hsb hposb hopp_b
        replace hgb : b ∈ N4_6Gen.Gen := hgb
        have hoppA_gt : ∀ r : ℝ, 0 ≤ r → -2 < wA.cum s.opp r := fun r hr => by
          have := hopp r hr; unfold avoid at this; linarith [hk.1]
        have hoppP_gt : ∀ r : ℝ, 0 ≤ r → -2 < w_P.cum s.opp r := fun r hr => by
          have := (hPinv 0).2.2.2.2.2.1 r hr; unfold avoid at this; simp only [Function.iterate_zero_apply, Cursor.beginPass, ← hwP_val] at this; linarith [hk.1]
        have ha_s : a.path.Simple := ZipConj.path_simple_of_gen hga hsa hposa hopp_a hwA_rdy.1 hoppA_gt hla
        have hb_s : b.path.Simple := ZipConj.path_simple_of_gen hgb hsb hposb hopp_b hwP_rdy.1 hoppP_gt hlbL
        have ha_tr : a.path.trace ⊆ closure half := stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hga)
        have hb_tr : b.path.trace ⊆ closure half := stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hgb)
        have ha_0 : a.path.start = pt 0 := stage_path_start_eq_zero (N4_6Gen.generated_of_mem hga)
        have hb_0 : b.path.start = pt 0 := stage_path_start_eq_zero (N4_6Gen.generated_of_mem hgb)
        have hb_fin_ne0 : b.path.finish ≠ pt 0 := fun h0 =>
          zero_ne_one (hb_s unitInterval.zero_mem unitInterval.one_mem (hb_0.trans h0.symm))
        have hhpoc_eq : h_poc = (incident ω.1 s.sign).inPocket k (shift ω.2 (-s.sign * (2 * lp k))) := by
          change shift (R_inp_s ω) (-s.sign * (2 * lp k)) = _
          rw [hReq ω.1 ω.2 hMs hMh hMf]; exact (pocket_inPocket_shift hqM k ω.2 (-s.sign * (2 * lp k))).symm
        have hwP_cum0 : w_P.cum s 0 = (if s = .right then wR else wL).cum s 0 := by
          rw [hw2_cum0, hwP_val]; exact passWord_inSide_cum_zero_eq_ambientWord hp hreq hMs hMh hMf
        have hwP_opp0 : w_P.cum s.opp 0 = avoid k := by
          rw [hwP_val]; exact passWord_cum_opp k s _ le_rfl
        -- Opening prefix via `hunpack` (`opening_two_angle_trace_sub`, `sd = s`)!
        have hstart : ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ s₀ ∈ Ioo (0 : ℝ) 1,
            (b.path.part 0 t₀).map (incident ω.1 s.sign).chart = a.path.part 0 s₀ :=
          hunpack ω.2 ω.1 a.path b.path w_P hGoodh hMs hMh hMf hG1h.symm ha_s ha_0 hG2h.symm
            hb_s hb_0 hb_tr hb_fin_ne0 hwP_rdy hwP_cum0 hwP_opp0 (fun η' hη' hLv hLm => by
              rw [← hhpoc_eq]; exact hG0_b η' hη' hLv hLm)
        -- Continuation via `pocket_prefix_continue (sd := s)`!
        have hmatch_ab : b.path.map (incident ω.1 s.sign).chart = a.path := by
          rcases pocket_prefix_continue (sd := s) hwA_rdy hwP_rdy hMs hMh hMf hqM hqM_s hqM_b
            (fun x hx => not_congr (hmk_M x hx)) hcum_M (fun s' hs' z hz hrun => (hBad_a s' hs' z hz hrun).1)
            hFix_a (hhpoc_eq ▸ hPoc_b) ha_s hb_s ha_tr hb_tr ha_0 hb_0
            (fun t ht s' hs' heq x hxm hxr hrun => by
              have hqy_ray := (atReal_realInv_props hqM hqM_s hqM_b hqM0 hqM1).1 x hxr |>.1
              have hqy_eq := ((atReal_realInv_props hqM hqM_s hqM_b hqM0 hqM1).1 x hxr).2
              exact (hBad_a s' hs' ((incident ω.1 s.sign).atReal x) hqy_ray (by rw [← heq, hrun, hqy_eq])).2 ((hmk_M x hxr).1 hxm))
            hstart with heq | hdisj2 | hdisj3 | hdisj4
          · exact heq
          · exfalso
            obtain ⟨t, ht, -, -, -, ⟨x₀, hx₀, hbrun⟩, -⟩ := hdisj2
            exact Set.disjoint_left.1 hopp_b ⟨t, Ioo_subset_Icc_self ht, hbrun.symm⟩ hx₀
          · exfalso
            obtain ⟨s', hs', -, hbfin⟩ := hdisj3
            have hb_fin_ne : b.path.finish ≠ pole := fun hp' => by
              rw [hp', show (incident ω.1 s.sign).chart pole = pole from hqM1] at hbfin
              obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive (N4_6Gen.generated_of_mem hga) hga.1.1.1 hga.1.2.1 hposa hs'
              exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbfin.symm)
            have hblife_ne : b.life ≠ ⊤ := fun ht => hb_fin_ne (N42_1InfiniteGeometry.infinite_geometry (N4_6Gen.generated_of_mem hgb) (N2_8Transfer.simpleStage_of_mem hsb) ht).2.1
            obtain ⟨x₀, hx₀, hx₀_fin, -, -, hcum_le⟩ := ZipConj.endpoint_of_gen hgb hsb hposb hopp_b hwP_rdy.1 hoppP_gt
              hlbL hblife_ne
            have hqy_r := ((atReal_realInv_props hqM hqM_s hqM_b hqM0 hqM1).1 x₀ hx₀).1
            have hqy_eq := ((atReal_realInv_props hqM hqM_s hqM_b hqM0 hqM1).1 x₀ hx₀).2
            have ha_gt := (hBad_a s' hs' ((incident ω.1 s.sign).atReal x₀) hqy_r (by rw [← hbfin, hx₀_fin, hqy_eq])).1
            rw [← hcum_M x₀ hx₀] at ha_gt; linarith
          · exfalso
            obtain ⟨t, ht, -, hqt⟩ := hdisj4
            have ha_fin_ne : a.path.finish ≠ pole := fun hp' => by
              have hbt_p : b.path.run t = pole := hqM.2.2.2.2.1.2 (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) N17_2Chart.pole_mem (hqt.trans (hp'.trans hqM1.symm))
              obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive (N4_6Gen.generated_of_mem hgb) hgb.1.1.1 hgb.1.2.1 hposb ht
              exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbt_p)
            have halife_ne : a.life ≠ ⊤ := fun ht' => ha_fin_ne (N42_1InfiniteGeometry.infinite_geometry (N4_6Gen.generated_of_mem hga) (N2_8Transfer.simpleStage_of_mem hsa) ht').2.1
            have hoppA_gt : ∀ r : ℝ, 0 ≤ r → -2 < wA.cum s.opp r := fun r hr => by
              have := hopp r hr; unfold avoid at this; linarith [hk.1]
            obtain ⟨x₀, hx₀, hx₀_fin, -, -, hcum_le⟩ := ZipConj.endpoint_of_gen hga hsa hposa hopp_a hwA_rdy.1 hoppA_gt
                  hla halife_ne
            set y₀ := (incident ω.1 s.sign).realInv x₀
            have hy₀_r : y₀ ∈ s.ray := ((atReal_realInv_props hqM hqM_s hqM_b hqM0 hqM1).2.2.1 x₀ hx₀).1
            have hqy₀ : (incident ω.1 s.sign).atReal y₀ = x₀ := ((atReal_realInv_props hqM hqM_s hqM_b hqM0 hqM1).2.2.1 x₀ hx₀).2
            have hbt_y₀ : b.path.run t = realPt y₀ := hqM.2.2.2.2.1.2 (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
              (N9_8.realPt_mem_closure_half y₀) (hqt.trans (hx₀_fin.trans (by rw [← hqy₀, ← ((atReal_realInv_props hqM hqM_s hqM_b hqM0 hqM1).1 y₀ hy₀_r).2])))
            have hb_gt := (hBad_b t ht y₀ hy₀_r hbt_y₀).1
            rw [hcum_M y₀ hy₀_r, hqy₀] at hb_gt; linarith
        -- Deduce `ω ∈ E_match` (`past` at step 1 is `(.const (pt 0)).join (a.path)` vs `((.const (pt 0)).join b.path).map q_M.chart`)!
        have hwc : ∀ ζ : N42_1ChartRead.K, wallChart s ω.1 ζ = (incident ω.1 s.sign).chart ζ := fun ζ => by
          have := N3_2.wallChart_spec hspM ζ.2; rwa [N3_2.fill_at _ ζ.2] at this
        change (ambCodeN p k s 1 ω.2).1.2.2.2 = N42_1RecordOperations.mapCurve (wallChart s ω.1) (pocCodeN k p s R_inp_s 1 ω).1.2.2.2
        rw [(hAinv 1).2.2.2.1, (hPinv 1).2.2.2.1,
          N42_1RecordOperations.mapCurve_eq hqM.2.2.2.2.1.1.1.2 hwc (cursor_past_sub_closure_half
            (by show (Curve.const (pt 0)).trace ⊆ closure half; rw [curve_trace_const]; exact singleton_subset_iff.2 N6_6.pt_zero_mem_closure_half)
            (fun m => ⟨(hPinv m).2.2.2.2.2.2.2.1, (hPinv m).2.2.2.2.2.2.2.2.1, (hPinv m).2.2.2.2.2.2.2.2.2.2.1, fun hdf hrdy => ((hPinv m).2.2.2.2.2.2.2.2.2.2.2 hdf hrdy).1⟩) 1)]
        change ((ambCursor p k s ω.2 0).step k s).past = (((Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) h_poc).step k s).past).map (incident ω.1 s.sign).chart
        have hpA1 : ((ambCursor p k s ω.2 0).step k s).past = (Curve.const (pt 0)).join (a.path.map id) := by
          rw [Cursor.step, if_neg (show ¬(ambCursor p k s ω.2 0).done = true from Bool.false_ne_true), if_pos (show (ambCursor p k s ω.2 0).w.ready from hwA_rdy)]; dsimp only [Cursor.activeStep, Cursor.complete]; split <;> rfl
        have hpP1 : ((Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) h_poc).step k s).past =
            (Curve.const (pt 0)).join (b.path.map id) := by
          rw [Cursor.step, if_neg (show ¬(Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (pocCodeN k p s R_inp_s 0 ω).2).done = true from Bool.false_ne_true), if_pos (show (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (pocCodeN k p s R_inp_s 0 ω).2).w.ready by change (passWord k s ((p.wall s).inSide (incident ω.1 s.sign))).ready; rw [← hwP_val]; exact hwP_rdy)]; dsimp only [Cursor.activeStep, Cursor.complete]; split <;> (show (Curve.const (pt 0)).join ((sampleStage (k, passWord k s ((p.wall s).inSide (incident ω.1 s.sign)), h_poc)).path.map id) = (Curve.const (pt 0)).join (b.path.map id); rw [← hwP_val])
        rw [hpA1, hpP1, N1_1.map_id, N1_1.map_id,
          map_join_eq isClosed_closure.isCompact (by rw [curve_trace_const]; exact singleton_subset_iff.2 N6_6.pt_zero_mem_closure_half) hb_tr
            hqM.2.2.2.2.1.1.1.2 (by rw [curve_finish_const, hb_0]),
          map_const_eq, show (incident ω.1 s.sign).chart (pt 0) = pt 0 from hqM0, hmatch_ab]
  | succ m =>
    -- At `n = m + 1 ≥ 1`: on EVERY fixed `(z_c, x_c)`-fiber, `q_n` is conformal at `0` with `∀ d, w_P.cum d 0 = w_A.cum d 0`!
    -- Build fiberwise `G_id`, `G_real`, `D_poly`, `R_poly`, `D_real`, `R_real` for EACH fixed `w_A` (on `κ_Z z_c`),
    -- and apply `opening_prefix_match_at_zero_inv` + `pocket_prefix_continue (sd := s)` on EACH fixed `x_c`-fiber!
    have hZ_pack : ∀ z_c : Fin (m + 2) → CursorCodeSB,
        let wA := (decodeCursorCode (z_c (Fin.last (m + 1)))).2.1
        ∃ (B_z : Set (Curve × HField)),
          (wA.ready →
            ∃ (G_real : SideRealCapIndex wA s → N4_6ReceiverSample.ReferenceGraphs)
              (D_poly : ∀ cs : GoodPolyIndex wA s, ∀ i : N6_4.IntDiskIndex N6_4.stdCap,
                N6_4.IntDiskCharts N6_4.stdCap (polyBankA wA cs.1) i)
              (R_poly : ∀ cs : GoodPolyIndex wA s, ∀ i : N6_4.IntChartIndex N6_4.stdCap,
                N6_4.IntReceiverCharts N6_4.stdCap (polyBankA wA cs.1) wA i (D_poly cs i.1))
              (D_real : ∀ qr : SideRealCapIndex wA s, ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
                N4_6ReceiverCharts.DiskCharts N6_4.stdCap (N6_4.bankA wA qr.1.1 qr.1.2) i)
              (R_real : ∀ qr : SideRealCapIndex wA s, ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
                N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (N6_4.bankA wA qr.1.1 qr.1.2) wA i (D_real qr i.1))
              (G_id : ∀ η : ℚ, 0 < η → Fld (N6_3Nest.semiNest (η : ℝ)).middle.inside → Curve),
              (∀ (η : ℚ) (hη : 0 < η) (B : Launch),
                B.valid (N6_3Nest.semiNest (η : ℝ)) →
                (N37_3.idLaunch (Word.adjacent (wA.cum .left 0) (wA.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k B →
                ∀ᵐ z ∂paired k B.word, G_id η hη (B.localField (N6_3Nest.semiNest (η : ℝ)) k z.2) =
                  B.segment (N6_3Nest.semiNest (η : ℝ)) z.1) ∧
              (∀ ω, ω ∈ B_z →
                let h_A := (ambCodeN p k s (m + 1) ω.2).2
                let a := sampleStage (k, wA, h_A)
                FixedPolySamples k wA s G_int G_real D_poly R_poly D_real R_real a h_A ∧
                (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, a.path.run t = realPt z → -2 < wA.cum s |z| ∧ z ∉ wA.marks) ∧
                (∀ (η : ℚ) (hη : 0 < η),
                  (N37_3.idLaunch wA).valid (N6_3Nest.semiNest (η : ℝ)) →
                  (N37_3.idLaunch (Word.adjacent (wA.cum .left 0) (wA.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k (N37_3.idLaunch wA) →
                  G_id η hη ((N37_3.idLaunch wA).localField (N6_3Nest.semiNest (η : ℝ)) k h_A) =
                    (N37_3.idLaunch wA).segment (N6_3Nest.semiNest (η : ℝ)) a.path)) ∧
              (∀ (wP : Word) (hwP : wP.ready) (M_n : Curve) (q_n : Pocket),
                M_n.Simple → halfChord M_n → Disjoint M_n.realTrace s.ray →
                q_n.ofChord M_n → q_n.side = s → q_n.base = s.physicalRay →
                (∀ x ∈ s.ray, x ∈ wP.marks ↔ q_n.atReal x ∈ wA.marks) →
                (∀ x ∈ s.ray, wP.cum s |x| = wA.cum s |q_n.atReal x|) →
                ∀ᵐ h' ∂wP.field k,
                  PocketCarrier k wA wP s q_n G_int G_real (sampleStage (k, wP, h')) h')) ∧
          (∀ (ν_fib : Measure (Curve × HField)),
            ν_fib.map (fun ω => (ambCodeN p k s (m + 1) ω.2).2) = wA.field k →
            wA.ready → ∀ᵐ ω ∂ν_fib, ω ∈ B_z) := by
      intro z_c wA
      by_cases hwA_rdy : wA.ready
      · choose G_real hGreal_m hGreal using fun q : SideRealCapIndex wA s =>
          N4_6ReceiverCharts.exists_receiver_graphs hk.1 q.2.2.2.2 h41 s
        have D_poly := fun cs : GoodPolyIndex wA s => fun i : N6_4.IntDiskIndex N6_4.stdCap =>
          Classical.choice (
          N6_4.exists_int_disk_charts N6_4.stdCap_valid cs.2.choose_spec i)
        have R_poly := fun cs : GoodPolyIndex wA s => fun i : N6_4.IntChartIndex N6_4.stdCap =>
          Classical.choice (
          N6_4.exists_int_receiver_charts N6_4.stdCap_valid cs.2.choose_spec wA i (D_poly cs i.1))
        have D_real := fun qr : SideRealCapIndex wA s => fun i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap =>
          Classical.choice (
          N4_6ReceiverCharts.exists_disk_charts N6_4.stdCap_valid (N6_4.bankA_good hwA_rdy qr.2.1 qr.2.2.1 qr.2.2.2.1) i)
        have R_real := fun qr : SideRealCapIndex wA s => fun i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap =>
          Classical.choice (
          N4_6ReceiverCharts.exists_receiver_charts N6_4.stdCap_valid (N6_4.bankA_good hwA_rdy qr.2.1 qr.2.2.1 qr.2.2.2.1) wA i (D_real qr i.1))
        have hwA_adj : (Word.adjacent (wA.cum .left 0) (wA.cum .right 0)).ready :=
          N5_2.ready_of_legal (legal_adjacent
            (by by_contra hle; push_neg at hle; exact hwA_rdy.2 ((N15_1.threshold_iff_cum wA).2 (Or.inl hle)))
            (by by_contra hle; push_neg at hle; exact hwA_rdy.2 ((N15_1.threshold_iff_cum wA).2 (Or.inr hle))))
        choose G_id hGid_m hGid using fun (η : ℚ) (hη : 0 < η) =>
          universal_launch_graph hk.1 (show (0 : ℝ) < (η : ℝ) by exact_mod_cast hη) hwA_adj
        let B_z : Set (Curve × HField) :=
          {ω | let h_A := (ambCodeN p k s (m + 1) ω.2).2
            let a := sampleStage (k, wA, h_A)
            FixedPolySamples k wA s G_int G_real D_poly R_poly D_real R_real a h_A ∧
            (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, a.path.run t = realPt z → -2 < wA.cum s |z| ∧ z ∉ wA.marks) ∧
            (∀ (η : ℚ) (hη : 0 < η),
              (N37_3.idLaunch wA).valid (N6_3Nest.semiNest (η : ℝ)) →
              (N37_3.idLaunch (Word.adjacent (wA.cum .left 0) (wA.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k (N37_3.idLaunch wA) →
              G_id η hη ((N37_3.idLaunch wA).localField (N6_3Nest.semiNest (η : ℝ)) k h_A) =
                (N37_3.idLaunch wA).segment (N6_3Nest.semiNest (η : ℝ)) a.path)}
        refine ⟨B_z, fun _ => ⟨G_real, D_poly, R_poly, D_real, R_real, G_id, hGid, fun _ hω => hω,
          fun wP hwP M_n q_n hMns hMnh hMnf hqn hqns hqnb hmk hcum =>
            ae_sampleStage_of_coupled hk hwP hsamp (ae_pocketCarrier hk hwP s q_n G_int hGint_m hGint
                  G_real hGreal_m hGreal)⟩, fun ν_fib hlaw _ => ?_⟩
        have hfld_ev : ∀ᵐ h' ∂wA.field k,
            let a := sampleStage (k, wA, h')
            FixedPolySamples k wA s G_int G_real D_poly R_poly D_real R_real a h' ∧
            (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, a.path.run t = realPt z → -2 < wA.cum s |z| ∧ z ∉ wA.marks) ∧
            (∀ (η : ℚ) (hη : 0 < η),
              (N37_3.idLaunch wA).valid (N6_3Nest.semiNest (η : ℝ)) →
              (N37_3.idLaunch (Word.adjacent (wA.cum .left 0) (wA.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k (N37_3.idLaunch wA) →
              G_id η hη ((N37_3.idLaunch wA).localField (N6_3Nest.semiNest (η : ℝ)) k h') =
                (N37_3.idLaunch wA).segment (N6_3Nest.semiNest (η : ℝ)) a.path) := by
          have hcp_eq := paired_eq_map_sampleStage hk hwA_rdy hsamp
          have h1 := ae_sampleStage_of_coupled hk hwA_rdy hsamp (ae_coupled_fixedPolySamples hk hwA_rdy s G_int hGint_m hGint G_real hGreal_m hGreal D_poly R_poly D_real R_real)
          have h2 := ae_sampleStage_of_coupled hk hwA_rdy hsamp (Q := fun a _ => ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, a.path.run t = realPt z → -2 < wA.cum s |z| ∧ z ∉ wA.marks) (ae_trace_ne_bad_and_marks hk hwA_rdy s)
          have h3 : ∀ᵐ h' ∂wA.field k, ∀ (η : ℚ) (hη : 0 < η),
              (N37_3.idLaunch wA).valid (N6_3Nest.semiNest (η : ℝ)) →
              (N37_3.idLaunch (Word.adjacent (wA.cum .left 0) (wA.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k (N37_3.idLaunch wA) →
              G_id η hη ((N37_3.idLaunch wA).localField (N6_3Nest.semiNest (η : ℝ)) k h') =
                (N37_3.idLaunch wA).segment (N6_3Nest.semiNest (η : ℝ)) (sampleStage (k, wA, h')).path := by
            refine ae_all_iff.2 fun η => ?_
            by_cases hc : ∃ (hη : 0 < η),
                (N37_3.idLaunch wA).valid (N6_3Nest.semiNest (η : ℝ)) ∧
                (N37_3.idLaunch (Word.adjacent (wA.cum .left 0) (wA.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k (N37_3.idLaunch wA)
            · obtain ⟨hη, hv, hm⟩ := hc
              have h1' := ae_sampleStage_of_paired hk hwA_rdy hsamp (Q := fun c h' => G_id η hη ((N37_3.idLaunch wA).localField (N6_3Nest.semiNest (η : ℝ)) k h') = (N37_3.idLaunch wA).segment (N6_3Nest.semiNest (η : ℝ)) c) (hGid η hη (N37_3.idLaunch wA) hv hm)
              filter_upwards [h1'] with h' hh' _ _ _; exact hh'
            · exact Eventually.of_forall fun _ hη hv hm => (hc ⟨hη, hv, hm⟩).elim
          filter_upwards [h1, h2, h3] with h' ha hb hc; exact ⟨ha, hb, hc⟩
        exact ae_of_ae_map (measurable_snd.comp ((measurable_ambCodeN p s hsamp (m + 1)).comp measurable_snd)).aemeasurable (hlaw.symm ▸ hfld_ev)
      · exact ⟨univ, fun h => (hwA_rdy h).elim, fun _ _ h => (hwA_rdy h).elim⟩
    choose B_Z hBZ_spec hBZ_ae using hZ_pack
    -- On each fixed `x_c`-fiber (which fixes `M`, `ch_P`, `w_P`, AND `z_c = Φ_n x_c`, hence `ch_A`, `w_A`, hence `q_n` via `hcomm`!!):
    -- choose the canonical fiber pocket `(q_x, M_x)` when one exists with `StepPocketCoupling`, and put `PocketPolySamples + G_id + ae_trace_ne_bad_and_marks` into `B_X x_c`!
    have hX_pack : ∀ x_c : Curve × (Fin (m + 2) → CursorCodeSB),
        ∃ B_x : Set (Curve × HField),
          (∀ (ν_fib : Measure (Curve × HField)),
            ν_fib.map (fun ω => (pocCodeN k p s R_inp_s (m + 1) ω).2) = (decodeCursorCode (x_c.2 (Fin.last (m + 1)))).2.1.field k →
            (∀ᵐ ω ∂ν_fib, ω ∈ B_x)) ∧
          (∀ ω, ω ∈ B_x → ω ∈ B_Z (Φ_n x_c) → X_enc ω = x_c → Z_enc ω = Φ_n x_c →
            ω ∈ S_rdy →
            StepPocketCoupling k s ω.1 (m + 1) (ambCursor p k s ω.2 (m + 1))
              ((fun c : Cursor => c.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign))
                (shift (R_inp_s ω) (-s.sign * (2 * lp k))))) →
            ((ambCodeN p k s (m + 1) ω.2).1.2.2.1 = (ambCursor p k s ω.2 (m + 1)).done ∧
              (ambCodeN p k s (m + 1) ω.2).1.2.1 = (ambCursor p k s ω.2 (m + 1)).w ∧
              (ambCodeN p k s (m + 1) ω.2).2 = (ambCursor p k s ω.2 (m + 1)).h ∧
              (ambCodeN p k s (m + 2) ω.2).1.2.2.2 = (ambCursor p k s ω.2 (m + 2)).past ∧
              (∀ r : ℝ, 0 ≤ r → avoid k ≤ (ambCursor p k s ω.2 (m + 1)).w.cum s.opp r) ∧
              ContinuousOn (ambCursor p k s ω.2 (m + 1)).chart (closure half) ∧
              MapsTo (ambCursor p k s ω.2 (m + 1)).chart (closure half) (closure half) ∧
              (∀ ζ : N42_1ChartRead.K, (ambCodeN p k s (m + 1) ω.2).1.1 ζ = (ambCursor p k s ω.2 (m + 1)).chart ζ) ∧
              ((ambCursor p k s ω.2 (m + 1)).past.finish = (ambCursor p k s ω.2 (m + 1)).chart (pt 0)) ∧
              (let a := sampleStage (k, (ambCursor p k s ω.2 (m + 1)).w, (ambCursor p k s ω.2 (m + 1)).h);
                a ∈ N4_6Gen.Gen ∧ a ∈ N2_8Transfer.G8 ∧ 0 < a.life ∧ Disjoint a.path.realTrace s.opp.ray ∧
                  ZipConj.Lands a (ambCursor p k s ω.2 (m + 1)).w) ∧
              InjOn (ambCursor p k s ω.2 (m + 1)).chart (closure half)) →
            (ω.1.Simple ∧ halfChord ω.1 ∧ Disjoint ω.1.realTrace s.ray ∧
              (pocCodeN k p s R_inp_s (m + 1) ω).1.2.2.1 = ((fun c : Cursor => c.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).done ∧
              (pocCodeN k p s R_inp_s (m + 1) ω).1.2.1 = ((fun c : Cursor => c.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).w ∧
              (pocCodeN k p s R_inp_s (m + 1) ω).2 = ((fun c : Cursor => c.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).h ∧
              (pocCodeN k p s R_inp_s (m + 2) ω).1.2.2.2 = ((fun c : Cursor => c.step k s)^[m + 2] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).past ∧
              (∀ r : ℝ, 0 ≤ r → avoid k ≤ ((fun c : Cursor => c.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).w.cum s.opp r) ∧
              ContinuousOn ((fun c : Cursor => c.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).chart (closure half) ∧
              MapsTo ((fun c : Cursor => c.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).chart (closure half) (closure half) ∧
              (∀ ζ : N42_1ChartRead.K, (pocCodeN k p s R_inp_s (m + 1) ω).1.1 ζ = ((fun c : Cursor => c.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).chart ζ) ∧
              (((fun c : Cursor => c.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).past.finish =
                ((fun c : Cursor => c.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).chart (pt 0)) ∧
              (((fun c : Cursor => c.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).past.trace ⊆ closure half) ∧
              (let c_P := (fun c : Cursor => c.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))));
                c_P.w.ordered ∧ (c_P.w.ready → let b := sampleStage (k, c_P.w, c_P.h);
                b ∈ N4_6Gen.Gen ∧ b ∈ N2_8Transfer.G8 ∧ 0 < b.life ∧ Disjoint b.path.realTrace s.opp.ray ∧ ZipConj.Lands b c_P.w))) →
            ω ∈ E_match) := by
      intro x_c
      set z_c := Φ_n x_c
      set M := x_c.1
      set wA := (decodeCursorCode (z_c (Fin.last (m + 1)))).2.1
      set wP := (decodeCursorCode (x_c.2 (Fin.last (m + 1)))).2.1
      set chA := (decodeCursorCode (z_c (Fin.last (m + 1)))).1
      set chP := (decodeCursorCode (x_c.2 (Fin.last (m + 1)))).1
      -- Existence of a fiber-canonical conformal-at-`0` pocket `(q_x, M_x)` matching `(chA, wA, chP, wP)`!
      let GoodFiber : Prop :=
        M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s.ray ∧ wA.ready ∧ wP.ready ∧
        (∃ (q_x : Pocket) (M_x : Curve),
          M_x.Simple ∧ halfChord M_x ∧ Disjoint M_x.realTrace s.ray ∧
          ∃ hqx_oc : q_x.ofChord M_x, q_x.side = s ∧ q_x.base = s.physicalRay ∧
          q_x.chart (pt 0) = pt 0 ∧ q_x.chart pole = pole ∧
          (∀ ζ : N42_1ChartRead.K, chA ⟨q_x.chart ζ.1, pocket_image_sub_closure hqx_oc (mem_image_of_mem _ ζ.2)⟩ =
            (incident M s.sign).chart (chP ζ)) ∧
          (∀ x ∈ s.ray, x ∈ wP.marks ↔ q_x.atReal x ∈ wA.marks) ∧
          (∀ x ∈ s.ray, wP.cum s |x| = wA.cum s |q_x.atReal x|) ∧
          (∀ d : Side, wP.cum d 0 = wA.cum d 0) ∧
          ∃ r₀ > 0,
            (∀ x ∈ Ioo (-r₀) r₀, ∃ y : ℝ, q_x.chart (realPt x) = realPt y ∧ (x < 0 → y < 0) ∧ (0 < x → 0 < y)) ∧
            (∀ x ∈ Ioo (-r₀) r₀, Tendsto q_x.arg (𝓝[H] (x : ℂ)) (𝓝 0)))
      by_cases hgf : GoodFiber
      · obtain ⟨hMs, hMh, hMf, hwA_rdy, hwP_rdy, q_x, M_x, hMxs, hMxh, hMxf, hqx, hqxs, hqxb, hqx0, hqx1,
            hcomm_x, hmk_x, hcum_x, heq0_x, r₀, hr₀, hreal_x, harg0_x⟩ := hgf
        obtain ⟨G_real, D_poly, R_poly, D_real, R_real, G_id, hGid, hBZ_impl, hPoc_ae⟩ := hBZ_spec z_c hwA_rdy
        obtain ⟨η, hη, hid_v, hid_m, hLinv_v, hLinv_m, hfld_id, hGid_v, hseg_v⟩ :=
          opening_prefix_match_at_zero_inv hk.1 hwA_rdy hwP_rdy heq0_x hqx hqx0 hqx1 hr₀ hreal_x harg0_x G_id hGid
        let B_x : Set (Curve × HField) :=
          {ω | let h_P := (pocCodeN k p s R_inp_s (m + 1) ω).2
            let b := sampleStage (k, wP, h_P)
            PocketCarrier k wA wP s q_x G_int G_real b h_P ∧
            (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, b.path.run t = realPt z → -2 < wP.cum s |z| ∧ z ∉ wP.marks) ∧
            G_id η hη ((Launch.mk wP (InverseOn q_x.chart (closure half)) (fun z => -q_x.arg (localCoord (InverseOn q_x.chart (closure half)) z))).localField
              (N6_3Nest.semiNest (η : ℝ)) k h_P) =
              (Launch.mk wP (InverseOn q_x.chart (closure half)) (fun z => -q_x.arg (localCoord (InverseOn q_x.chart (closure half)) z))).segment
                (N6_3Nest.semiNest (η : ℝ)) b.path}
        refine ⟨B_x, fun ν_fib hlaw => ?_, fun ω hωx hωz hXeq hZeq hSrdy hcp hA_inv hP_inv => ?_⟩
        · have hfld_ev : ∀ᵐ h' ∂wP.field k,
              let b := sampleStage (k, wP, h')
              PocketCarrier k wA wP s q_x G_int G_real b h' ∧
              (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, b.path.run t = realPt z → -2 < wP.cum s |z| ∧ z ∉ wP.marks) ∧
              G_id η hη ((Launch.mk wP (InverseOn q_x.chart (closure half)) (fun z => -q_x.arg (localCoord (InverseOn q_x.chart (closure half)) z))).localField
                (N6_3Nest.semiNest (η : ℝ)) k h') =
                (Launch.mk wP (InverseOn q_x.chart (closure half)) (fun z => -q_x.arg (localCoord (InverseOn q_x.chart (closure half)) z))).segment
                  (N6_3Nest.semiNest (η : ℝ)) b.path := by
            have hcp_eq := paired_eq_map_sampleStage hk hwP_rdy hsamp
            have h1 := hPoc_ae wP hwP_rdy M_x q_x hMxs hMxh hMxf hqx hqxs hqxb hmk_x hcum_x
            have h2 := ae_sampleStage_of_coupled hk hwP_rdy hsamp (Q := fun a _ => ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.ray, a.path.run t = realPt z → -2 < wP.cum s |z| ∧ z ∉ wP.marks) (ae_trace_ne_bad_and_marks hk hwP_rdy s)
            have h3 := ae_sampleStage_of_paired hk hwP_rdy hsamp (Q := fun c h' => G_id η hη (({word := wP, embed := InverseOn q_x.chart (closure half), arg := fun z => -q_x.arg (localCoord (InverseOn q_x.chart (closure half)) z)} : Launch).localField (N6_3Nest.semiNest (η : ℝ)) k h') = ({word := wP, embed := InverseOn q_x.chart (closure half), arg := fun z => -q_x.arg (localCoord (InverseOn q_x.chart (closure half)) z)} : Launch).segment (N6_3Nest.semiNest (η : ℝ)) c) hGid_v
            filter_upwards [h1, h2, h3] with h' ha hb hc; exact ⟨ha, hb, hc⟩
          exact ae_of_ae_map (measurable_snd.comp (measurable_pocCodeN p s hsamp hRm (m + 1))).aemeasurable (hlaw.symm ▸ hfld_ev)
        · -- Notice: `q_n` from `hcp` and `q_x` from `GoodFiber` satisfy the SAME `chA ∘ q = q_M ∘ chP` on `closure half`!
          -- Since `chA` is injective on `closure half`, `q_n.chart = q_x.chart` on `closure half`, hence `q_n.inPocket k h_A = q_x.inPocket k h_A`!
          have hM_eq : ω.1 = M := congrArg Prod.fst hXeq
          have hwA_eq : (ambCursor p k s ω.2 (m + 1)).w = wA := by
            rw [← hA_inv.2.1]
            have := congrArg (fun f => (decodeCursorCode (f (Fin.last (m + 1)))).2.1) hZeq
            simpa [Z_enc, ambHistCode, decode_encodeCursorCode] using this
          have hwP_eq : ((fun c : Cursor => c.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).w = wP := by
            rw [← hP_inv.2.2.2.2.1]
            have := congrArg (fun q => (decodeCursorCode (q.2 (Fin.last (m + 1)))).2.1) hXeq
            simpa [X_enc, pocHistCode, decode_encodeCursorCode] using this
          obtain ⟨q_n, M_n, hMns, hMnh, hMnf, hqn, hqns, hqnb, hqn0, hqn1, hcomm_n, hfld_n, -, -, -, -⟩ :=
            hcp.active_conj (hA_inv.1.symm.trans hSrdy.1)
          have hqn_eq_qx : EqOn q_n.chart q_x.chart (closure half) := fun ζ hζ => by
            -- Both satisfy `(ambCursor (m+1)).chart (q ζ) = (incident ω.1 s.sign).chart (c_P.chart ζ)`!
            have hchA_eq : ∀ u : N42_1ChartRead.K, (ambCursor p k s ω.2 (m + 1)).chart u.1 = chA u := fun u => by
              rw [← hA_inv.2.2.2.2.2.2.2.1 u]
              have := congrArg (fun f => (decodeCursorCode (f (Fin.last (m + 1)))).1 u) hZeq
              simpa [Z_enc, ambHistCode, decode_encodeCursorCode] using this
            have hchP_eq : ∀ u : N42_1ChartRead.K, ((fun c : Cursor => c.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).chart u.1 = chP u := fun u => by
              rw [← hP_inv.2.2.2.2.2.2.2.2.2.2.1 u]
              have := congrArg (fun q => (decodeCursorCode (q.2 (Fin.last (m + 1)))).1 u) hXeq
              simpa [X_enc, pocHistCode, decode_encodeCursorCode] using this
            have h1 : (ambCursor p k s ω.2 (m + 1)).chart (q_n.chart ζ) = (ambCursor p k s ω.2 (m + 1)).chart (q_x.chart ζ) := by
              rw [show (ambCursor p k s ω.2 (m + 1)).chart (q_n.chart ζ) = _ from hcomm_n hζ, Function.comp_apply, hchP_eq ⟨ζ, hζ⟩, hM_eq, ← hcomm_x ⟨ζ, hζ⟩, ← hchA_eq ⟨q_x.chart ζ, pocket_image_sub_closure hqx (mem_image_of_mem _ hζ)⟩]
            exact hA_inv.2.2.2.2.2.2.2.2.2.2 (pocket_image_sub_closure hqn (mem_image_of_mem _ hζ))
              (pocket_image_sub_closure hqx (mem_image_of_mem _ hζ)) h1
          have hfld_qx : q_x.inPocket k (ambCodeN p k s (m + 1) ω.2).2 = (pocCodeN k p s R_inp_s (m + 1) ω).2 := by
            rw [hA_inv.2.2.1, hP_inv.2.2.2.2.2.1, ← hfld_n]
            exact pocket_inPocket_eq_of_chart_eq hqx hqn hqxs hqns hqn_eq_qx.symm _
          obtain ⟨hFix_a, hBad_a, hGid_a⟩ := hBZ_impl ω hωz
          obtain ⟨⟨_, _, _, _, hPoc_b⟩, hBad_b, hGid_b⟩ := hωx
          set a := sampleStage (k, wA, (ambCodeN p k s (m + 1) ω.2).2)
          set b := sampleStage (k, wP, (pocCodeN k p s R_inp_s (m + 1) ω).2)
          obtain ⟨hga, hsa, hposa, hopp_a, hla⟩ := by
            have := hA_inv.2.2.2.2.2.2.2.2.2.1; rwa [hwA_eq, ← hA_inv.2.2.1] at this
          obtain ⟨hgb, hsb, hposb, hopp_b, hlb⟩ := by
            have := hP_inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hwP_eq.symm ▸ hwP_rdy)
            rwa [hwP_eq, ← hP_inv.2.2.2.2.2.1] at this
          have ha_s : a.path.Simple := by
            by_cases htop : a.life = ⊤
            · exact (N4_5I.path_good (N4_6Gen.generated_of_mem hga) (N2_8Transfer.simpleStage_of_mem hsa) htop).1
            · exact (active_path_simple_finite (N4_6Gen.generated_of_mem hga) (N2_8Transfer.injOn_of_injCond (of_decide_eq_true hsa.2.2.1) hsa.2.2.2.2.2.2) hposa htop).1
          have hb_s : b.path.Simple := by
            by_cases htop : b.life = ⊤
            · exact (N4_5I.path_good (N4_6Gen.generated_of_mem hgb) (N2_8Transfer.simpleStage_of_mem hsb) htop).1
            · exact (active_path_simple_finite (N4_6Gen.generated_of_mem hgb) (N2_8Transfer.injOn_of_injCond (of_decide_eq_true hsb.2.2.1) hsb.2.2.2.2.2.2) hposb htop).1
          have ha_tr : a.path.trace ⊆ closure half := stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hga)
          have hb_tr : b.path.trace ⊆ closure half := stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hgb)
          have ha_0 : a.path.start = pt 0 := stage_path_start_eq_zero (N4_6Gen.generated_of_mem hga)
          have hb_0 : b.path.start = pt 0 := stage_path_start_eq_zero (N4_6Gen.generated_of_mem hgb)
          -- Opening prefix from `hGid_a` + `hGid_b` + `hfld_id` + `hseg_v`!
          have hseg_eq : (b.path.through (InverseOn q_x.chart (closure half) '' (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace)).map q_x.chart =
              a.path.through (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace := by
            have h1 := hGid_a η hη hid_v hid_m
            rw [← hfld_id (ambCodeN p k s (m + 1) ω.2).2, hfld_qx, hGid_b, ← hseg_v b.path hb_0 hb_tr] at h1
            rw [N37_3.segment_id (N6_3Nest.semiNest_valid (by exact_mod_cast hη)) _ ha_0 ha_tr] at h1
            exact h1
          -- If `t₀ = 1` or `s₀ = 1`, `finite_life_endpoint_on_side` + `ae_trace_ne_bad_and_marks` immediately yields `b.path.map q_x.chart = a.path`!
          have hmatch_ab : b.path.map q_x.chart = a.path := by
            set t₀ := b.path.firstTime (InverseOn q_x.chart (closure half) '' (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace)
            set s₀ := a.path.firstTime (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace
            have hseg' : (b.path.part 0 t₀).map q_x.chart = a.path.part 0 s₀ := hseg_eq
            -- Check `t₀ < 1` and `s₀ < 1`: if `t₀ = 1` and `s₀ = 1`, `hseg_eq` ALREADY is `b.path.map q_x.chart = a.path`!
            -- If `t₀ = 1` and `s₀ < 1`, then `b.path.finish = realPt x₀` (`wP.cum s |x₀| ≤ -2`) maps to `a.path.run s₀` (`s₀ ∈ Ioo 0 1`), contradicting `hBad_a`!
            -- If `s₀ = 1` and `t₀ < 1`, then `a.path.finish = realPt x₀` (`wA.cum s |x₀| ≤ -2`) equals `q_x (b.path.run t₀)` (`t₀ ∈ Ioo 0 1`), contradicting `hBad_b`!
            have hstep_full : (t₀ < 1 ∧ s₀ < 1) ∨ b.path.map q_x.chart = a.path := by
              rcases lt_or_eq_of_le (show t₀ ≤ 1 from (N15_3G1Cut.firstTime_mem _ _).2) with ht1 | ht1 <;>
              rcases lt_or_eq_of_le (show s₀ ≤ 1 from (N15_3G1Cut.firstTime_mem _ _).2) with hs1 | hs1
              · exact Or.inl ⟨ht1, hs1⟩
              · exfalso
                rw [hs1, N1_1.part_zero_one] at hseg'
                have ht0_pos : 0 < t₀ := (N15_3G1Cut.firstTime_mem _ _).1.lt_of_ne fun h0 => by
                  have h1 := congrArg Curve.finish hseg'
                  rw [show t₀ = 0 from h0.symm, part_self_eq_const, ← curve_start_eq_run_zero, hb_0, map_const_eq, show q_x.chart (pt 0) = pt 0 from hqx0] at h1
                  exact zero_ne_one (ha_s unitInterval.zero_mem unitInterval.one_mem (ha_0.trans ((curve_finish_const _).symm.trans (h1.trans (curve_finish_eq_run_one _)))))
                have hqt : q_x.chart (b.path.run t₀) = a.path.finish := by
                  have h1 := congrArg Curve.finish hseg'
                  have hps := N4_5B.simple_part hb_s le_rfl ht0_pos ht1.le
                  rw [(N6_4.map_simple_ends isClosed_closure.isCompact ((N30_1Subparts.trace_part_subset _ _ _).trans hb_tr)
                    hqx.2.2.2.2.1.1.1.2 hqx.2.2.2.2.1.2 hps).2.2, N31_6.finish_part] at h1
                  exact h1
                  all_goals first | exact le_rfl | exact ht0_pos.le | exact ht1.le
                have ha_fin_ne : a.path.finish ≠ pole := fun hp' => by
                  have hbt_p : b.path.run t₀ = pole := hqx.2.2.2.2.1.2 (hb_tr ⟨t₀, N15_3G1Cut.firstTime_mem _ _, rfl⟩) N17_2Chart.pole_mem (hqt.trans (hp'.trans hqx1.symm))
                  obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive (N4_6Gen.generated_of_mem hgb) hgb.1.1.1 hgb.1.2.1 hposb ⟨ht0_pos, ht1⟩
                  exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbt_p)
                have halife_ne : a.life ≠ ⊤ := fun ht' => ha_fin_ne (N42_1InfiniteGeometry.infinite_geometry (N4_6Gen.generated_of_mem hga) (N2_8Transfer.simpleStage_of_mem hsa) ht').2.1
                have hoppA_gt : ∀ r : ℝ, 0 ≤ r → -2 < wA.cum s.opp r := fun r hr => by
                  have := hA_inv.2.2.2.2.1 r hr; rw [hwA_eq] at this; unfold avoid at this; linarith [hk.1]
                obtain ⟨x₀, hx₀, hx₀_fin, -, -, hcum_le⟩ := ZipConj.endpoint_of_gen hga hsa hposa hopp_a hwA_rdy.1 hoppA_gt
                  hla halife_ne
                set y₀ := q_x.realInv x₀
                have hy₀_r : y₀ ∈ s.ray := ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).2.2.1 x₀ hx₀).1
                have hqy₀ : q_x.atReal y₀ = x₀ := ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).2.2.1 x₀ hx₀).2
                have hbt_y₀ : b.path.run t₀ = realPt y₀ := hqx.2.2.2.2.1.2 (hb_tr ⟨t₀, N15_3G1Cut.firstTime_mem _ _, rfl⟩)
                  (N9_8.realPt_mem_closure_half y₀) (hqt.trans (hx₀_fin.trans (by rw [← hqy₀, ← ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).1 y₀ hy₀_r).2])))
                have hb_gt := (hBad_b t₀ ⟨ht0_pos, ht1⟩ y₀ hy₀_r hbt_y₀).1
                rw [hcum_x y₀ hy₀_r, hqy₀] at hb_gt; linarith
              · exfalso
                rw [ht1, N1_1.part_zero_one] at hseg'
                have hs0_pos : 0 < s₀ := (N15_3G1Cut.firstTime_mem _ _).1.lt_of_ne fun h0 => by
                  have h1 := congrArg Curve.finish hseg'
                  rw [show s₀ = 0 from h0.symm, part_self_eq_const, ← curve_start_eq_run_zero, ha_0,
                    (N6_4.map_simple_ends isClosed_closure.isCompact hb_tr hqx.2.2.2.2.1.1.1.2 hqx.2.2.2.2.1.2 hb_s).2.2] at h1
                  have hb_fin0 : b.path.finish = pt 0 := hqx.2.2.2.2.1.2 (hb_tr ⟨1, unitInterval.one_mem, curve_finish_eq_run_one _⟩)
                    N6_6.pt_zero_mem_closure_half (h1.trans ((curve_finish_const _).trans hqx0.symm))
                  exact zero_ne_one (hb_s unitInterval.zero_mem unitInterval.one_mem (hb_0.trans hb_fin0.symm))
                have hbfin : q_x.chart b.path.finish = a.path.run s₀ := by
                  have h1 := congrArg Curve.finish hseg'
                  rw [(N6_4.map_simple_ends isClosed_closure.isCompact hb_tr hqx.2.2.2.2.1.1.1.2 hqx.2.2.2.2.1.2 hb_s).2.2,
                    N31_6.finish_part] at h1
                  exact h1
                have hb_fin_ne : b.path.finish ≠ pole := fun hp' => by
                  rw [hp', hqx1] at hbfin
                  obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive (N4_6Gen.generated_of_mem hga) hga.1.1.1 hga.1.2.1 hposa ⟨hs0_pos, hs1⟩
                  exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbfin.symm)
                have hblife_ne : b.life ≠ ⊤ := fun ht' => hb_fin_ne (N42_1InfiniteGeometry.infinite_geometry (N4_6Gen.generated_of_mem hgb) (N2_8Transfer.simpleStage_of_mem hsb) ht').2.1
                have hoppP_gt : ∀ r : ℝ, 0 ≤ r → -2 < wP.cum s.opp r := fun r hr => by
                  have := hP_inv.2.2.2.2.2.2.2.1 r hr; rw [hwP_eq] at this; unfold avoid at this; linarith [hk.1]
                obtain ⟨x₀, hx₀, hx₀_fin, -, -, hcum_le⟩ := ZipConj.endpoint_of_gen hgb hsb hposb hopp_b hwP_rdy.1 hoppP_gt
                  hlb hblife_ne
                have hqy_r := ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).1 x₀ hx₀).1
                have hqy_eq := ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).1 x₀ hx₀).2
                have ha_gt := (hBad_a s₀ ⟨hs0_pos, hs1⟩ (q_x.atReal x₀) hqy_r (by rw [← hbfin, hx₀_fin, hqy_eq])).1
                rw [← hcum_x x₀ hx₀] at ha_gt; linarith
              · right; simpa [ht1, hs1, N1_1.part_zero_one] using hseg'
            rcases hstep_full with ⟨ht1, hs1⟩ | heq_now
            · have hs0_pos : 0 < s₀ := (N15_3G1Cut.firstTime_mem _ _).1.lt_of_ne fun h0 => by
                have hne_S : {t : ℝ | t ∈ unitInterval ∧ a.path.run t ∈ (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace}.Nonempty := by
                  by_contra hem
                  have : s₀ = 1 := by
                    show sInf (insert 1 {t : ℝ | t ∈ unitInterval ∧ a.path.run t ∈ (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace}) = 1
                    rw [Set.not_nonempty_iff_eq_empty.1 hem]; simp
                  exact hs1.ne this
                have hm : a.path.run s₀ ∈ (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace := by
                  have : s₀ = sInf {t : ℝ | t ∈ unitInterval ∧ a.path.run t ∈ (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace} := by
                    show sInf (insert 1 {t : ℝ | t ∈ unitInterval ∧ a.path.run t ∈ (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace}) = _
                    have ⟨x, hx⟩ := hne_S
                    rw [csInf_insert ⟨0, fun _ h => h.1.1⟩ ⟨x, hx⟩]
                    exact inf_eq_right.2 ((csInf_le ⟨0, fun _ h => h.1.1⟩ hx).trans hx.1.2)
                  rw [this]; exact ((ContinuousOn.preimage_isClosed_of_isClosed (N1_2.continuousOn_run _) isClosed_Icc (N9_8.isClosed_trace _)).csInf_mem hne_S ⟨0, fun _ h => h.1.1⟩).2
                rw [show s₀ = 0 from h0.symm, ← curve_start_eq_run_zero, ha_0] at hm
                have hηr : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
                have h2 := norm_eq_of_mem_semiCap_edge hηr hm
                rw [norm_zero] at h2; linarith
              have ht0_pos : 0 < t₀ := (N15_3G1Cut.firstTime_mem _ _).1.lt_of_ne fun h0 => by
                have h1 := congrArg Curve.finish hseg'
                rw [show t₀ = 0 from h0.symm, part_self_eq_const, ← curve_start_eq_run_zero, hb_0, map_const_eq, hqx0,
                  N31_6.finish_part] at h1
                exact hs0_pos.ne' (ha_s (N15_3G1Cut.firstTime_mem _ _) unitInterval.zero_mem (h1.symm.trans ((curve_finish_const _).trans (show a.path.run 0 = pt 0 from curve_start_eq_run_zero a.path ▸ ha_0).symm)))
              rcases pocket_prefix_continue (sd := s) hwA_rdy hwP_rdy hMxs hMxh hMxf hqx hqxs hqxb
                (fun x hx => not_congr (hmk_x x hx)) hcum_x (fun s' hs' z hz hrun => (hBad_a s' hs' z hz hrun).1)
                hFix_a (hfld_qx ▸ hPoc_b) ha_s hb_s ha_tr hb_tr ha_0 hb_0
                (fun t ht s' hs' heq x hxm hxr hrun => by
                  have hqy_ray := ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).1 x hxr).1
                  have hqy_eq := ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).1 x hxr).2
                  exact (hBad_a s' hs' (q_x.atReal x) hqy_ray (by rw [← heq, hrun, hqy_eq])).2 ((hmk_x x hxr).1 hxm))
                ⟨t₀, ⟨ht0_pos, ht1⟩, s₀, ⟨hs0_pos, hs1⟩, hseg'⟩ with heq | hdisj2 | hdisj3 | hdisj4
              · exact heq
              · exfalso; obtain ⟨t, ht, -, -, -, ⟨x₀, hx₀, hbrun⟩, -⟩ := hdisj2
                exact Set.disjoint_left.1 hopp_b (show x₀ ∈ b.path.realTrace from (show realPt x₀ ∈ b.path.trace by rw [hbrun]; exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩)) hx₀
              · exfalso; obtain ⟨s', hs', -, hbfin⟩ := hdisj3
                have hb_fin_ne : b.path.finish ≠ pole := fun hp' => by
                  rw [hp', hqx1] at hbfin
                  obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive (N4_6Gen.generated_of_mem hga) hga.1.1.1 hga.1.2.1 hposa hs'
                  exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbfin.symm)
                have hblife_ne : b.life ≠ ⊤ := fun ht' => hb_fin_ne (N42_1InfiniteGeometry.infinite_geometry (N4_6Gen.generated_of_mem hgb) (N2_8Transfer.simpleStage_of_mem hsb) ht').2.1
                have hoppP_gt : ∀ r : ℝ, 0 ≤ r → -2 < wP.cum s.opp r := fun r hr => by
                  have := hP_inv.2.2.2.2.2.2.2.1 r hr; rw [hwP_eq] at this; unfold avoid at this; linarith [hk.1]
                obtain ⟨x₀, hx₀, hx₀_fin, -, -, hcum_le⟩ := ZipConj.endpoint_of_gen hgb hsb hposb hopp_b hwP_rdy.1 hoppP_gt
                  hlb hblife_ne
                have hqy_r := ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).1 x₀ hx₀).1
                have hqy_eq := ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).1 x₀ hx₀).2
                have ha_gt := (hBad_a s' hs' (q_x.atReal x₀) hqy_r (by rw [← hbfin, hx₀_fin, hqy_eq])).1
                rw [← hcum_x x₀ hx₀] at ha_gt; linarith
              · exfalso; obtain ⟨t, ht, -, hqt⟩ := hdisj4
                have ha_fin_ne : a.path.finish ≠ pole := fun hp' => by
                  have hbt_p : b.path.run t = pole := hqx.2.2.2.2.1.2 (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) N17_2Chart.pole_mem (hqt.trans (hp'.trans hqx1.symm))
                  obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive (N4_6Gen.generated_of_mem hgb) hgb.1.1.1 hgb.1.2.1 hposb ht
                  exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbt_p)
                have halife_ne : a.life ≠ ⊤ := fun ht' => ha_fin_ne (N42_1InfiniteGeometry.infinite_geometry (N4_6Gen.generated_of_mem hga) (N2_8Transfer.simpleStage_of_mem hsa) ht').2.1
                have hoppA_gt : ∀ r : ℝ, 0 ≤ r → -2 < wA.cum s.opp r := fun r hr => by
                  have := hA_inv.2.2.2.2.1 r hr; rw [hwA_eq] at this; unfold avoid at this; linarith [hk.1]
                obtain ⟨x₀, hx₀, hx₀_fin, -, -, hcum_le⟩ := ZipConj.endpoint_of_gen hga hsa hposa hopp_a hwA_rdy.1 hoppA_gt
                  hla halife_ne
                set y₀ := q_x.realInv x₀
                have hy₀_r : y₀ ∈ s.ray := ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).2.2.1 x₀ hx₀).1
                have hqy₀ : q_x.atReal y₀ = x₀ := ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).2.2.1 x₀ hx₀).2
                have hbt_y₀ : b.path.run t = realPt y₀ := hqx.2.2.2.2.1.2 (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
                  (N9_8.realPt_mem_closure_half y₀) (hqt.trans (hx₀_fin.trans (by rw [← hqy₀, ← ((atReal_realInv_props hqx hqxs hqxb hqx0 hqx1).1 y₀ hy₀_r).2])))
                have hb_gt := (hBad_b t ht y₀ hy₀_r hbt_y₀).1
                rw [hcum_x y₀ hy₀_r, hqy₀] at hb_gt; linarith
            · exact heq_now
          -- Push `b.path.map q_x.chart = a.path` through `c_A.chart ∘ q_n.chart = q_M.chart ∘ c_P.chart` to conclude `ω ∈ E_match`!
          have hK : IsCompact (closure half) := isClosed_closure.isCompact
          obtain ⟨hspM, hqM, -, -, -, -, -, -, -⟩ := incident_side_of_free hP_inv.1 hP_inv.2.1 hP_inv.2.2.1
          have hwc : ∀ ζ : N42_1ChartRead.K, wallChart s ω.1 ζ = (incident ω.1 s.sign).chart ζ := fun ζ => by
            have := N3_2.wallChart_spec hspM ζ.2; rwa [N3_2.fill_at _ ζ.2] at this
          have hmatch_qn : b.path.map q_n.chart = a.path := by
            rw [N17_2Chart.map_congr hb_tr (fun ζ hζ => hqn_eq_qx hζ)]; exact hmatch_ab
          change (ambCodeN p k s (m + 2) ω.2).1.2.2.2 = N42_1RecordOperations.mapCurve (wallChart s ω.1) (pocCodeN k p s R_inp_s (m + 2) ω).1.2.2.2
          rw [hA_inv.2.2.2.1, hP_inv.2.2.2.2.2.2.1]
          have hstA : (ambCursor p k s ω.2 (m + 2)).past = (ambCursor p k s ω.2 (m + 1)).past.join (a.path.map (ambCursor p k s ω.2 (m + 1)).chart) := by
            have e : ambCursor p k s ω.2 (m + 2) = (ambCursor p k s ω.2 (m + 1)).step k s :=
              Function.iterate_succ_apply' _ (m + 1) _
            rw [e, Cursor.step,
              if_neg (by rw [← hA_inv.1, hSrdy.1]; decide), if_pos (hwA_eq.symm ▸ hwA_rdy)]
            unfold Cursor.activeStep; simp only [a, hwA_eq, ← hA_inv.2.2.1]; split_ifs <;> rfl
          have hstP : ((fun c : Cursor => c.step k s)^[m + 2] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).past =
              ((fun c : Cursor => c.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).past.join
                (b.path.map ((fun c : Cursor => c.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).chart) := by
            rw [Function.iterate_succ_apply' _ (m + 1) _, Cursor.step,
              if_neg (by rw [← hcp.done_eq, ← hA_inv.1, hSrdy.1]; decide), if_pos (hwP_eq.symm ▸ hwP_rdy)]
            unfold Cursor.activeStep; simp only [b, hwP_eq, ← hP_inv.2.2.2.2.2.1]; split_ifs <;> rfl
          rw [hstA, hstP, N42_1RecordOperations.mapCurve_eq hqM.2.2.2.2.1.1.1.2 hwc (by
            refine (trace_join_subset (by rw [hP_inv.2.2.2.2.2.2.2.2.2.2.2.1,
              start_map_of_continuousOn hK hb_tr hP_inv.2.2.2.2.2.2.2.2.1, hb_0])).trans (union_subset hP_inv.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_)
            exact (N4_1.trace_map_compact hK hb_tr hP_inv.2.2.2.2.2.2.2.2.1).trans_subset ((image_mono hb_tr).trans hP_inv.2.2.2.2.2.2.2.2.2.1.image_subset)),
            map_join_eq hK hP_inv.2.2.2.2.2.2.2.2.2.2.2.2.1
              ((N4_1.trace_map_compact hK hb_tr hP_inv.2.2.2.2.2.2.2.2.1).trans_subset ((image_mono hb_tr).trans hP_inv.2.2.2.2.2.2.2.2.2.1.image_subset))
              hqM.2.2.2.2.1.1.1.2 (by rw [hP_inv.2.2.2.2.2.2.2.2.2.2.2.1, start_map_of_continuousOn hK hb_tr hP_inv.2.2.2.2.2.2.2.2.1, hb_0]),
            ← hcp.past_eq,
            N17_2Chart.map_map hK hK hb_tr hP_inv.2.2.2.2.2.2.2.2.1 hP_inv.2.2.2.2.2.2.2.2.2.1 hqM.2.2.2.2.1.1.1.2,
            ← N17_2Chart.map_congr hb_tr (fun ζ hζ => hcomm_n hζ),
            ← N17_2Chart.map_map hK hK hb_tr hqn.2.2.2.2.1.1.1.2 (fun _ hζ => pocket_image_sub_closure hqn (mem_image_of_mem _ hζ)) hA_inv.2.2.2.2.2.1,
            hmatch_qn]
      · -- `¬ GoodFiber`: impossible on any good `ω` with `X_enc ω = x_c`, `Z_enc ω = Φ_n x_c`, `ω ∈ S_rdy`, `hcp`!
        refine ⟨univ, fun _ _ => Eventually.of_forall fun _ => trivial, fun ω _ _ hXeq hZeq hSrdy hcp hA_inv hP_inv => ?_⟩
        exfalso; apply hgf
        have hM_eq : ω.1 = M := congrArg Prod.fst hXeq
        have hwA_eq : (ambCursor p k s ω.2 (m + 1)).w = wA := by
          rw [← hA_inv.2.1]
          have := congrArg (fun f => (decodeCursorCode (f (Fin.last (m + 1)))).2.1) hZeq
          simpa [Z_enc, ambHistCode, decode_encodeCursorCode] using this
        have hwP_eq : ((fun c : Cursor => c.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).w = wP := by
          rw [← hP_inv.2.2.2.2.1]
          have := congrArg (fun q => (decodeCursorCode (q.2 (Fin.last (m + 1)))).2.1) hXeq
          simpa [X_enc, pocHistCode, decode_encodeCursorCode] using this
        have hwA_rdy : wA.ready := hwA_eq ▸ hA_inv.2.1 ▸ hSrdy.2
        obtain ⟨q_n, M_n, hMns, hMnh, hMnf, hqn, hqns, hqnb, hqn0, hqn1, hcomm_n, -, hmk_n, hcum_n, -, hpos_n⟩ :=
          hcp.active_conj (hA_inv.1.symm.trans hSrdy.1)
        obtain ⟨heq0_n, r₀, hr₀, hreal_n, harg0_n⟩ := hpos_n (Nat.succ_pos m)
        have hwP_rdy : wP.ready := by
          rw [← hwP_eq]
          refine ⟨hP_inv.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun hth => ?_⟩
          rw [N15_1.threshold_iff_cum] at hth
          have h1 : -2 < wA.cum .left 0 := by by_contra hle; push_neg at hle; exact hwA_rdy.2 ((N15_1.threshold_iff_cum wA).2 (Or.inl hle))
          have h2 : -2 < wA.cum .right 0 := by by_contra hle; push_neg at hle; exact hwA_rdy.2 ((N15_1.threshold_iff_cum wA).2 (Or.inr hle))
          rcases hth with hL | hR
          · have := heq0_n .left; rw [hwA_eq] at this; linarith
          · have := heq0_n .right; rw [hwA_eq] at this; linarith
        refine ⟨hM_eq ▸ hP_inv.1, hM_eq ▸ hP_inv.2.1, hM_eq ▸ hP_inv.2.2.1, hwA_rdy, hwP_rdy,
          q_n, M_n, hMns, hMnh, hMnf, hqn, hqns, hqnb, hqn0, hqn1, fun ζ => ?_,
          hwP_eq ▸ hwA_eq ▸ hmk_n, hwP_eq ▸ hwA_eq ▸ hcum_n, hwP_eq ▸ hwA_eq ▸ heq0_n, r₀, hr₀, hreal_n, harg0_n⟩
        have hchA_eq : ∀ u : N42_1ChartRead.K, chA u = (ambCursor p k s ω.2 (m + 1)).chart u.1 := fun u => by
          rw [← hA_inv.2.2.2.2.2.2.2.1 u]
          have := congrArg (fun f => (decodeCursorCode (f (Fin.last (m + 1)))).1 u) hZeq
          simpa [Z_enc, ambHistCode, decode_encodeCursorCode] using this.symm
        have hchP_eq : ∀ u : N42_1ChartRead.K, chP u = ((fun c : Cursor => c.step k s)^[m + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident ω.1 s.sign)) (shift (R_inp_s ω) (-s.sign * (2 * lp k))))).chart u.1 := fun u => by
          rw [← hP_inv.2.2.2.2.2.2.2.2.2.2.1 u]
          have := congrArg (fun q => (decodeCursorCode (q.2 (Fin.last (m + 1)))).1 u) hXeq
          simpa [X_enc, pocHistCode, decode_encodeCursorCode] using this.symm
        rw [hchA_eq, hchP_eq, ← hM_eq]; exact hcomm_n ζ.2
    choose B_X hBX_ae hBX_impl using hX_pack
    refine ⟨B_Z, B_X, ?_, ?_, ?_⟩
    · filter_upwards [hκZ_ac, hmapZ_ac hκZ_law_ν, hZ_eq_fib, hpush_Z hS_rdy_ae] with z_c hZac hZlaw hZeq hSrdyZ
      have hwA_rdy_z : (decodeCursorCode (z_c (Fin.last (m + 1)))).2.1.ready := by
        obtain ⟨ω, hωZ, hωS⟩ := (hZeq.and hSrdyZ).exists
        have h1 := congrArg (fun f => (decodeCursorCode (f (Fin.last (m + 1)))).2.1) hωZ
        rw [← h1]; simpa [Z_enc, ambHistCode, decode_encodeCursorCode] using hωS.2
      exact hZac (hBZ_ae z_c _ hZlaw hwA_rdy_z)
    · filter_upwards [hκX_ac_poc, hmapX_ac hκX_law_poc] with x_c hXac hXlaw
      exact hXac (hBX_ae x_c _ hXlaw)
    · filter_upwards [hdet_r, hS_rdy_ae, ae_restrict_of_ae hcp_n,
          ae_restrict_of_ae hAmb_term_μ, ae_restrict_of_ae hPoc_term] with
        ω hdetω hSrdyω hcpω ⟨hAinv, _⟩ ⟨hMs, hMh, hMf, _, hPinv, _⟩ hBZω hBXω
      exact hBX_impl (X_enc ω) ω hBXω (by have e : Z_enc ω = Φ_n (X_enc ω) := hdetω; rw [← e]; exact hBZω) rfl hdetω hSrdyω hcpω
        ⟨(hAinv (m + 1)).1, (hAinv (m + 1)).2.1, (hAinv (m + 1)).2.2.1, (hAinv (m + 2)).2.2.2.1,
          (hAinv (m + 1)).2.2.2.2.2.1, (hAinv (m + 1)).2.2.2.2.2.2.2.1, (hAinv (m + 1)).2.2.2.2.2.2.2.2.1,
          (hAinv (m + 1)).2.2.2.2.2.2.2.2.2.1, (hAinv (m + 1)).2.2.2.2.2.2.2.2.2.2.1 ((hAinv (m + 1)).1.symm.trans hSrdyω.1),
          by obtain ⟨h1, h2, h3, h4, h5⟩ := (hAinv (m + 1)).2.2.2.2.2.2.2.2.2.2.2 ((hAinv (m + 1)).1.symm.trans hSrdyω.1) ((hAinv (m + 1)).2.1 ▸ hSrdyω.2)
             exact ⟨h1, h2, h3, h4, h5⟩,
          ambCursor_chart_injOn_all hk (fun j => ⟨(hAinv j).2.2.2.2.1, (hAinv j).2.2.2.2.2.1, (hAinv j).2.2.2.2.2.2.2.2.2.2.2⟩) (m + 1)⟩
        ⟨hMs, hMh, hMf, (hPinv (m + 1)).1, (hPinv (m + 1)).2.1, (hPinv (m + 1)).2.2.1, (hPinv (m + 2)).2.2.2.1,
          (hPinv (m + 1)).2.2.2.2.2.1, (hPinv (m + 1)).2.2.2.2.2.2.2.1, (hPinv (m + 1)).2.2.2.2.2.2.2.2.1,
          (hPinv (m + 1)).2.2.2.2.2.2.2.2.2.1, (hPinv (m + 1)).2.2.2.2.2.2.2.2.2.2.1 (hcpω.done_eq.symm.trans ((hAinv (m + 1)).1.symm.trans hSrdyω.1)),
          cursor_past_sub_closure_half (by show (Curve.const (pt 0)).trace ⊆ closure half; rw [curve_trace_const]; exact singleton_subset_iff.2 N6_6.pt_zero_mem_closure_half)
            (fun j => ⟨(hPinv j).2.2.2.2.2.2.2.1, (hPinv j).2.2.2.2.2.2.2.2.1, (hPinv j).2.2.2.2.2.2.2.2.2.2.1, fun hdf hrdy => ((hPinv j).2.2.2.2.2.2.2.2.2.2.2 hdf hrdy).1⟩) (m + 1),
          (hPinv (m + 1)).2.2.2.2.1,
          fun hrdy => by
            obtain ⟨h1, h2, h3, h4, h5⟩ := (hPinv (m + 1)).2.2.2.2.2.2.2.2.2.2.2 (hcpω.done_eq.symm.trans ((hAinv (m + 1)).1.symm.trans hSrdyω.1)) hrdy
            exact ⟨h1, h2, h3, h4, h5⟩⟩

end IGBlueprint.Lib.N7_4
