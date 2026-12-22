import IGBlueprint.Lib.N7_4RandomLocality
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
import IGBlueprint.Lib.N7_4PrefixTower
import IGBlueprint.Lib.N7_4Compare1
import IGBlueprint.Lib.N7_4PocketCursor
import IGBlueprint.Lib.N7_4PocketConj
import IGBlueprint.Lib.N7_4StepCoupling
import IGBlueprint.Lib.N7_4StepMatch

/-!
# Node 7.4: The ambient arc given the middle curve, and the exchange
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

/-- **Comparison 2 (`comparison2`)** for ANY `s : Side` and opposite-repelling valid `endsOK` profile `p`:
on `restrictedPaired p k`, conditional on the middle curve `z.1`, the ambient upward arc
`U_code z := ambArcCode p k s z.2` has exact conditional law `(bufferedWalks k s (p.wall s) M).map Prod.fst`! -/
theorem comparison2 {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (h72 : N7_2At k) (h73 : N7_3At k) :
    let U_code : Curve × HField → Curve := fun z => ambArcCode p k s z.2
    Given (restrictedPaired p k) Prod.fst U_code
      (fun M => (bufferedWalks k s (p.wall s) M).map Prod.fst) := by
  intro U_code
  have hsamp : Sampler sampleStage := (h73 s (p.wall s) (hp.1 s)).1
  set μ := restrictedPaired p k
  set w₀ := p.actual k
  have hw₀ : w₀.ready :=
    N61_1.ready_of (Profile.wordFor_ordered hp k id) fun d => Profile.actual_cum_zero_gt_neg_two hk hp hend d
  set P := w₀.field k
  haveI : IsProbabilityMeasure P := N7_1F.isProb_word k w₀
  obtain ⟨hμ_prob, hμ_fst, hμ_ac⟩ := restrictedPaired_prob_and_fst hk hp hend (h72 p hp)
  haveI : IsProbabilityMeasure μ := hμ_prob
  haveI : IsProbabilityMeasure (paired k w₀) := N4_5K.isProb_paired hk hw₀
  have hμ_snd_ac : μ.map Prod.snd ≪ P := by
    rw [← N37_3.paired_snd hk.1 hw₀.1]; exact hμ_ac.map measurable_snd
  -- 1. Build Borel pocket pullback `R_inp_s` for `q_M = incident M s.sign` (`s.opp.opp = s`)!
  have hso : s.opp.opp = s := by cases s <;> rfl
  obtain ⟨R_inp_s, hRm, hReq'⟩ := exists_measurable_inPocket k s.opp
  have hReq : ∀ M h, M.Simple → halfChord M → Disjoint M.realTrace s.ray →
      R_inp_s (M, h) = (incident M s.sign).inPocket k h := fun M h hMs hMh hMf => by
    simpa only [hso] using hReq' M h hMs hMh (hso.symm ▸ hMf)
  let H_poc : Curve × HField → HField := fun z => shift (R_inp_s z) (-s.sign * (2 * lp k))
  let U_poc : Curve × HField → Curve := fun z =>
    N42_1RecordOperations.mapCurve (wallChart s z.1) (upArcCode k s (inSideCode s (p.wall s, z.1), H_poc z))
  -- 2. Pocket cursor freshness, termination, and ambient cursor termination on `μ`!
  obtain ⟨hPoc_fresh, hPoc_term⟩ := pocStep_fresh_and_terminates hk hp hend hreq h72 h73 hRm hReq
  have hAmb_term_μ : ∀ᵐ z ∂μ,
      (∀ n : ℕ,
        (ambCodeN p k s n z.2).1.2.2.1 = (ambCursor p k s z.2 n).done ∧
        (ambCodeN p k s n z.2).1.2.1 = (ambCursor p k s z.2 n).w ∧
        (ambCodeN p k s n z.2).2 = (ambCursor p k s z.2 n).h ∧
        (ambCodeN p k s n z.2).1.2.2.2 = (ambCursor p k s z.2 n).past ∧
        (ambCursor p k s z.2 n).w.ordered ∧
        (∀ r : ℝ, 0 ≤ r → avoid k ≤ (ambCursor p k s z.2 n).w.cum s.opp r) ∧
        ((ambCursor p k s z.2 n).done = false →
          cardSitesSide (ambCursor p k s z.2 n).w s + n ≤ (p.wall s).steps.length) ∧
        ContinuousOn (ambCursor p k s z.2 n).chart (closure half) ∧
        MapsTo (ambCursor p k s z.2 n).chart (closure half) (closure half) ∧
        (∀ ζ : N42_1ChartRead.K, (ambCodeN p k s n z.2).1.1 ζ = (ambCursor p k s z.2 n).chart ζ) ∧
        ((ambCursor p k s z.2 n).done = false →
          (ambCursor p k s z.2 n).past.finish = (ambCursor p k s z.2 n).chart (pt 0)) ∧
        ((ambCursor p k s z.2 n).done = false → (ambCursor p k s z.2 n).w.ready →
          let a := sampleStage (k, (ambCursor p k s z.2 n).w, (ambCursor p k s z.2 n).h)
          a ∈ N4_6Gen.Gen ∧ a ∈ N2_8Transfer.G8 ∧ 0 < a.life ∧
          Disjoint a.path.realTrace s.opp.ray ∧
          (a.life ≠ ⊤ →
            let T := a.life.toNNReal
            let w := (ambCursor p k s z.2 n).w
            ¬ (a.reword w T).ready ∧
            (∀ i : Fin w.left.length,
              a.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
                (fun r => -a.toDrive.realDriver r) (-w.xL i) T) ∧
            (∀ j : Fin w.right.length,
              a.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
                a.toDrive.realDriver (w.xR j) T)))) ∧
      (ambCursor p k s z.2 (ambTermBound p s)).done = true ∧
      ambArc p k s z.2 = ambArcCode p k s z.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (hμ_snd_ac (ambCursor_terminates hk hp hend hreq hopp hsamp))
  have hAmb_geom_μ : ∀ᵐ z ∂μ, ∀ n : ℕ, (ambCursor p k s z.2 n).done = false →
      InjOn (ambCursor p k s z.2 n).chart (closure half) := by
    filter_upwards [hAmb_term_μ] with z ⟨hinv, -, -⟩ n hdf
    -- By induction on `n`, `(ambCursor n).chart` is a finite composition of `id`, `translate x`, and `a.zipChart T`, all injective on `closure half`!
    exact ambCursor_chart_injOn_all hk (fun j => ⟨(hinv j).2.2.2.2.1, (hinv j).2.2.2.2.2.1, (hinv j).2.2.2.2.2.2.2.2.2.2.2⟩) n
  -- 3. `Given μ Prod.fst U_poc (fun M => (bufferedWalks k s (p.wall s) M).map Prod.fst)` ALREADY holds!
  have hG_poc_arc : Given μ Prod.fst U_poc (fun M => (bufferedWalks k s (p.wall s) M).map Prod.fst) := by
    have hG_surv := restrict_avoids_given hk hp hend (h72 p hp)
    have hG_H0 := pocket_shifted_fieldLaw_eq_passWord hk.1 hp hreq hG_surv
    have hHeq : H_poc =ᵐ[μ] fun z => shift ((incident z.1 s.sign).inPocket k z.2) (-s.sign * (2 * lp k)) := by
      filter_upwards [hPoc_term] with z ⟨hMs, hMh, hMf, -⟩
      dsimp [H_poc]; rw [hReq z.1 z.2 hMs hMh hMf]
    have hG_H : Given μ Prod.fst H_poc (fun M => (passWord k s ((p.wall s).inSide (incident M s.sign))).field k) :=
      N14_3Strict.given_congr_ae hG_H0 (Eventually.of_forall fun _ => rfl) hHeq.symm (Eventually.of_forall fun _ => rfl)
    let f_arc : Curve × HField → Curve := fun p' =>
      N42_1RecordOperations.mapCurve (wallChart s p'.1) (upArcCode k s (inSideCode s (p.wall s, p'.1), p'.2))
    have hf_arc_m : Measurable f_arc :=
      N42_1RecordOperations.measurable_mapCurve.comp
        (((N3_2.measurable_wallChart s).comp measurable_fst).prodMk
          ((measurable_upArcCode s hsamp).comp
            (((measurable_inSideCode s).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)))
    have hG_f := given_map_prod_snd hf_arc_m hG_H
    refine N20_0.given_kernel_congr hG_f ?_
    rw [hμ_fst]
    obtain ⟨-, -, -, -, hmid⟩ := ordinaryLaw_of_n7_2 hend (h72 p hp)
    filter_upwards [hmid] with M ⟨hMh, hMs, hav⟩
    have hMf : Disjoint M.realTrace s.ray :=
      disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 s hreq) hx ⟨x, hxr, rfl⟩
    rw [← upWalkCode_eq hk (hp.1 s) h73 hMs hMh hMf]
    unfold upWalkCode
    have hv_v : ((p.wall s).inSide (incident M s.sign)).valid := (inSide_valid_and_val (hp.1 s) hMs hMh hMf).1
    have hu_eq : inSideCode s (p.wall s, M) = (p.wall s).inSide (incident M s.sign) := inSideCode_eq (hp.1 s) hMs hMh hMf
    have hord : (passWord k s ((p.wall s).inSide (incident M s.sign))).ordered := passWord_ordered hv_v k s
    have hL_eq : (N5_3.exists_word_field_kernel k hk.1).choose (passWordCode k s (inSideCode s (p.wall s, M))) =
        (passWord k s ((p.wall s).inSide (incident M s.sign))).field k := by
      rw [hu_eq, passWordCode_eq k s hv_v]
      exact (N5_3.exists_word_field_kernel k hk.1).choose_spec.2 _ hord
    haveI : IsProbabilityMeasure ((passWord k s ((p.wall s).inSide (incident M s.sign))).field k) :=
      N7_1F.isProb_word k _
    rw [hL_eq, if_pos inferInstance]
  -- 4. Step-by-step induction on `n = 0, …, ambTermBound p s` proving:
  --    (a) `StepPocketCoupling k s z.1 n (ambCursor p k s z.2 n) (pocCursor n z)` `μ`-a.s., and
  --    (b) `∃ Φ_n, Measurable Φ_n ∧ (fun z => encodeCursorCode ∘ ambHistCode p k s n z.2) =ᵐ[μ] Φ_n ∘ (fun z => (z.1, encodeCursorCode ∘ pocHistCode k p s R_inp_s n z))`!
  have hind : ∀ n : ℕ,
      (∀ᵐ z ∂μ,
        let c_A := ambCursor p k s z.2 n
        let c_P := (Cursor.step k s)^[n] (Cursor.beginPass k s ((p.wall s).inSide (incident z.1 s.sign)) (H_poc z))
        StepPocketCoupling k s z.1 n c_A c_P) ∧
      (∃ Φ : Curve × (Fin (n + 1) → CursorCodeSB) → (Fin (n + 1) → CursorCodeSB),
        Measurable Φ ∧
        (fun z : Curve × HField => fun i => encodeCursorCode (ambHistCode p k s n z.2 i)) =ᵐ[μ]
          Φ ∘ (fun z : Curve × HField => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i)))) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · filter_upwards [hPoc_term] with z ⟨hMs, hMh, hMf, hv_v, -⟩
        set q_M := incident z.1 s.sign
        obtain ⟨-, hqM, hqM_s, -, -, hqM0, hqM1, hqM_b, -⟩ := incident_side_of_free hMs hMh hMf
        refine ⟨rfl, ?_, by change (Curve.const (pt 0)).trace ⊆ closure half; rw [curve_trace_const]; exact singleton_subset_iff.2 N6_6.pt_zero_mem_closure_half, fun _ => ⟨q_M, z.1, hMs, hMh, hMf, hqM, hqM_s, hqM_b, hqM0, hqM1,
          fun _ _ => rfl, ?_, ?_, ?_, ?_, fun h0 => (lt_irrefl 0 h0).elim⟩⟩
        · change Curve.const (pt 0) = (Curve.const (pt 0)).map q_M.chart
          rw [map_const_eq, hqM0]
        · -- `q_M.inPocket k (shift z.2 (-s.sign * (2 * lp k))) = shift (q_M.inPocket k z.2) (-s.sign * (2 * lp k))`!
          rw [H_poc, hReq z.1 z.2 hMs hMh hMf]
          exact (pocket_inPocket_shift hqM k z.2 (-s.sign * (2 * lp k)))
        · -- Marks iff on `s.ray` between `passWord k s ((p.wall s).inSide q_M)` and `ambientWord p k s`!
          intro x hx
          exact passWord_inSide_marks_iff_ambientWord hp hreq hMs hMh hMf x hx
        · -- Cum equality on `s.ray`!
          intro x hx
          exact passWord_inSide_cum_eq_ambientWord hp hreq hMs hMh hMf x hx
        · -- Cum equality at `0` on `s`!
          exact passWord_inSide_cum_zero_eq_ambientWord hp hreq hMs hMh hMf
      · refine ⟨fun _ _ => encodeCursorCode (idCode, ambientWord p k s, false, .const (pt 0)), measurable_const,
          Eventually.of_forall fun z => by funext i; fin_cases i; rfl⟩
    | succ n ih =>
      obtain ⟨hcp_n, Φ_n, hΦn_m, hΦn_ae⟩ := ih
      -- Define the Borel event `E_step`: at step `n`, if `done = false ∧ w_A.ready`, then `U_A (n+1) = U_P (n+1).map q_M.chart`
      -- AND (equivalently, by `hcomm` + injectivity of `c_A.chart`) `b.path.map q_n.chart = a.path`!
      let S_nA : Set (Curve × HField) := {z | (ambCodeN p k s n z.2).1.2.2.1 = false}
      have hSnA_m : MeasurableSet S_nA :=
        (measurable_fst.snd.snd.fst.comp ((measurable_ambCodeN p s hsamp n).comp measurable_snd)) (MeasurableSet.singleton false)
      let S_nP : Set (Curve × HField) := {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}
      have hSnP_m : MeasurableSet S_nP :=
        (measurable_fst.snd.snd.fst.comp (measurable_pocCodeN p s hsamp hRm n)) (MeasurableSet.singleton false)
      have hSn_ae : S_nA =ᵐ[μ] S_nP := by
        filter_upwards [hcp_n, hAmb_term_μ, hPoc_term] with z hcp ⟨hAinv, -⟩ ⟨-, -, -, -, hPinv, -⟩
        change ((ambCodeN p k s n z.2).1.2.2.1 = false) ↔ ((pocCodeN k p s R_inp_s n z).1.2.2.1 = false)
        rw [(hAinv n).1, (hPinv n).1, hcp.done_eq]
      let E_match : Set (Curve × HField) :=
        {z | (ambCodeN p k s (n + 1) z.2).1.2.2.2 =
          N42_1RecordOperations.mapCurve (wallChart s z.1) (pocCodeN k p s R_inp_s (n + 1) z).1.2.2.2}
      have hEmatch_m : MeasurableSet E_match :=
        measurableSet_eq_fun (measurable_fst.snd.snd.snd.comp ((measurable_ambCodeN p s hsamp (n + 1)).comp measurable_snd))
          (N42_1RecordOperations.measurable_mapCurve.comp
            (((N3_2.measurable_wallChart s).comp measurable_fst).prodMk
              (measurable_fst.snd.snd.snd.comp (measurable_pocCodeN p s hsamp hRm (n + 1)))))
      -- Show `∀ᵐ z ∂μ.restrict S_nA, (ambCodeN p k s n z.2).1.2.1.ready → z ∈ E_match` via `ae_condKernel_ac_of_ac` + `ae_of_tower_disintegrate`!
      let S_rdy : Set (Curve × HField) := S_nA ∩ {z | (ambCodeN p k s n z.2).1.2.1.ready}
      have hSrdy_m : MeasurableSet S_rdy :=
        hSnA_m.inter ((measurableSet_ready_word).preimage (measurable_fst.snd.fst.comp ((measurable_ambCodeN p s hsamp n).comp measurable_snd)))
      have hEmatch_rdy : ∀ᵐ z ∂μ.restrict S_rdy, z ∈ E_match := by
        let μ_r := μ.restrict S_rdy
        let ν_r := (paired k w₀).restrict S_nA
        have hμr_ac : μ_r ≪ ν_r :=
          (Measure.restrict_mono inter_subset_left le_rfl).trans (Measure.restrict_mono_ac hμ_ac)
        let Z_enc : Curve × HField → (Fin (n + 1) → CursorCodeSB) :=
          fun z i => encodeCursorCode (ambHistCode p k s n z.2 i)
        let X_enc : Curve × HField → Curve × (Fin (n + 1) → CursorCodeSB) :=
          fun z => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i))
        have hZm : Measurable Z_enc :=
          measurable_pi_lambda _ fun i => measurable_encodeCursorCode.comp
            ((measurable_pi_apply i).comp ((measurable_ambHistCode p s hsamp n).comp measurable_snd))
        have hXm : Measurable X_enc :=
          measurable_fst.prodMk (measurable_pi_lambda _ fun i => measurable_encodeCursorCode.comp
            ((measurable_pi_apply i).comp (measurable_pocHistCode p s hsamp hRm n)))
        have hdet_r : Z_enc =ᵐ[μ_r] Φ_n ∘ X_enc := Measure.restrict_absolutelyContinuous hΦn_ae
        obtain ⟨hmapZ_ac, hκZ_ac⟩ := ae_condKernel_ac_of_ac hμr_ac hZm
        -- On `ν_r`, conditional on `Z_enc`, `(ambCodeN n z.2).2` has exact law `w_A.field k` (by `ambStep_fresh`)!
        have hκZ_law_ν : ∀ᵐ z_c ∂ν_r.map Z_enc,
            let w_A := (decodeCursorCode (z_c (Fin.last n))).2.1
            (((ν_r.map (fun ω => (Z_enc ω, ω))).condKernel z_c).map (fun ω => (ambCodeN p k s n ω.2).2)) =
              w_A.field k := by
          obtain ⟨hG_amb, -⟩ := ambStep_fresh hk hp hreq hsamp n
          -- Push `hG_amb` from `P.restrict` to `ν_r` (via `paired_snd`) and `Z_enc` (bijection `encodeCursorCode`)!
          exact condKernel_map_eq_of_ambStep_fresh hk hp hend hreq hsamp n hG_amb
        -- On `μ_r`, conditional on `X_enc`, `(pocCodeN n z).2` has exact law `w_P.field k` (by `hPoc_fresh n`, restricted to `S_rdy ⊆ S_nP`!)!
        have hκX_ac_poc : ∀ᵐ x_c ∂μ_r.map X_enc,
            let μ_P := μ.restrict S_nP
            ((μ_r.map (fun ω => (X_enc ω, ω))).condKernel x_c) ≪
              ((μ_P.map (fun ω => (X_enc ω, ω))).condKernel x_c) := by
          have hμr_acP : μ_r ≪ μ.restrict S_nP := by
            have h1 : μ_r ≪ μ.restrict S_nA := Measure.restrict_mono inter_subset_left le_rfl
            have h2 : μ.restrict S_nA = μ.restrict S_nP := Measure.restrict_congr_set hSn_ae
            exact h2 ▸ h1
          exact (ae_condKernel_ac_of_ac hμr_acP hXm).2
        have hκX_law_poc : ∀ᵐ x_c ∂(μ.restrict S_nP).map X_enc,
            let w_P := (decodeCursorCode (x_c.2 (Fin.last n))).2.1
            ((((μ.restrict S_nP).map (fun ω => (X_enc ω, ω))).condKernel x_c).map (fun ω => (pocCodeN k p s R_inp_s n ω).2)) =
              w_P.field k :=
          condKernel_map_eq_of_pocStep_fresh hk hp hend hreq hsamp hRm n (hPoc_fresh n).1
        -- Apply `ae_of_tower_disintegrate` on `(μ_r, Z_enc, X_enc)` with `B_Z(z_c)` (`FixedPolySamples w_A` + `G_id` or `GoodR` + `ae_trace_ne_bad_and_marks w_A`)
        -- and `B_X(x_c)` (`PocketPolySamples w_P` + `G_id` or `G₀` + `ae_trace_ne_bad_and_marks w_P`)!
        have h41 : N4_6.Launch41 k := fun N A B hN hA hB hAB => (IGBlueprint.n4_1 k hk.1).1 N A B hN hA hB hAB
        obtain ⟨G_int, hGint_m, hGint⟩ := N6_4.exists_interior_graphs hk.1 h41 s
        -- Construct fiberwise full-measure events `B_Z z_c` (for fixed `w_A`) and `B_X x_c` (for fixed `(M, w_P)`):
        -- When `n = 0`, `w_A = ambientWord p k s` is fixed and we use `opening_two_angle_trace_sub (sd := s)`;
        -- when `n ≥ 1`, `q_n` is conformal at `0` with `∀ d, w_P.cum d 0 = w_A.cum d 0` and we use `opening_prefix_match_at_zero_inv`!
        exact ae_match_step_of_tower_disintegrate hk hp hend hreq hopp hsamp hRm hReq hμ_prob hμ_ac
          hAmb_term_μ hPoc_term hcp_n hΦn_m hdet_r hmapZ_ac hκZ_ac hκZ_law_ν hκX_ac_poc hκX_law_poc h41 G_int hGint_m hGint
      -- Combine `hEmatch_rdy` (`w_A.ready`) with `stepCoupling_connect` (`¬ w_A.ready`) to get `StepPocketCoupling (n + 1)` `μ`-a.s.!
      have hcp_n1 : ∀ᵐ z ∂μ,
          let c_A := ambCursor p k s z.2 (n + 1)
          let c_P := (Cursor.step k s)^[n + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident z.1 s.sign)) (H_poc z))
          StepPocketCoupling k s z.1 (n + 1) c_A c_P := by
        rw [ae_restrict_iff' hSrdy_m] at hEmatch_rdy
        filter_upwards [hcp_n, hAmb_term_μ, hAmb_geom_μ, hPoc_term, hEmatch_rdy] with
          z hcp ⟨hAinv, -⟩ hAinj ⟨hMs, hMh, hMf, -, hPinv, -⟩ hEm
        set c_A := ambCursor p k s z.2 n
        set c_P := (Cursor.step k s)^[n] (Cursor.beginPass k s ((p.wall s).inSide (incident z.1 s.sign)) (H_poc z))
        have hstA : ambCursor p k s z.2 (n + 1) = c_A.step k s := Function.iterate_succ_apply' _ n _
        have hstP : (Cursor.step k s)^[n + 1] (Cursor.beginPass k s ((p.wall s).inSide (incident z.1 s.sign)) (H_poc z)) =
            c_P.step k s := Function.iterate_succ_apply' _ n _
        rw [hstA, hstP]
        by_cases hdn : c_A.done = true
        · have hdnP : c_P.done = true := hcp.done_eq.symm.trans hdn
          rw [Cursor.step, if_pos hdn, Cursor.step, if_pos hdnP]
          exact ⟨hcp.done_eq, hcp.past_eq, hcp.past_trace_sub_P, fun h => absurd (hdn.symm.trans h) (by decide)⟩
        · have hdfA : c_A.done = false := Bool.eq_false_iff.2 hdn
          have hdfP : c_P.done = false := hcp.done_eq.symm.trans hdfA
          by_cases hrdyA : c_A.w.ready
          · -- Active step: deduce `b.path.map q_n.chart = a.path` from `z ∈ E_match` + injectivity of `c_A.chart` + `hcomm`!
            have hrdyP : c_P.w.ready := by
              obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hcum0, -⟩ := hcp.active_conj hdfA
              refine ⟨(hPinv n).2.2.2.2.1, fun hth => ?_⟩
              rw [N15_1.threshold_iff_cum] at hth
              have hoppP0 : -2 < c_P.w.cum s.opp 0 := by have := (hPinv n).2.2.2.2.2.1 0 le_rfl; unfold avoid at this; linarith [hk.1]
              have hA0 : -2 < c_A.w.cum s 0 := by
                by_contra hle; push_neg at hle
                exact hrdyA.2 ((N15_1.threshold_iff_cum _).2 (by cases s <;> [exact Or.inl hle; exact Or.inr hle]))
              cases s with
              | left => rcases hth with hL | hR <;> linarith [hcum0]
              | right => rcases hth with hL | hR <;> linarith [hcum0]
            have hz_rdy : z ∈ S_rdy := ⟨(hAinv n).1.trans hdfA, (hAinv n).2.1.symm ▸ hrdyA⟩
            have hU_eq : (c_A.step k s).past = ((c_P.step k s).past).map (incident z.1 s.sign).chart := by
              have h1 := hEm hz_rdy
              rw [(hAinv (n + 1)).2.2.2.1, hstA, (hPinv (n + 1)).2.2.2.1, hstP] at h1
              obtain ⟨hspM, hqM, -, -, -, -, -, -, -⟩ := incident_side_of_free hMs hMh hMf
              have hwc : ∀ ζ : N42_1ChartRead.K, wallChart s z.1 ζ = (incident z.1 s.sign).chart ζ := fun ζ => by
                have := N3_2.wallChart_spec hspM ζ.2; rwa [N3_2.fill_at _ ζ.2] at this
              have hstep_sub : ((c_P.step k s).past).trace ⊆ closure half := by
                have hpastP' : (c_P.step k s).past = c_P.past.join ((sampleStage (k, c_P.w, c_P.h)).path.map c_P.chart) := by
                  rw [Cursor.step, if_neg (by rw [hdfP]; decide), if_pos hrdyP]; unfold Cursor.activeStep; split_ifs <;> rfl
                obtain ⟨hgb', -, -, -, -⟩ := (hPinv n).2.2.2.2.2.2.2.2.2.2.2 hdfP hrdyP
                rw [hpastP', N42_1JoinGeometry.trace_join (by
                  rw [(hPinv n).2.2.2.2.2.2.2.2.2.2.1 hdfP,
                    start_map_of_continuousOn isClosed_closure.isCompact (stage_path_trace_sub_closure_half hgb'.1)
                      (hPinv n).2.2.2.2.2.2.2.1, stage_path_start_eq_zero hgb'.1])]
                exact union_subset hcp.past_trace_sub_P
                  ((N4_1.trace_map_compact isClosed_closure.isCompact (stage_path_trace_sub_closure_half hgb'.1)
                    (hPinv n).2.2.2.2.2.2.2.1).trans (image_subset_iff.2 (hPinv n).2.2.2.2.2.2.2.2.1))
              rw [h1, N42_1RecordOperations.mapCurve_eq hqM.2.2.2.2.1.1.1.2 hwc hstep_sub]
            obtain ⟨hga, hsa, hposa, hopp_a, hfin_a⟩ := (hAinv n).2.2.2.2.2.2.2.2.2.2.2 hdfA hrdyA
            obtain ⟨hgb, hsb, hposb, hopp_b, hfin_b⟩ := (hPinv n).2.2.2.2.2.2.2.2.2.2.2 hdfP hrdyP
            refine stepCoupling_active hk hMs hMh hMf (hAinv n).2.2.2.2.1 (hPinv n).2.2.2.2.1
              (hAinv n).2.2.2.2.2.1 (hPinv n).2.2.2.2.2.1
              (hAinv n).2.2.2.2.2.2.2.1 (hAinv n).2.2.2.2.2.2.2.2.1
              (hPinv n).2.2.2.2.2.2.2.1 (hPinv n).2.2.2.2.2.2.2.2.1
              ((hAinv n).2.2.2.2.2.2.2.2.2.2.1 hdfA) ((hPinv n).2.2.2.2.2.2.2.2.2.2.1 hdfP)
              hcp hdfA hrdyA hrdyP hga hsa hposa hopp_a
              (fun htop => by
                obtain ⟨h1, h2, h3⟩ := hfin_a htop
                have hord' : ((sampleStage (k, c_A.w, c_A.h)).reword c_A.w _).ordered := by
                  have := (hAinv (n + 1)).2.2.2.2.1
                  rw [hstA, Cursor.step, if_neg (by rw [hdfA]; decide), if_pos hrdyA] at this
                  unfold Cursor.activeStep at this; simpa [htop] using this
                exact ⟨h1, hord', h2, h3⟩)
              hgb hsb hposb hopp_b
              (fun htop => by
                obtain ⟨h1, h2, h3⟩ := hfin_b htop
                have hord' : ((sampleStage (k, c_P.w, c_P.h)).reword c_P.w _).ordered := by
                  have := (hPinv (n + 1)).2.2.2.2.1
                  rw [hstP, Cursor.step, if_neg (by rw [hdfP]; decide), if_pos hrdyP] at this
                  unfold Cursor.activeStep at this; simpa [htop] using this
                exact ⟨h1, hord', h2, h3⟩)
              (fun q_n M_n _ _ _ hqn _ _ _ _ hcomm => ?_)
            -- Cancel `c_A.past.join` and injective `c_A.chart` from `hU_eq` to get `b.path.map q_n.chart = a.path`!
            have hK : IsCompact (closure half) := isClosed_closure.isCompact
            obtain ⟨-, hqM, -, -, -, -, -, -, -⟩ := incident_side_of_free hMs hMh hMf
            have hpastA' : (c_A.step k s).past = c_A.past.join ((sampleStage (k, c_A.w, c_A.h)).path.map c_A.chart) := by
              rw [Cursor.step, if_neg (by rw [hdfA]; decide), if_pos hrdyA]; unfold Cursor.activeStep; split_ifs <;> rfl
            have hpastP' : (c_P.step k s).past = c_P.past.join ((sampleStage (k, c_P.w, c_P.h)).path.map c_P.chart) := by
              rw [Cursor.step, if_neg (by rw [hdfP]; decide), if_pos hrdyP]; unfold Cursor.activeStep; split_ifs <;> rfl
            rw [hpastA', hpastP', map_join_eq hK hcp.past_trace_sub_P
              ((N4_1.trace_map_compact hK (stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hgb))
                (hPinv n).2.2.2.2.2.2.2.1).trans (image_subset_iff.2 (hPinv n).2.2.2.2.2.2.2.2.1))
              hqM.2.2.2.2.1.1.1.2 (by
                rw [(hPinv n).2.2.2.2.2.2.2.2.2.2.1 hdfP,
                  start_map_of_continuousOn hK (stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hgb))
                    (hPinv n).2.2.2.2.2.2.2.1, stage_path_start_eq_zero (N4_6Gen.generated_of_mem hgb)]),
              ← hcp.past_eq,
              N17_2Chart.map_map hK hK (stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hgb))
                (hPinv n).2.2.2.2.2.2.2.1 (hPinv n).2.2.2.2.2.2.2.2.1 hqM.2.2.2.2.1.1.1.2,
              ← N17_2Chart.map_congr (stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hgb))
                (fun ζ hζ => hcomm (stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hgb) hζ)),
              ← N17_2Chart.map_map hK hK (stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hgb))
                hqn.2.2.2.2.1.1.1.2 (fun _ hζ => pocket_image_sub_closure hqn (mem_image_of_mem _ hζ))
                (hAinv n).2.2.2.2.2.2.2.1] at hU_eq
            have hmap_eq := N1_1.join_right_unique hU_eq
            exact (map_injective_on hK (stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hga))
              ((N4_1.trace_map_compact hK (stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hgb)) hqn.2.2.2.2.1.1.1.2).trans
                (image_subset_iff.2 fun _ hζ => pocket_image_sub_closure hqn (mem_image_of_mem _ hζ)))
              (hAinv n).2.2.2.2.2.2.2.1 (hAinj n hdfA) hmap_eq).symm
          · exact (stepCoupling_connect hk hMs hMh hMf (hAinv n).2.2.2.2.1 (hPinv n).2.2.2.2.1
              (hAinv n).2.2.2.2.2.1 (hPinv n).2.2.2.2.2.1
              (hAinv n).2.2.2.2.2.2.2.1 (hAinv n).2.2.2.2.2.2.2.2.1
              (hPinv n).2.2.2.2.2.2.2.1 (hPinv n).2.2.2.2.2.2.2.2.1
              ((hAinv n).2.2.2.2.2.2.2.2.2.2.1 hdfA) ((hPinv n).2.2.2.2.2.2.2.2.2.2.1 hdfP)
              hcp hdfA hrdyA).2
      -- Produce Borel `Φ_{n+1}` via `stepCoupling_det_next` + `exists_measurable_factor_of_ae_det`!
      refine ⟨hcp_n1, ?_⟩
      let Z1 : Curve × HField → (Fin (n + 2) → CursorCodeSB) :=
        fun z i => encodeCursorCode (ambHistCode p k s (n + 1) z.2 i)
      let X1 : Curve × HField → Curve × (Fin (n + 2) → CursorCodeSB) :=
        fun z => (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s (n + 1) z i))
      have hZ1m : Measurable Z1 :=
        measurable_pi_lambda _ fun i => measurable_encodeCursorCode.comp
          ((measurable_pi_apply i).comp ((measurable_ambHistCode p s hsamp (n + 1)).comp measurable_snd))
      have hX1m : Measurable X1 :=
        measurable_fst.prodMk (measurable_pi_lambda _ fun i => measurable_encodeCursorCode.comp
          ((measurable_pi_apply i).comp (measurable_pocHistCode p s hsamp hRm (n + 1))))
      have hdet_n1 : ∃ E : Set (Curve × HField), μ Eᶜ = 0 ∧
          ∀ z₁ ∈ E, ∀ z₂ ∈ E, X1 z₁ = X1 z₂ → Z1 z₁ = Z1 z₂ := by
        have hae_E : ∀ᵐ z ∂μ,
            (z.1.Simple ∧ halfChord z.1 ∧ Disjoint z.1.realTrace s.ray) ∧
            (fun i => encodeCursorCode (ambHistCode p k s n z.2 i)) =
              Φ_n (z.1, fun i => encodeCursorCode (pocHistCode k p s R_inp_s n z i)) ∧
            ((ambCodeN p k s n z.2).1.2.2.1 = (ambCursor p k s z.2 n).done ∧
              (ambCodeN p k s n z.2).1.2.1 = (ambCursor p k s z.2 n).w ∧
              (ambCodeN p k s n z.2).2 = (ambCursor p k s z.2 n).h ∧
              (ambCodeN p k s n z.2).1.2.2.2 = (ambCursor p k s z.2 n).past ∧
              ContinuousOn (ambCursor p k s z.2 n).chart (closure half) ∧
              InjOn (ambCursor p k s z.2 n).chart (closure half) ∧
              (∀ ζ : N42_1ChartRead.K, (ambCodeN p k s n z.2).1.1 ζ = (ambCursor p k s z.2 n).chart ζ) ∧
              ((ambCursor p k s z.2 n).done = false → (ambCursor p k s z.2 n).w.ready →
                (sampleStage (k, (ambCursor p k s z.2 n).w, (ambCursor p k s z.2 n).h)) ∈ N4_6Gen.Gen)) ∧
            ((ambCodeN p k s (n + 1) z.2).1.2.2.2 =
              ((pocCodeN k p s R_inp_s (n + 1) z).1.2.2.2).map (incident z.1 s.sign).chart) ∧
            ((ambCodeN p k s n z.2).1.2.2.1 = false → (ambCodeN p k s n z.2).1.2.1.ready →
              (ambCodeN p k s (n + 1) z.2).1.2.2.2 =
                (ambCursor p k s z.2 n).past.join
                  ((sampleStage (k, (ambCursor p k s z.2 n).w, (ambCursor p k s z.2 n).h)).path.map (ambCursor p k s z.2 n).chart)) := by
          filter_upwards [hPoc_term, hΦn_ae, hAmb_term_μ, hAmb_geom_μ, hcp_n1] with
            z ⟨hMs, hMh, hMf, -, hPinv, -⟩ hΦz ⟨hAinv, -⟩ hAinj hcp1
          refine ⟨⟨hMs, hMh, hMf⟩, hΦz,
            ⟨(hAinv n).1, (hAinv n).2.1, (hAinv n).2.2.1, (hAinv n).2.2.2.1,
              (hAinv n).2.2.2.2.2.2.2.1, ?_, (hAinv n).2.2.2.2.2.2.2.2.2.1,
              fun hdf hrdy => ((hAinv n).2.2.2.2.2.2.2.2.2.2.2 hdf hrdy).1⟩,
            by rw [(hAinv (n + 1)).2.2.2.1, (hPinv (n + 1)).2.2.2.1]; exact hcp1.past_eq,
            fun hdf hrdy => by
              rw [(hAinv (n + 1)).2.2.2.1, Function.iterate_succ_apply' _ n _, Cursor.step,
                if_neg (by rw [← (hAinv n).1, hdf]; decide), if_pos ((hAinv n).2.1 ▸ hrdy)]
              unfold Cursor.activeStep; split_ifs <;> rfl⟩
          · by_cases hdf : (ambCursor p k s z.2 n).done = false
            · exact hAinj n hdf
            · -- If `done = true`, chart was last updated at the first step `m ≤ n` where `done = false`, which is also injective!
              exact ambCursor_chart_injOn_all hk (fun j => ⟨(hAinv j).2.2.2.2.1, (hAinv j).2.2.2.2.2.1, (hAinv j).2.2.2.2.2.2.2.2.2.2.2⟩) n
        refine ⟨_, ae_iff.1 hae_E, fun z₁ hz₁ z₂ hz₂ hXeq => ?_⟩
        have hXeq_dec : (z₁.1, pocHistCode k p s R_inp_s (n + 1) z₁) = (z₂.1, pocHistCode k p s R_inp_s (n + 1) z₂) := by
          ext
          · exact congrArg Prod.fst hXeq
          · funext i
            have h1 := congrFun (congrArg Prod.snd hXeq) i
            have h2 := congrArg decodeCursorCode h1
            simpa only [decode_encodeCursorCode] using h2
        have hprev_eq : ambHistCode p k s n z₁.2 = ambHistCode p k s n z₂.2 := by
          have h1 : (fun i : Fin (n + 1) => encodeCursorCode (ambHistCode p k s n z₁.2 i)) =
              (fun i : Fin (n + 1) => encodeCursorCode (ambHistCode p k s n z₂.2 i)) := by
            rw [hz₁.2.1, hz₂.2.1]
            congr 1; ext
            · exact congrArg Prod.fst hXeq
            · funext i; exact congrFun (congrArg Prod.snd hXeq) i.castSucc
          funext i
          have := congrArg decodeCursorCode (congrFun h1 i)
          simpa only [decode_encodeCursorCode] using this
        have hres := stepCoupling_det_next hz₁.1 hprev_eq hz₁.2.2.1 hz₂.2.2.1 hz₁.2.2.2.1 hz₂.2.2.2.1
          hz₁.2.2.2.2 hz₂.2.2.2.2 hXeq_dec
        funext i; exact congrArg encodeCursorCode (congrFun hres i)
      exact exists_measurable_factor_of_ae_det μ hX1m hZ1m hdet_n1
  -- 5. Evaluate at `n = ambTermBound p s` to get `U_code =ᵐ[μ] U_poc`, and conclude `comparison2`!
  have hU_ae_eq : U_code =ᵐ[μ] U_poc := by
    filter_upwards [(hind (ambTermBound p s)).1, hAmb_term_μ, hPoc_term] with
      z hcp ⟨hAinv, -, harcA⟩ ⟨hMs, hMh, hMf, -, hPinv, -, harcP⟩
    dsimp only [U_code, U_poc]
    obtain ⟨hspM, hqM, -, -, -, -, -, -, -⟩ := incident_side_of_free hMs hMh hMf
    have hwc : ∀ ζ : N42_1ChartRead.K, wallChart s z.1 ζ = (incident z.1 s.sign).chart ζ := fun ζ => by
      have := N3_2.wallChart_spec hspM ζ.2; rwa [N3_2.fill_at _ ζ.2] at this
    rw [← harcP, (hPinv (ambTermBound p s)).2.2.2.1,
      N42_1RecordOperations.mapCurve_eq hqM.2.2.2.2.1.1.1.2 hwc hcp.past_trace_sub_P,
      ← hcp.past_eq, ← (hAinv (ambTermBound p s)).2.2.2.1]
    exact harcA.symm.trans (by unfold ambArc; rw [(hAinv (ambTermBound p s)).2.2.2.1])
  exact N14_3Strict.given_congr_ae hG_poc_arc (Eventually.of_forall fun _ => rfl) hU_ae_eq.symm (Eventually.of_forall fun _ => rfl)

/-! ### 4. Discharge of `UpExchangeOppPosAt k` -/

/-- **Complete discharge of `UpExchangeOppPosAt k`** from exact `N7_2At k` and `N7_3At k`!
Combines `comparison1` and `comparison2` via `joint_eq_of_fst_and_given`. -/
theorem upExchangeOppPos_of_n7_2_n7_3 {k : ℝ} (hk : ordinary k)
    (h72 : N7_2At k) (h73 : N7_3At k) : UpExchangeOppPosAt k := by
  intro p s hp hend hreq hopp u_rem J_up hJ_up hJ_fst hJ_given qU
  have hsamp : Sampler sampleStage := (h73 s (p.wall s) (hp.1 s)).1
  set U_code : Curve × HField → Curve := fun z => ambArcCode p k s z.2
  have hUm : Measurable U_code := (measurable_ambArcCode p s hsamp).comp measurable_snd
  obtain ⟨hRP_prob, hRP_fst, -⟩ := restrictedPaired_prob_and_fst hk hp hend (h72 p hp)
  haveI : IsProbabilityMeasure (restrictedPaired p k) := hRP_prob
  haveI : IsProbabilityMeasure J_up := hJ_up
  set J_amb : Measure (Curve × Curve) := (restrictedPaired p k).map (fun z => (z.1, U_code z))
  haveI : IsProbabilityMeasure J_amb :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk hUm).aemeasurable).2 inferInstance
  have hJamb_fst : J_amb.map Prod.fst = p.ordinaryLaw k := by
    rw [Measure.map_map measurable_fst (measurable_fst.prodMk hUm)]; exact hRP_fst
  have hJamb_given : Given J_amb Prod.fst Prod.snd (fun M => (bufferedWalks k s (p.wall s) M).map Prod.fst) := by
    have h2 := comparison2 hk hp hend hreq hopp h72 h73
    have h1 : ∀ A B, MeasurableSet A → MeasurableSet B →
        J_amb {q : Curve × Curve | q.1 ∈ A ∧ q.2 ∈ B} =
          ∫⁻ M in A, (bufferedWalks k s (p.wall s) M).map Prod.fst B ∂J_amb.map Prod.fst := fun A B hA hB => by
      rw [Measure.map_apply (measurable_fst.prodMk hUm) ((measurable_fst hA).inter (measurable_snd hB))]
      have hpre : (fun z : Curve × HField => (z.1, U_code z)) ⁻¹' {q | q.1 ∈ A ∧ q.2 ∈ B} =
          {z | z.1 ∈ A ∧ U_code z ∈ B} := rfl
      rw [hpre, h2.2.2.2.2 A B hA hB, hJamb_fst, hRP_fst]
    refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable,
      hJamb_fst.symm ▸ hRP_fst ▸ h2.2.2.1, hJamb_fst.symm ▸ hRP_fst ▸ h2.2.2.2.1, h1⟩
  have hJ_eq : J_up = J_amb :=
    joint_eq_of_fst_and_given (hJ_fst.trans hJamb_fst.symm) hJ_given hJamb_given
  obtain ⟨hU_ae, hG_c1⟩ := comparison1 hk hp hend hreq hopp h72 h73
  rw [hJ_eq]
  have hJamb_snd : J_amb.map Prod.snd = (restrictedPaired p k).map U_code := by
    rw [Measure.map_map measurable_snd (measurable_fst.prodMk hUm)]; rfl
  refine ⟨hJamb_snd ▸ hU_ae, ?_⟩
  refine ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable,
    hJamb_snd.symm ▸ hG_c1.2.2.1, hJamb_snd.symm ▸ hG_c1.2.2.2.1, fun A B hA hB => ?_⟩
  rw [Measure.map_apply (measurable_fst.prodMk hUm) ((measurable_snd hA).inter (measurable_fst hB))]
  have hpre : (fun z : Curve × HField => (z.1, U_code z)) ⁻¹' {q | q.2 ∈ A ∧ q.1 ∈ B} =
      {z | U_code z ∈ A ∧ z.1 ∈ B} := rfl
  rw [hpre, hG_c1.2.2.2.2 A B hA hB, hJamb_snd]

/-! ### 5. Complete Discharge of `UpPassExchange k physRemaining` -/

/-- **MASTER THEOREM OF MODULE 36 (`upPassExchange_of_n7_2_n7_3`)**:
discharges the ENTIRE `UpPassExchange k physRemaining` interface from exact frozen `N7_2At k`
and `N7_3At k` ALONE (zero extra axioms, zero `sorry`)! -/
theorem upPassExchange_of_n7_2_n7_3 {k : ℝ} (hk : ordinary k)
    (h72 : N7_2At k) (h73 : N7_3At k) : UpPassExchange k physRemaining := by
  have hOpp : UpExchangeOppPosAt k := upExchangeOppPos_of_n7_2_n7_3 hk h72 h73
  have hUpAt : UpExchangeAt k := upExchange_of_oppPos hk h72 h73 hOpp
  refine ⟨fun p s hp he hs => sideKernel_ok_of_n7_2_n7_3 hk hp he hs h72 h73,
    fun p s hp he hs J_up hJ_up hJ_fst hJ_given => ?_,
    fun p s hp he hone J₁ hJ₁P hJ₁fst hG₁ hG_U =>
      down_fiber_oneWall_of_n7_2_n7_3 hk hp he hone h72 h73 J₁ hJ₁P hJ₁fst hG₁ hG_U,
    fun p hp he hone J hJP hJfst hGK =>
      twoWall_orderB_of_up_exchange hk hp he hone h72 h73 hUpAt J hJP hJfst hGK⟩
  -- Upgrade `hUpAt` regularity clauses to `bottom = 0`, `top = 0`, and nonnegative-wall → zero-remaining!
  obtain ⟨hU_ae, hG_rev⟩ := hUpAt p s hp he hs J_up hJ_up hJ_fst hJ_given
  refine ⟨?_, hG_rev⟩
  filter_upwards [hU_ae] with U ⟨hUs, hUh, hUopp, huv, hud, hunp, hdesc, hpUv, hpUe⟩
  have hu_ends : (physRemaining s (p.wall s) U).endsOK := by
    have h1 := hpUe s (Profile.afterUp_required_iff.2 hs)
    simpa [Profile.afterUp] using h1
  have hbot0 : (physRemaining s (p.wall s) U).bottom = 0 :=
    le_antisymm (Wall.val_zero huv ▸ hunp 0 le_rfl) hu_ends.1
  have htop0 : (physRemaining s (p.wall s) U).top = 0 := by
    let M_top : ℝ := 1 + ∑ i : (physRemaining s (p.wall s) U).Idx, (physRemaining s (p.wall s) U).pos i
    have hM0 : 0 ≤ M_top := by dsimp [M_top]; linarith [Finset.sum_nonneg fun i _ => (huv.2 i).le]
    have hval : (physRemaining s (p.wall s) U).val M_top = (physRemaining s (p.wall s) U).top := by
      unfold Wall.val Wall.top; congr 1
      refine Finset.sum_congr rfl fun i _ => if_pos ?_
      have hle := Finset.single_le_sum (fun j _ => (huv.2 j).le) (Finset.mem_univ i)
      dsimp [M_top]; linarith
    exact le_antisymm (hval ▸ hunp M_top hM0) hu_ends.2
  refine ⟨hUs, hUh, hUopp, huv, hbot0, htop0, hunp, fun hnonneg x hx => ?_⟩
  -- When `∀ y ≥ 0, 0 ≤ (p.wall s).val y`, `physDescribes` forces `(u_rem U).val = 0` off a finite set, hence everywhere by right-continuity!
  have hzero_off : ∀ y : ℝ, 0 < y → (∀ i : (physRemaining s (p.wall s) U).Idx, y ≠ (physRemaining s (p.wall s) U).pos i) →
      (physRemaining s (p.wall s) U).val y = 0 := fun y hy hnm => by
    have hle0 : (physRemaining s (p.wall s) U).val y ≤ 0 := hunp y hy.le
    have hge0 : 0 ≤ (physRemaining s (p.wall s) U).val y := by
      have hsy : s.sign * y ∈ s.ray := by show 0 < s.sign * (s.sign * y); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hy
      have habs : |s.sign * y| = y := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hy]
      rcases hdesc.2.2 (s.sign * y) hsy (by intro i; rwa [habs]) with ⟨-, h0⟩ | ⟨z, hz, -, hval_eq⟩
      · rw [habs] at h0; exact h0.ge
      · rw [habs] at hval_eq; rw [hval_eq]; exact hnonneg |z| (abs_nonneg z)
    exact le_antisymm hle0 hge0
  -- Choose `δ > 0` with no step positions in `(x, x + δ]`, so `val x = val (x + δ/2) = 0`!
  let S_gt : Finset ℝ := (Finset.univ.image (physRemaining s (p.wall s) U).pos).filter (fun r => x < r)
  obtain ⟨δ, hδ, hno_step⟩ : ∃ δ > 0, ∀ i : (physRemaining s (p.wall s) U).Idx,
      (physRemaining s (p.wall s) U).pos i ≤ x ∨ x + δ < (physRemaining s (p.wall s) U).pos i := by
    by_cases hne : S_gt.Nonempty
    · set m := S_gt.min' hne
      have hm_gt : x < m := (Finset.mem_filter.1 (Finset.min'_mem S_gt hne)).2
      refine ⟨(m - x) / 2, half_pos (sub_pos.2 hm_gt), fun i => ?_⟩
      by_cases hle : (physRemaining s (p.wall s) U).pos i ≤ x
      · exact Or.inl hle
      · right
        have hmem : (physRemaining s (p.wall s) U).pos i ∈ S_gt :=
          Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), not_le.1 hle⟩
        have hle_m : m ≤ (physRemaining s (p.wall s) U).pos i := Finset.min'_le S_gt _ hmem
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun i => Or.inl ?_⟩
      by_contra hgt; push_neg at hgt
      have : (physRemaining s (p.wall s) U).pos i ∈ S_gt :=
        Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hgt⟩
      rw [hne] at this; exact Finset.notMem_empty _ this
  have hval_eq : (physRemaining s (p.wall s) U).val x = (physRemaining s (p.wall s) U).val (x + δ / 2) := by
    unfold Wall.val; congr 1
    refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => hle.trans (by linarith), fun hle => ?_⟩ rfl rfl
    rcases hno_step i with h1 | h2
    · exact h1
    · linarith
  rw [hval_eq]
  exact hzero_off (x + δ / 2) (by linarith) fun i hi => by
    rcases hno_step i with h1 | h2 <;> linarith

end IGBlueprint.Lib.N7_4
