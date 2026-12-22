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

/-!
# Node 7.4: The pocket cursor: fresh fields and termination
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

/-- Standard Borel encoding of `CursorCode` (`C(K, Sph) × WordCode × Bool × Curve`). -/
abbrev CursorCodeSB := C(N42_1ChartRead.K, Sph) × N42_1OutwardCode.WordCode × Bool × Curve

instance : StandardBorelSpace CursorCodeSB := by
  letI : StandardBorelSpace N42_1OutwardCode.WordCode :=
    StandardBorelSpace.prod
  exact StandardBorelSpace.prod

def encodeCursorCode (c : CursorCode) : CursorCodeSB :=
  (c.1, N42_1OutwardCode.encodeWord c.2.1, c.2.2.1, c.2.2.2)

def decodeCursorCode (c : CursorCodeSB) : CursorCode :=
  (c.1, N42_1OutwardCode.decodeWord c.2.1, c.2.2.1, c.2.2.2)

theorem measurable_encodeCursorCode : Measurable encodeCursorCode :=
  measurable_fst.prodMk ((N42_1OutwardCode.measurable_encodeWord.comp measurable_snd.fst).prodMk
    (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd))

theorem measurable_decodeCursorCode : Measurable decodeCursorCode :=
  measurable_fst.prodMk ((N42_1OutwardCode.measurable_decodeWord.comp measurable_snd.fst).prodMk
    (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd))

theorem decode_encodeCursorCode (c : CursorCode) : decodeCursorCode (encodeCursorCode c) = c := by
  rcases c with ⟨ch, w, d, u⟩
  simp [encodeCursorCode, decodeCursorCode, N42_1OutwardCode.decode_encodeWord]

theorem given_map_prod_snd {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {ξ : Ω → X} {η : Ω → Y} {K : X → Measure Y} {f : X × Y → Z} (hf : Measurable f)
    (hG : Given P ξ η K) :
    Given P ξ (fun ω => f (ξ ω, η ω)) (fun x => (K x).map (fun y => f (x, y))) := by
  refine ⟨hG.1, hf.comp_aemeasurable (hG.1.prodMk hG.2.1), ?_, ?_, fun A B hA hB => ?_⟩
  · exact aemeasurable_kernel_map_prod hG.2.2.1 hG.2.2.2.1 hf
  · filter_upwards [hG.2.2.2.1] with x hx
    haveI := hx
    exact (Measure.isProbabilityMeasure_map_iff (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable).2 inferInstance
  · have hm_x : ∀ x, Measurable (fun y => f (x, y)) := fun x => hf.comp (measurable_const.prodMk measurable_id)
    have hpre : {ω | ξ ω ∈ A ∧ f (ξ ω, η ω) ∈ B} = (fun ω => (ξ ω, η ω)) ⁻¹' ((A ×ˢ univ) ∩ f ⁻¹' B) := by
      ext ω; simp
    obtain ⟨κ, hκ, hκK, hcomp_eq⟩ := N1_1.map_pair_eq_compProd hG
    change _ = ∫⁻ ω in ξ ⁻¹' A, ((K (ξ ω)).map fun y => f (ξ ω, y)) B ∂P
    have hg : AEMeasurable (fun x => ((K x).map fun y => f (x, y)) B) (P.map ξ) :=
      (Measure.measurable_coe hB).comp_aemeasurable (aemeasurable_kernel_map_prod hG.2.2.1 hG.2.2.2.1 hf)
    have hre : (∫⁻ ω in ξ ⁻¹' A, ((K (ξ ω)).map fun y => f (ξ ω, y)) B ∂P)
        = ∫⁻ x in A, ((K x).map fun y => f (x, y)) B ∂(P.map ξ) := by
      rw [Measure.restrict_map_of_aemeasurable hG.1 hA, lintegral_map' _ hG.1.restrict]
      exact (Measure.restrict_map_of_aemeasurable hG.1 hA ▸ hg.restrict)
    rw [hre]
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hG.1.prodMk hG.2.1) ((hA.prod MeasurableSet.univ).inter (hf hB)),
      hcomp_eq, Measure.compProd_apply ((hA.prod MeasurableSet.univ).inter (hf hB)), ← lintegral_indicator hA]
    refine lintegral_congr_ae ?_
    filter_upwards [hκK] with x hx
    by_cases hA' : x ∈ A
    · rw [Set.indicator_of_mem hA', Measure.map_apply (hm_x x) hB, hx]
      congr 1; ext y; simp [hA']
    · rw [Set.indicator_of_notMem hA']
      have : Prod.mk x ⁻¹' ((A ×ˢ (univ : Set Y)) ∩ f ⁻¹' B) = ∅ := by ext y; simp [hA']
      rw [this, measure_empty]

theorem inSide_valid_and_val_of_free {u : Wall} (hu : u.valid) {s : Side} {M : Curve}
    (hMs : M.Simple) (hMh : halfChord M) (hMf : Disjoint M.realTrace s.ray) :
    (u.inSide (incident M s.sign)).valid ∧
    ∀ x ∈ s.ray, (u.inSide (incident M s.sign)).val |x| = u.val |(incident M s.sign).atReal x| := by
  obtain ⟨-, hq, hside, -, -, hent, hext, hbase, -⟩ := incident_side_of_free hMs hMh hMf
  exact inSide_valid_and_val hu hq hside hbase hent hext

/-- **Freshness at step 0**: on `restrictedPaired p k`, conditional on the middle curve, the shifted
pocket field has the law of the pass word of the `s`-side wall. -/
theorem pocket_zero_fresh {k : ℝ} {p : Profile} {s : Side} (hk : ordinary k) (hp : p.valid)
    (hend : p.endsOK) (hreq : p.required s) (h72 : N7_2At k)
    {R_inp_s : Curve × HField → HField} (hRm : Measurable R_inp_s)
    (hReq : ∀ M h, M.Simple → halfChord M → Disjoint M.realTrace s.ray →
      R_inp_s (M, h) = (incident M s.sign).inPocket k h) :
    Given (restrictedPaired p k) Prod.fst (fun z => shift (R_inp_s z) (-s.sign * (2 * lp k)))
      (fun M => (passWord k s ((p.wall s).inSide (incident M s.sign))).field k) := by
  set μ := restrictedPaired p k with hμ
  let H_poc : Curve × HField → HField := fun z => shift (R_inp_s z) (-s.sign * (2 * lp k))
  show Given μ Prod.fst H_poc
    (fun M => (passWord k s ((p.wall s).inSide (incident M s.sign))).field k)
  obtain ⟨hμ_prob, hμ_fst, -⟩ := restrictedPaired_prob_and_fst hk hp hend (h72 p hp)
  haveI : IsProbabilityMeasure μ := hμ_prob
  obtain ⟨-, -, -, -, hmid⟩ := ordinaryLaw_of_n7_2 hend (h72 p hp)
  have hH_m : Measurable H_poc := (N25_2.measurable_add_fld _).comp hRm
  haveI : IsProbabilityMeasure (paired k (p.actual k)) :=
    N4_5K.isProb_paired hk (Profile.actual_ready hk hp hend)
  obtain ⟨hmass_pos, hmass_lt, -, -⟩ := ordinaryLaw_of_n7_2 hend (h72 p hp)
  have hsurv := restrict_avoids_given hk hp hend hmass_pos hmass_lt
  have hG_surv : Given μ Prod.fst Prod.snd ((paired k (p.actual k)).condKernel) := hsurv.2.2.1
  have hG_f := given_map_prod_snd (f := H_poc) hH_m hG_surv
  refine N20_0.given_kernel_congr hG_f ?_
  rw [hμ_fst]
  filter_upwards [hsurv.2.2.2, hmid] with M hM ⟨hMh, hMs, hav⟩
  have hMf : Disjoint M.realTrace s.ray :=
    disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 s hreq) hx ⟨x, hxr, rfl⟩
  have hpm : p.isMiddle M := ⟨hMh, hMs, hav⟩
  obtain ⟨-, hqM, -⟩ := incident_side_of_free hMs hMh hMf
  have h1 := pocket_shifted_fieldLaw_eq_passWord hk.1 hp hpm hreq (hM.1 _ hqM)
  refine Eq.trans ?_ h1
  exact Measure.map_congr (Eventually.of_forall fun h => by
    show shift (R_inp_s (M, h)) (-s.sign * (2 * lp k)) =
      shift ((incident M s.sign).inPocket k h) (-s.sign * (2 * lp k))
    rw [hReq M h hMs hMh hMf])

/-- Pocket cursor code at step `n` for `(M, h)` (using `R_inp_s` for `q_M = incident M s.sign`). -/
def pocCodeN (k : ℝ) (p : Profile) (s : Side) (R_inp_s : Curve × HField → HField)
    (n : ℕ) (z : Curve × HField) : CursorCode × HField :=
  cursorCodeN k s n (inSideCode s (p.wall s, z.1), shift (R_inp_s z) (-s.sign * (2 * lp k)))

def pocHistCode (k : ℝ) (p : Profile) (s : Side) (R_inp_s : Curve × HField → HField)
    (n : ℕ) (z : Curve × HField) : Fin (n + 1) → CursorCode :=
  fun i => (pocCodeN k p s R_inp_s i.1 z).1

theorem measurable_pocCodeN {k : ℝ} (p : Profile) (s : Side) (hsamp : Sampler sampleStage)
    {R_inp_s : Curve × HField → HField} (hRm : Measurable R_inp_s) (n : ℕ) :
    Measurable (pocCodeN k p s R_inp_s n) :=
  (measurable_cursorCodeN s n hsamp).comp
    (((measurable_inSideCode s).comp (measurable_const.prodMk measurable_fst)).prodMk
      ((N25_2.measurable_add_fld _).comp hRm))

theorem measurable_pocHistCode {k : ℝ} (p : Profile) (s : Side) (hsamp : Sampler sampleStage)
    {R_inp_s : Curve × HField → HField} (hRm : Measurable R_inp_s) (n : ℕ) :
    Measurable (pocHistCode k p s R_inp_s n) :=
  measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pocCodeN p s hsamp hRm i.1)

/-- Pocket cursor freshness & geometry at every step `n` on `restrictedPaired p k`:
1. `pocStep_fresh`: conditional on `(z.1, pocHistCode n z)` on `{done = false}`, the active field
   `(pocCodeN n z).2` has exact law `w_P.field k`.
2. `pocCursor_ae_inv`: `restrictedPaired p k`-a.s., `pocCodeN` agrees with `(fun c : Cursor => c.step k s)^[n]`
   of `Cursor.beginPass`, preserves `w_P.ordered` and `∀ r ≥ 0, avoid k ≤ w_P.cum s.opp r`,
   satisfies `ambGoodStep` at every ready step, and terminates by `ambTermBound p s` with
   `past = upArcCode k s (inSideCode s (p.wall s, z.1), H_poc z)`. -/
theorem pocStep_fresh_and_terminates {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (h72 : N7_2At k) (h73 : N7_3At k)
    {R_inp_s : Curve × HField → HField} (hRm : Measurable R_inp_s)
    (hReq : ∀ M h, M.Simple → halfChord M → Disjoint M.realTrace s.ray →
      R_inp_s (M, h) = (incident M s.sign).inPocket k h) :
    let μ := restrictedPaired p k
    let H_poc : Curve × HField → HField := fun z => shift (R_inp_s z) (-s.sign * (2 * lp k))
    (∀ n : ℕ,
      let S_n : Set (Curve × HField) := {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}
      Given (μ.restrict S_n) (fun z => (z.1, pocHistCode k p s R_inp_s n z))
        (fun z => (pocCodeN k p s R_inp_s n z).2)
        (fun x => (x.2 (Fin.last n)).2.1.field k) ∧
      (∀ᵐ z ∂μ, z ∈ S_n → (pocCodeN k p s R_inp_s n z).1.2.1.ordered)) ∧
    (∀ᵐ z ∂μ,
      let q_M := incident z.1 s.sign
      let u_M := (p.wall s).inSide q_M
      let c_P : ℕ → Cursor := fun n => (fun c : Cursor => c.step k s)^[n] (Cursor.beginPass k s u_M (H_poc z))
      z.1.Simple ∧ halfChord z.1 ∧ Disjoint z.1.realTrace s.ray ∧ u_M.valid ∧
      (∀ n : ℕ,
        (pocCodeN k p s R_inp_s n z).1.2.2.1 = (c_P n).done ∧
        (pocCodeN k p s R_inp_s n z).1.2.1 = (c_P n).w ∧
        (pocCodeN k p s R_inp_s n z).2 = (c_P n).h ∧
        (pocCodeN k p s R_inp_s n z).1.2.2.2 = (c_P n).past ∧
        (c_P n).w.ordered ∧
        (∀ r : ℝ, 0 ≤ r → avoid k ≤ (c_P n).w.cum s.opp r) ∧
        ((c_P n).done = false → cardSitesSide (c_P n).w s + n ≤ (p.wall s).steps.length) ∧
        ContinuousOn (c_P n).chart (closure half) ∧
        MapsTo (c_P n).chart (closure half) (closure half) ∧
        (∀ ζ : N42_1ChartRead.K, (pocCodeN k p s R_inp_s n z).1.1 ζ = (c_P n).chart ζ) ∧
        ((c_P n).done = false → (c_P n).past.finish = (c_P n).chart (pt 0)) ∧
        ((c_P n).done = false → (c_P n).w.ready →
          let b := sampleStage (k, (c_P n).w, (c_P n).h)
          b ∈ N4_6Gen.Gen ∧ b ∈ N2_8Transfer.G8 ∧ 0 < b.life ∧
          Disjoint b.path.realTrace s.opp.ray ∧
          (b.life ≠ ⊤ →
            let T := b.life.toNNReal
            let w := (c_P n).w
            ¬ (b.reword w T).ready ∧
            (∀ i : Fin w.left.length,
              b.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
                (fun r => -b.toDrive.realDriver r) (-w.xL i) T) ∧
            (∀ j : Fin w.right.length,
              b.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
                b.toDrive.realDriver (w.xR j) T)))) ∧
      (c_P (ambTermBound p s)).done = true ∧
      (pocCodeN k p s R_inp_s (ambTermBound p s) z).1.2.2.2 =
        upArcCode k s (inSideCode s (p.wall s, z.1), H_poc z)) := by
  intro μ H_poc
  have hsamp : Sampler sampleStage := (h73 s (p.wall s) (hp.1 s)).1
  obtain ⟨hμ_prob, hμ_fst, -⟩ := restrictedPaired_prob_and_fst hk hp hend (h72 p hp)
  haveI : IsProbabilityMeasure μ := hμ_prob
  obtain ⟨-, -, -, -, hmid⟩ := ordinaryLaw_of_n7_2 hend (h72 p hp)
  have hM_map : ∀ᵐ M ∂μ.map Prod.fst, M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s.ray := by
    rw [hμ_fst]
    filter_upwards [hmid] with M ⟨hMh, hMs, hav⟩
    exact ⟨hMs, hMh, disjoint_left.2 fun x hx hxr => disjoint_left.1 (hav.2 s hreq) hx ⟨x, hxr, rfl⟩⟩
  have hM_good : ∀ᵐ z ∂μ, z.1.Simple ∧ halfChord z.1 ∧ Disjoint z.1.realTrace s.ray :=
    ae_of_ae_map measurable_fst.aemeasurable hM_map
  -- Step 0 freshness on `μ`: `Given μ Prod.fst H_poc (fun M => (passWord k s ((p.wall s).inSide (incident M s.sign))).field k)`!
  have hH_m : Measurable H_poc := (N25_2.measurable_add_fld _).comp hRm
  haveI : IsProbabilityMeasure (paired k (p.actual k)) :=
    N4_5K.isProb_paired hk (Profile.actual_ready hk hp hend)
  have hG0_base : Given μ Prod.fst H_poc
      (fun M => (passWord k s ((p.wall s).inSide (incident M s.sign))).field k) :=
    pocket_zero_fresh hk hp hend hreq h72 hRm hReq
  have hu_m : Measurable (fun M : Curve => inSideCode s (p.wall s, M)) :=
    (measurable_inSideCode s).comp (measurable_const.prodMk measurable_id)
  let g1 : Curve → Curve × CursorCode :=
    fun M => (M, (idCode, passWordCode k s (inSideCode s (p.wall s, M)), false, .const (pt 0)))
  have hg1_m : Measurable g1 :=
    measurable_id.prodMk (measurable_const.prodMk (((measurable_passWordCode k s).comp hu_m).prodMk
      (measurable_const.prodMk measurable_const)))
  have hG_map : Given μ (g1 ∘ Prod.fst) H_poc
      (fun x => (passWord k s ((p.wall s).inSide (incident x.1 s.sign))).field k) := by
    refine ⟨(hg1_m.comp measurable_fst).aemeasurable, hH_m.aemeasurable, ?_, ?_, fun A B hA hB => ?_⟩
    · have h1 := hG0_base.2.2.1
      have hfst_eq : (μ.map (g1 ∘ Prod.fst)).map Prod.fst = μ.map Prod.fst := by
        rw [Measure.map_map measurable_fst (hg1_m.comp measurable_fst)]; rfl
      exact (show AEMeasurable _ ((μ.map (g1 ∘ Prod.fst)).map Prod.fst) by
        rw [hfst_eq]; exact h1).comp_measurable measurable_fst
    · exact Eventually.of_forall fun x => N7_1F.isProb_word k _
    · have hpre : (g1 ∘ (Prod.fst : Curve × HField → Curve)) ⁻¹' A = Prod.fst ⁻¹' (g1 ⁻¹' A) := rfl
      have h1 := hG0_base.2.2.2.2 (g1 ⁻¹' A) B (hg1_m hA) hB
      simpa [hpre, setLIntegral_map_aem hA _ hg1_m.aemeasurable] using h1
  have hordX : ∀ᵐ z ∂μ, (passWordCode k s (inSideCode s (p.wall s, z.1))).ordered := by
    filter_upwards [hM_good] with z ⟨hMs, hMh, hMf⟩
    have hu_eq : inSideCode s (p.wall s, z.1) = (p.wall s).inSide (incident z.1 s.sign) :=
      inSideCode_eq (hp.1 s) hMs hMh hMf
    have hv_v : ((p.wall s).inSide (incident z.1 s.sign)).valid :=
      (inSide_valid_and_val_of_free (hp.1 s) hMs hMh hMf).1
    rw [hu_eq, passWordCode_eq k s hv_v]
    exact passWord_ordered hv_v
  have hG_X : Given μ (fun z => (z.1, (g1 z.1).2)) H_poc (fun q => q.2.2.1.field k) := by
    refine N20_0.given_kernel_congr (show Given μ (g1 ∘ Prod.fst) H_poc
      (fun x => (passWord k s ((p.wall s).inSide (incident x.1 s.sign))).field k) from hG_map) ?_
    have hfst_eq : (μ.map (g1 ∘ Prod.fst)).map Prod.fst = μ.map Prod.fst := by
      rw [Measure.map_map measurable_fst (hg1_m.comp measurable_fst)]; rfl
    have hfree_g1 : ∀ᵐ x ∂μ.map (g1 ∘ Prod.fst),
        x.1.Simple ∧ halfChord x.1 ∧ Disjoint x.1.realTrace s.ray :=
      ae_of_ae_map measurable_fst.aemeasurable (by rw [hfst_eq]; exact hM_map)
    have hrange : ∀ᵐ x ∂μ.map (g1 ∘ Prod.fst), encodeCursorCode x.2 = encodeCursorCode (g1 x.1).2 := by
      refine (ae_map_iff (hg1_m.comp measurable_fst).aemeasurable ?_).2
        (Eventually.of_forall fun z => rfl)
      exact measurableSet_eq_fun (measurable_encodeCursorCode.comp measurable_snd)
        (measurable_encodeCursorCode.comp (measurable_snd.comp (hg1_m.comp measurable_fst)))
    have hgood_g1 : ∀ᵐ x ∂μ.map (g1 ∘ Prod.fst),
        x.1.Simple ∧ halfChord x.1 ∧ Disjoint x.1.realTrace s.ray ∧ x = g1 x.1 := by
      filter_upwards [hfree_g1, hrange] with x hx hr
      refine ⟨hx.1, hx.2.1, hx.2.2, Prod.ext rfl ?_⟩
      have := congrArg decodeCursorCode hr
      rwa [decode_encodeCursorCode, decode_encodeCursorCode] at this
    filter_upwards [hgood_g1] with x ⟨hMs, hMh, hMf, hxeq⟩
    have hu_eq : inSideCode s (p.wall s, x.1) = (p.wall s).inSide (incident x.1 s.sign) :=
      inSideCode_eq (hp.1 s) hMs hMh hMf
    have hv_v : ((p.wall s).inSide (incident x.1 s.sign)).valid :=
      (inSide_valid_and_val_of_free (hp.1 s) hMs hMh hMf).1
    have hw_eq : x.2.2.1 = passWord k s ((p.wall s).inSide (incident x.1 s.sign)) := by
      rw [hxeq]; simp only [g1, hu_eq, passWordCode_eq k s hv_v]
    rw [hw_eq]
  have hX_m : Measurable (fun z : Curve × HField => ((g1 z.1).2, H_poc z)) :=
    (measurable_snd.comp (hg1_m.comp measurable_fst)).prodMk hH_m
  -- Freshness along the iteration
  have hfresh_all : ∀ n : ℕ,
      let S_n : Set (Curve × HField) := {z | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false}
      Given (μ.restrict S_n) (fun z => (z.1, pocHistCode k p s R_inp_s n z))
        (fun z => (pocCodeN k p s R_inp_s n z).2)
        (fun x => (x.2 (Fin.last n)).2.1.field k) ∧
      (∀ᵐ z ∂μ, z ∈ S_n → (pocCodeN k p s R_inp_s n z).1.2.1.ordered)  :=
    fun n => iterate_fresh hk s hsamp (Z := Prod.fst) (X := fun z => ((g1 z.1).2, H_poc z))
      measurable_fst hX_m (fun _ => rfl) hordX (K := fun q => q.2.2.1.field k)
      (Eventually.of_forall fun _ => rfl) hG_X n
  have hgood_all : ∀ᵐ z ∂μ, ∀ n : ℕ,
      (pocCodeN k p s R_inp_s n z).1.2.2.1 = false →
      ((pocCodeN k p s R_inp_s n z).1.2.1, (pocCodeN k p s R_inp_s n z).2) ∈ ambGoodStep k s := by
    refine ae_all_iff.2 fun n => ?_
    obtain ⟨hGn, hord_n⟩ := hfresh_all n
    have hSn_m : MeasurableSet {z : Curve × HField | (pocCodeN k p s R_inp_s n z).1.2.2.1 = false} :=
      (measurable_fst.snd.snd.fst.comp (measurable_pocCodeN p s hsamp hRm n)) (MeasurableSet.singleton false)
    refine (ae_restrict_iff' hSn_m).1 ?_
    have h1 := N1_1.ae_of_given hGn (E := {q : (Curve × (Fin (n + 1) → CursorCode)) × HField | ((q.1.2 (Fin.last n)).2.1, q.2) ∈ ambGoodStep k s})
      ((measurableSet_ambGoodStep s hsamp).preimage
        ((((measurable_pi_apply (Fin.last n)).comp measurable_fst.snd).snd.fst).prodMk measurable_snd))
      (Eventually.of_forall fun x => ae_ambGoodStep hk s hsamp (x.2 (Fin.last n)).2.1)
    filter_upwards [h1] with z hz; exact hz
  -- Now run the deterministic step-by-step induction (mirroring `ambCursor_terminates`) on each good `z`!
  refine ⟨hfresh_all, ?_⟩
  filter_upwards [hM_good, hgood_all] with z ⟨hMs, hMh, hMf⟩ hgood_z
  set q_M := incident z.1 s.sign
  set u_M := (p.wall s).inSide q_M
  have hu_eq : inSideCode s (p.wall s, z.1) = u_M := inSideCode_eq (hp.1 s) hMs hMh hMf
  have hv_v : u_M.valid := (inSide_valid_and_val_of_free (hp.1 s) hMs hMh hMf).1
  let c_P : ℕ → Cursor := fun n => (fun c : Cursor => c.step k s)^[n] (Cursor.beginPass k s u_M (H_poc z))
  -- Exact card bound: `cardSitesSide (passWord k s u_M) s ≤ (p.wall s).steps.length`!
  have hcard0 : cardSitesSide (passWord k s u_M) s ≤ (p.wall s).steps.length := by
    have hlen_u : u_M.steps.length = (p.wall s).steps.length := List.length_map _
    have hlen : ((passWord k s u_M).atSide s).length ≤ Fintype.card u_M.Idx + 1 := by
      cases s <;> simp [passWord, Side.select, Word.atSide, Wall.marks, Wall.change]
    -- Actually `cardSitesSide` counts ONLY strictly positive sites (`0 < s.sign * x`), excluding `0`!
    -- Every nonzero mark of `passWord k s u_M` comes from `u_M.pos i` (`i : (p.wall s).Idx`), so `cardSitesSide ≤ Fintype.card (p.wall s).Idx = (p.wall s).steps.length`!
    have hsub : ((((passWord k s u_M).atSide s).map Prod.fst).toFinset.filter (· ≠ 0) : Set ℝ) ⊆
        (fun i : u_M.Idx => s.sign * u_M.pos i) '' univ := by
      intro x hx
      obtain ⟨hmem, hx0⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      obtain ⟨⟨x', b⟩, hb, hx'⟩ := List.mem_map.1 (List.mem_toFinset.1 hmem)
      replace hx' : x' = x := hx'
      subst x'
      have key : x = 0 ∨ ∃ a ∈ u_M.steps, x = s.sign * a.1 := by
        cases s with
        | left =>
          simp only [passWord, Side.select, Word.atSide, Wall.marks, Wall.change] at hb
          rcases List.mem_cons.1 hb with h | h
          · exact Or.inl (congrArg Prod.fst h)
          · obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h
            obtain ⟨a, ha, hay⟩ := List.mem_map.1 hy
            exact Or.inr ⟨a, ha, by rw [← hay] at hyx; exact (congrArg Prod.fst hyx).symm⟩
        | right =>
          simp only [passWord, Side.select, Word.atSide, Wall.marks, Wall.change] at hb
          rcases List.mem_cons.1 hb with h | h
          · exact Or.inl (congrArg Prod.fst h)
          · obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h
            obtain ⟨a, ha, hay⟩ := List.mem_map.1 hy
            exact Or.inr ⟨a, ha, by rw [← hay] at hyx; exact (congrArg Prod.fst hyx).symm⟩
      rcases key with rfl | ⟨a, ha, rfl⟩
      · exact absurd rfl hx0
      · obtain ⟨i, hi⟩ := List.mem_iff_get.1 ha
        exact ⟨i, mem_univ _, by show s.sign * u_M.pos i = s.sign * a.1; rw [← hi]; rfl⟩
    have hfin_im : ((fun i : u_M.Idx => s.sign * u_M.pos i) '' (univ : Set u_M.Idx)).Finite :=
      Set.finite_univ.image _
    calc cardSitesSide (passWord k s u_M) s
        = ((((passWord k s u_M).atSide s).map Prod.fst).toFinset.filter (· ≠ 0) : Set ℝ).ncard :=
          (Set.ncard_coe_finset _).symm
      _ ≤ ((fun i : u_M.Idx => s.sign * u_M.pos i) '' (univ : Set u_M.Idx)).ncard :=
          Set.ncard_le_ncard hsub hfin_im
      _ ≤ (univ : Set u_M.Idx).ncard := Set.ncard_image_le Set.finite_univ
      _ = Fintype.card u_M.Idx := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      _ = u_M.steps.length := Fintype.card_fin _
      _ = (p.wall s).steps.length := hlen_u
  -- Deterministic induction on `n` (EXACT parallel of `ambCursor_terminates`!)
  have hinv : ∀ n : ℕ,
      (pocCodeN k p s R_inp_s n z).1.2.2.1 = (c_P n).done ∧
      (pocCodeN k p s R_inp_s n z).1.2.1 = (c_P n).w ∧
      (pocCodeN k p s R_inp_s n z).2 = (c_P n).h ∧
      (pocCodeN k p s R_inp_s n z).1.2.2.2 = (c_P n).past ∧
      (c_P n).w.ordered ∧
      (∀ r : ℝ, 0 ≤ r → avoid k ≤ (c_P n).w.cum s.opp r) ∧
      ((c_P n).done = false → cardSitesSide (c_P n).w s + n ≤ (p.wall s).steps.length) ∧
      ContinuousOn (c_P n).chart (closure half) ∧
      MapsTo (c_P n).chart (closure half) (closure half) ∧
      (∀ ζ : N42_1ChartRead.K, (pocCodeN k p s R_inp_s n z).1.1 ζ = (c_P n).chart ζ) ∧
      ((c_P n).done = false → (c_P n).past.finish = (c_P n).chart (pt 0)) ∧
      ((c_P n).done = false → (c_P n).w.ready →
        let b := sampleStage (k, (c_P n).w, (c_P n).h)
        b ∈ N4_6Gen.Gen ∧ b ∈ N2_8Transfer.G8 ∧ 0 < b.life ∧
        Disjoint b.path.realTrace s.opp.ray ∧
        (b.life ≠ ⊤ →
          let T := b.life.toNNReal
          let w := (c_P n).w
          ¬ (b.reword w T).ready ∧
          (∀ i : Fin w.left.length,
            b.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
              (fun r => -b.toDrive.realDriver r) (-w.xL i) T) ∧
          (∀ j : Fin w.right.length,
            b.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
              b.toDrive.realDriver (w.xR j) T))) := by
    intro n
    induction n with
    | zero =>
      have hw0 : (pocCodeN k p s R_inp_s 0 z).1.2.1 = passWord k s u_M := by
        simp [pocCodeN, cursorCodeN, hu_eq, passWordCode_eq k s hv_v]
      have hopp0 : ∀ r : ℝ, 0 ≤ r → avoid k ≤ (passWord k s u_M).cum s.opp r := fun r hr => by
        have : (passWord k s u_M).cum s.opp r = avoid k := by
          have key : ∀ l : List (ℝ × ℝ), l = [(0, avoid k)] →
              (∑ i : Fin l.length, if |(l.get i).1| ≤ r then (l.get i).2 else 0) = avoid k := by
            intro l hl; subst hl
            show (∑ i : Fin 1, if |(([(0, avoid k)] : List (ℝ × ℝ)).get i).1| ≤ r then
              (([(0, avoid k)] : List (ℝ × ℝ)).get i).2 else 0) = avoid k
            rw [Fin.sum_univ_one]; simp [hr]
          cases s <;> exact key _ rfl
        exact this.ge
      refine ⟨rfl, hw0, rfl, rfl, passWord_ordered hv_v, hopp0, fun _ => hcard0,
        continuousOn_id, mapsTo_id _, fun _ => rfl, fun _ => curve_finish_const _, fun _ hrdy => ?_⟩
      have hgd := hgood_z 0 rfl
      rw [hw0] at hgd
      exact ambGood_active (passWord_ordered hv_v) hrdy hopp0 hgd
    | succ n ih =>
      obtain ⟨hd, hw, hh, hpast, hord, hopp_n, hcard_n, hch_c, hch_m, hch_eq, hfin_n, hrdy_n⟩ := ih
      have hst_code : pocCodeN k p s R_inp_s (n + 1) z = stepCode k s (pocCodeN k p s R_inp_s n z) :=
        Function.iterate_succ_apply' _ n _
      have hst_cur : c_P (n + 1) = (c_P n).step k s := Function.iterate_succ_apply' _ n _
      by_cases hdn : (c_P n).done = true
      · have hdn_code : (pocCodeN k p s R_inp_s n z).1.2.2.1 = true := hd.trans hdn
        rw [hst_code, stepCode, if_pos hdn_code, hst_cur, Cursor.step, if_pos hdn]
        refine ⟨hd, hw, hh, hpast, hord, hopp_n, fun h => absurd (hdn.symm.trans h) (by decide),
          hch_c, hch_m, hch_eq, fun h => absurd (hdn.symm.trans h) (by decide),
          fun h => absurd (hdn.symm.trans h) (by decide)⟩
      · have hdf : (c_P n).done = false := Bool.eq_false_iff.2 hdn
        have hdf_code : (pocCodeN k p s R_inp_s n z).1.2.2.1 = false := hd.trans hdf
        rw [hst_code, stepCode, if_neg (by rw [hdf_code]; decide), hst_cur, Cursor.step, if_neg (show ¬((c_P n).done = true) by rw [hdf]; decide)]
        by_cases hrdy : (c_P n).w.ready
        · have hrdy_code : (pocCodeN k p s R_inp_s n z).1.2.1.ready := hw.symm ▸ hrdy
          simp only [hrdy_code, hrdy, ↓reduceIte, Cursor.activeStep]
          rw [hw, hh]
          set b := sampleStage (k, (c_P n).w, (c_P n).h)
          obtain ⟨hb_gen, hb_simp, hb_pos, hb_opp, hb_fin⟩ := hrdy_n hdf hrdy
          have hpiece : Curve.ofRaw (PathMeasurable.raw b) = b.path :=
            (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (N4_6Gen.generated_of_mem hb_gen))).symm
          have hmap_eq : N42_1RecordOperations.mapCurve (pocCodeN k p s R_inp_s n z).1.1
              (Curve.ofRaw (PathMeasurable.raw b)) = b.path.map (c_P n).chart := by
            rw [hpiece]
            exact N42_1RecordOperations.mapCurve_eq hch_c hch_eq (stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hb_gen))
          have hjoin_eq : N1_1J.joinC ((pocCodeN k p s R_inp_s n z).1.2.2.2,
              N42_1RecordOperations.mapCurve (pocCodeN k p s R_inp_s n z).1.1
                (Curve.ofRaw (PathMeasurable.raw b))) = (c_P n).past.join (b.path.map (c_P n).chart) := by
            rw [hpast, hmap_eq]
            exact N1_1J.joinC_eq_join (by
              rw [hfin_n hdf, start_map_of_continuousOn isClosed_closure.isCompact
                (stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hb_gen)) hch_c,
                stage_path_start_eq_zero (N4_6Gen.generated_of_mem hb_gen)])
          by_cases htop : b.life = ⊤
          · simp only [htop, ↓reduceIte, Cursor.complete]
            refine ⟨trivial, trivial, trivial, hjoin_eq, hord, hopp_n, fun h => absurd h (by decide),
              hch_c, hch_m, hch_eq, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
          · simp only [htop, ↓reduceIte]
            set T := b.life.toNNReal
            obtain ⟨hnr_rw, hL, hR⟩ := hb_fin htop
            have hTpos : 0 < T := ENNReal.toNNReal_pos hb_pos.ne' htop
            have hTl : (T : ℝ≥0∞) ≤ b.life := (ENNReal.coe_toNNReal htop).le
            have hgn_b : b.generated := N4_6Gen.generated_of_mem hb_gen
            have hW : Continuous b.W := hb_gen.1.1.1
            have hV : ∀ d i, Continuous (b.V d i) := hb_gen.1.1.2.1
            have hW0 : b.W 0 = 0 := hb_gen.1.2.1
            have hzc := N42_1ClosedChart.zipChart_closed hgn_b hW hW0 hTpos hTl
            have hreword_eq : N42_1WordReads.rewordC b (c_P n).w T = b.reword (c_P n).w T := by
              unfold N42_1WordReads.rewordC Stage.reword
              simp_rw [StageLaw.reg_eq hW, StageLaw.reg_eq (hV _ _)]
              rfl
            have hact_eq : N62_4.activeCode k b (c_P n).h T = b.active k (c_P n).h T :=
              N62_4.activeCode_eq hW hW0
            have hstep_ok := hgood_z n hdf_code hrdy_code (hw.symm ▸ hopp_n)
            rw [hw, hh] at hstep_ok
            obtain ⟨hord_rw, -, hopp_rw, hdec_rw, -, -⟩ := hstep_ok.2.2.2.2 htop
            rw [hreword_eq] at hord_rw hopp_rw hdec_rw
            have hzc_c : ContinuousOn (b.zipChart T) (closure half) :=
              hzc.1
            have hzc_m : MapsTo (b.zipChart T) (closure half) (closure half) :=
              hzc.2.1
            have hzc_eq : ∀ ζ : N42_1ChartRead.K, N42_1StageChartCode.chartCode b T ζ = b.zipChart T ζ :=
              N42_1StageChartCode.chartCode_eq hW hW0 T hzc.1 hzc.2.2.1
            have hmem : ∀ ζ : N42_1ChartRead.K, N42_1StageChartCode.chartCode b T ζ ∈ closure half :=
              fun ζ => by rw [hzc_eq ζ]; exact hzc_m ζ.2
            have hcomp_eq : ∀ ζ : N42_1ChartRead.K,
                N42_1RecordOperations.compCode ((pocCodeN k p s R_inp_s n z).1.1, N42_1StageChartCode.chartCode b T) ζ =
                ((c_P n).chart ∘ b.zipChart T) ζ := fun ζ => by
              rw [N42_1RecordOperations.compCode_eq hmem]
              refine (hch_eq _).trans ?_
              exact congrArg (c_P n).chart (hzc_eq ζ)
            have hfin_next : ((c_P n).past.join (b.path.map (c_P n).chart)).finish = ((c_P n).chart ∘ b.zipChart T) (pt 0) := by
              rw [N31_6.finish_join (by
                rw [hfin_n hdf, start_map_of_continuousOn isClosed_closure.isCompact
                  (stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hb_gen)) hch_c,
                  stage_path_start_eq_zero (N4_6Gen.generated_of_mem hb_gen)]),
                finish_map_of_continuousOn isClosed_closure.isCompact
                  (stage_path_trace_sub_closure_half (N4_6Gen.generated_of_mem hb_gen)) hch_c]
              congr 1
              have hfin_b : b.path.finish = pt (b.η T) := by
                have hg := PathMeasurable.good_of_generated (N4_6Gen.generated_of_mem hb_gen)
                rw [PathMeasurable.path_eq_raw hg, N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hg]
                unfold Stage.fromTime Stage.endPoint; simp [htop, T]
              rw [hfin_b, hzc.2.2.2.1]
            refine ⟨trivial, hreword_eq, hact_eq, hjoin_eq, hord_rw, hopp_rw, fun _ => by
              have h1 := hcard_n hdf; omega,
              hch_c.comp hzc_c hzc_m, hch_m.comp hzc_m, hcomp_eq, fun _ => hfin_next, fun _ hrdy' => (hnr_rw hrdy').elim⟩
        · have hrdy_code : ¬ (pocCodeN k p s R_inp_s n z).1.2.1.ready := hw.symm ▸ hrdy
          simp only [hrdy_code, hrdy, ↓reduceIte, Cursor.connect]
          rw [hw, hh]
          by_cases hemp : (c_P n).w.sites s ∩ s.ray = ∅
          · have hfd : forwardDist s (c_P n).w = ⊤ := (forwardDist_eq_top_iff s (c_P n).w).2 hemp
            simp only [hemp, hfd, ↓reduceIte, Cursor.complete]
            have hmap_ray : N42_1RecordOperations.mapCurve (pocCodeN k p s R_inp_s n z).1.1 (alongRay s) =
                (alongRay s).map (c_P n).chart :=
              N42_1RecordOperations.mapCurve_eq hch_c hch_eq (alongRay_trace_sub_closure_half s)
            have hjoin_ray : N1_1J.joinC ((pocCodeN k p s R_inp_s n z).1.2.2.2,
                N42_1RecordOperations.mapCurve (pocCodeN k p s R_inp_s n z).1.1 (alongRay s)) =
                (c_P n).past.join ((alongRay s).map (c_P n).chart) := by
              rw [hpast, hmap_ray]
              exact N1_1J.joinC_eq_join (by
                rw [hfin_n hdf, start_map_of_continuousOn isClosed_closure.isCompact
                  (alongRay_trace_sub_closure_half s) hch_c, alongRay_start s])
            refine ⟨trivial, trivial, trivial, hjoin_ray, hord, hopp_n, fun h => absurd h (by decide),
              hch_c, hch_m, hch_eq, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
          · have hfd_ne : forwardDist s (c_P n).w ≠ ⊤ := mt (forwardDist_eq_top_iff s (c_P n).w).1 hemp
            simp only [hemp, hfd_ne, ↓reduceIte]
            have hx_eq : s.sign * (forwardDist s (c_P n).w).toReal = s.sign * sInf (abs '' ((c_P n).w.sites s ∩ s.ray)) := by
              rw [forwardDist_toReal_eq hemp]
            set x := s.sign * sInf (abs '' ((c_P n).w.sites s ∩ s.ray))
            have hroot_eq : N42_1RootCode.root k (c_P n).w (s.sign * (forwardDist s (c_P n).w).toReal) = (c_P n).w.atNewRoot k x := by
              rw [hx_eq]; exact N42_1UpdateExact.root_eq hord k x
            have hflow_eq : InteractingSLE.Exist.flowField (s.sign * (forwardDist s (c_P n).w).toReal) 0 (c_P n).h =
                pullAdd hWin (fun z : ℂ => z + (x : ℂ)) (fun _ => 0) (c_P n).h := by
              rw [hx_eq]; exact (N42_1Translation.pullAdd_translate x 0 _).symm
            have hline_eq : Curve.ofRaw (N42_1RecordOperations.rawLine (s.sign * (forwardDist s (c_P n).w).toReal)) = linePiece 0 x := by
              rw [hx_eq]; exact N42_1RecordOperations.linePiece_eq x
            have hmap_line : N42_1RecordOperations.mapCurve (pocCodeN k p s R_inp_s n z).1.1
                (Curve.ofRaw (N42_1RecordOperations.rawLine (s.sign * (forwardDist s (c_P n).w).toReal))) =
                (linePiece 0 x).map (c_P n).chart := by
              rw [hline_eq]
              exact N42_1RecordOperations.mapCurve_eq hch_c hch_eq (linePiece_trace_sub_closure_half 0 x)
            have hjoin_line : N1_1J.joinC ((pocCodeN k p s R_inp_s n z).1.2.2.2,
                N42_1RecordOperations.mapCurve (pocCodeN k p s R_inp_s n z).1.1
                  (Curve.ofRaw (N42_1RecordOperations.rawLine (s.sign * (forwardDist s (c_P n).w).toReal)))) =
                (c_P n).past.join ((linePiece 0 x).map (c_P n).chart) := by
              rw [hpast, hmap_line]
              exact N1_1J.joinC_eq_join (by
                rw [hfin_n hdf, start_map_of_continuousOn isClosed_closure.isCompact
                  (linePiece_trace_sub_closure_half 0 x) hch_c, linePiece_start 0 x]; simp [realPt, pt])
            have htr_c : ContinuousOn (translate (x : ℂ)) (closure half) := (N30_2Trace.continuous_translate _).continuousOn
            have htr_m : MapsTo (translate (x : ℂ)) (closure half) (closure half) := mapsTo_translate_closure_half x
            have hcomp_eq : ∀ ζ : N42_1ChartRead.K,
                N42_1RecordOperations.compCode ((pocCodeN k p s R_inp_s n z).1.1,
                  N42_1RecordOperations.translateCode (s.sign * (forwardDist s (c_P n).w).toReal)) ζ =
                ((c_P n).chart ∘ translate (x : ℂ)) ζ := fun ζ => by
              have htc : ∀ ζ : N42_1ChartRead.K, N42_1RecordOperations.translateCode x ζ ∈ closure half :=
                fun ζ => htr_m ζ.2
              rw [hx_eq, N42_1RecordOperations.compCode_eq htc]
              exact hch_eq _
            obtain ⟨-, -, hord_c, hopp_c, hdec_c⟩ := connect_step_decrease hk hord hrdy hopp_n (Set.nonempty_iff_ne_empty.2 hemp)
            rw [show s.sign * (sInf (ENNReal.ofReal ∘ abs '' ((c_P n).w.sites s ∩ s.ray))).toReal = x from by rw [← forwardDist_eq]; exact hx_eq]
              at hord_c hopp_c hdec_c
            have hfin_next : ((c_P n).past.join ((linePiece 0 x).map (c_P n).chart)).finish = ((c_P n).chart ∘ translate (x : ℂ)) (pt 0) := by
              rw [N31_6.finish_join (by
                rw [hfin_n hdf, start_map_of_continuousOn isClosed_closure.isCompact
                  (linePiece_trace_sub_closure_half 0 x) hch_c, linePiece_start 0 x]; simp [realPt, pt]),
                finish_map_of_continuousOn isClosed_closure.isCompact
                  (linePiece_trace_sub_closure_half 0 x) hch_c, linePiece_finish 0 x]
              simp [translate, realPt, pt, atInfinity]
            have hgd_next := hgood_z (n + 1) (by
              rw [hst_code, stepCode, if_neg (by rw [hdf_code]; decide), if_neg hrdy_code, hw, hh]
              simp [hfd_ne])
            refine ⟨trivial, hroot_eq, hflow_eq, hjoin_line, hord_c, hopp_c, fun _ => by
              have h1 := hcard_n hdf; omega,
              hch_c.comp htr_c htr_m, hch_m.comp htr_m, hcomp_eq, fun _ => hfin_next, fun _ hrdy' => ?_⟩
            have h1 := hgd_next
            rw [hst_code, stepCode, if_neg (by rw [hdf_code]; decide), if_neg hrdy_code, hw, hh] at h1
            simp only [hfd_ne, ↓reduceIte, hroot_eq, hflow_eq] at h1
            rw [if_neg hrdy, if_neg hemp]
            exact ambGood_active hord_c hrdy' hopp_c h1
  have hdone_T : (c_P (ambTermBound p s)).done = true := by
    by_contra hne
    have hdf : (c_P (ambTermBound p s)).done = false := Bool.eq_false_iff.2 hne
    have hle := (hinv (ambTermBound p s)).2.2.2.2.2.2.1 hdf
    unfold ambTermBound at hle; omega
  have harc_eq : (pocCodeN k p s R_inp_s (ambTermBound p s) z).1.2.2.2 =
      upArcCode k s (inSideCode s (p.wall s, z.1), H_poc z) := by
    unfold upArcCode
    set S_done : Set ℕ := {m : ℕ | (pocCodeN k p s R_inp_s m z).1.2.2.1 = true}
    have hmem_T : ambTermBound p s ∈ S_done := (hinv (ambTermBound p s)).1.trans hdone_T
    set m₀ := sInf S_done
    have hm₀_mem : (pocCodeN k p s R_inp_s m₀ z).1.2.2.1 = true := Nat.sInf_mem ⟨ambTermBound p s, hmem_T⟩
    have hm₀_le : m₀ ≤ ambTermBound p s := Nat.sInf_le hmem_T
    have hconst : ∀ d : ℕ, pocCodeN k p s R_inp_s (m₀ + d) z = pocCodeN k p s R_inp_s m₀ z := fun d => by
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [show m₀ + (d + 1) = (m₀ + d) + 1 by omega]
        change (stepCode k s)^[(m₀ + d) + 1] _ = _
        rw [Function.iterate_succ_apply']
        change stepCode k s (pocCodeN k p s R_inp_s (m₀ + d) z) = _
        rw [ih, stepCode, if_pos hm₀_mem]
    have h1 := hconst (ambTermBound p s - m₀)
    rw [Nat.add_sub_of_le hm₀_le] at h1
    exact congrArg (fun q => q.1.2.2.2) h1
  exact ⟨hMs, hMh, hMf, hv_v, hinv, hdone_T, harc_eq⟩

end IGBlueprint.Lib.N7_4
