import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N7_3GeomBase
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N5_3EquivalentInput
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
import IGBlueprint.Lib.N7_4SideAvoid
import IGBlueprint.Lib.N7_4PrefixTower
import IGBlueprint.Lib.N7_4OpenGeom
import IGBlueprint.Lib.N7_4OpenTwoAngle
import IGBlueprint.Lib.N7_4OpenInv
import IGBlueprint.Lib.N7_4PocketConj

/-!
# Node 7.4: The middle curve given the ambient arc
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

/-- The flank points of `s.ray` that the pocket chart sends into the open half-plane form an open set. -/
theorem afterUp_flank_isOpen {s : Side} {U : Curve}
    (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace s.opp.ray) :
    IsOpen {x ∈ s.ray | (incident U s.opp.sign).chart (realPt x) ∈ half} := by
  have hqU := (incident_side_of_free hUs hUh hUopp).2.1
  have hhalf_op : IsOpen half := by
    have : half = pt '' H := by ext p; simp [half, pt]
    rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H
  have hcont : Continuous (fun x : ℝ => (incident U s.opp.sign).chart (realPt x)) :=
    hqU.2.2.2.2.1.1.1.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
      fun x => N9_8.realPt_mem_closure_half x
  exact (N14_1.isOpen_ray s).inter (hhalf_op.preimage hcont)

/-- A pocket curve that misses the open flank, and whose image misses `s.physicalRay`,
has image disjoint from the open trace of the arc `U`. -/
theorem disjoint_openTrace_of_flank {s : Side} {U b : Curve}
    (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace s.opp.ray)
    (hb_tr : b.trace ⊆ closure half)
    (hfl : Disjoint b.realTrace {x ∈ s.ray | (incident U s.opp.sign).chart (realPt x) ∈ half})
    (hav : Disjoint (b.map (incident U s.opp.sign).chart).trace s.physicalRay) :
    Disjoint (b.map (incident U s.opp.sign).chart).trace U.openTrace := by
  have hqU := (incident_side_of_free hUs hUh hUopp).2.1
  have hbank := (incident_side_of_free hUs hUh hUopp).2.2.2.2.2.2.2.2
  have hso : s.opp.opp = s := by cases s <;> rfl
  rw [hso] at hbank
  have hqU_pc := hqU.2.2.2.2.1.1.1.2
  have hqU_pi := hqU.2.2.2.2.1.2
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hmap_eq := N17_2Chart.map_eq hK hb_tr hqU_pc
  have hmap_tr : (b.map (incident U s.opp.sign).chart).trace
      = (incident U s.opp.sign).chart '' b.trace := by
    rw [hmap_eq, N19_2.trace_ofRaw]
    ext z; simp only [mem_range, mem_image]
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨b.rep u, N17_2Chart.rep_mem_trace b u, rfl⟩
    · rintro ⟨w, hw, rfl⟩; rw [N7_1C.trace_eq_range] at hw; obtain ⟨u, rfl⟩ := hw; exact ⟨u, rfl⟩
  refine Set.disjoint_left.2 fun y hy hyU => ?_
  have hy0 := hy
  rw [hmap_tr] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have hyU' := hyU
  rw [← hbank] at hyU
  obtain ⟨w, ⟨x₀, hx₀, rfl⟩, hw⟩ := hyU
  have hxcl : realPt x₀ ∈ closure half := N9_8.realPt_mem_closure_half x₀
  have hzx : z = realPt x₀ := (hqU_pi hxcl (hb_tr hz) hw).symm
  subst hzx
  by_cases hH : (incident U s.opp.sign).chart (realPt x₀) ∈ half
  · exact Set.disjoint_left.1 hfl hz ⟨hx₀, hH⟩
  · have hphys : (incident U s.opp.sign).chart (realPt x₀) ∈ s.physicalRay := by
      rcases mem_closure_half_cases s (hUh.2.2 (Set.image_mono Set.Ioo_subset_Icc_self hyU')) with h1' | h0 | h1' | hL | hR
      · exact (hH h1').elim
      · exfalso; obtain ⟨u, hu, hu0⟩ := hyU'; exact hu.1.ne' (hUs (Ioo_subset_Icc_self hu) unitInterval.zero_mem (hu0.trans (h0.trans (curve_start_eq_run_zero _ ▸ hUh.1).symm)))
      · exfalso; obtain ⟨u, hu, hu1⟩ := hyU'; exact hu.2.ne (hUs (Ioo_subset_Icc_self hu) unitInterval.one_mem (hu1.trans (h1'.trans (curve_finish_eq_run_one _ ▸ hUh.2.1).symm)))
      · exact hL
      · exfalso; obtain ⟨x', hx', he⟩ := hR
        exact Set.disjoint_left.1 hUopp (show realPt x' ∈ U.trace by rw [he]; exact Set.image_mono Set.Ioo_subset_Icc_self hyU') hx'
    exact Set.disjoint_left.1 hav hy0 hphys

/-- **Comparison 1 (`comparison1`)** for ANY `s : Side` and opposite-repelling valid `endsOK` profile `p`:
on `restrictedPaired p k`, conditional on `U := ambArcCode p k s z.2`, the middle curve `z.1` has
exact conditional law `inChart (incident U s.opp.sign).chart ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).ordinaryLaw k)`
PLUS all `U`-a.e. regularity clauses of `UpExchangeOppPosAt k`! -/
theorem comparison1 {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (h72 : N7_2At k) (h73 : N7_3At k) :
    let u_rem := physRemaining s (p.wall s)
    let qU := fun U : Curve => incident U s.opp.sign
    let U_code : Curve × HField → Curve := fun z => ambArcCode p k s z.2
    (∀ᵐ U ∂(restrictedPaired p k).map U_code,
      U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
      (u_rem U).valid ∧ (∀ i, (u_rem U).diff i ≠ 0) ∧
      (∀ x : ℝ, 0 ≤ x → (u_rem U).val x ≤ 0) ∧
      physDescribes s (p.wall s) U (u_rem U) ∧
      (p.afterUp s (qU U) (u_rem U)).valid ∧ (p.afterUp s (qU U) (u_rem U)).endsOK) ∧
    Given (restrictedPaired p k) U_code Prod.fst
      (fun U => inChart (qU U).chart ((p.afterUp s (qU U) (u_rem U)).ordinaryLaw k)) := by
  intro u_rem qU U_code
  have hsamp : Sampler sampleStage := (h73 s (p.wall s) (hp.1 s)).1
  set P := (p.actual k).field k
  haveI : IsProbabilityMeasure P := N7_1F.isProb_word k (p.actual k)
  set w₀ := p.actual k
  have hw₀ : w₀.ready :=
    N61_1.ready_of (Profile.wordFor_ordered hp k id) fun d => Profile.actual_cum_zero_gt_neg_two hk hp hend d
  have hU_m : Measurable (ambArcCode p k s) := measurable_ambArcCode p s hsamp
  have hUcode_m : Measurable U_code := hU_m.comp measurable_snd
  obtain ⟨G_w, hGwm, hGwlaw, hGwae⟩ := exists_chordal_reader hk hw₀
  obtain ⟨R_inp, hRinp_m, hRinp_eq⟩ := exists_measurable_inPocket k s
  -- 1. Terminal freshness + geometry on `P` + disintegration `P = (P.map U) ⊗ₘ κ`:
  have hfresh := ambient_terminal_pocket_fresh hk hp hend hreq hopp hsamp
  have hgeom := ambCursor_terminal_geom hk hp hend hreq hopp hsamp
  have hpairm : Measurable (fun h => (ambArcCode p k s h, h)) := hU_m.prodMk measurable_id
  let πM : Measure (Curve × HField) := P.map (fun h => (ambArcCode p k s h, h))
  haveI : IsProbabilityMeasure πM := (Measure.isProbabilityMeasure_map_iff hpairm.aemeasurable).2 inferInstance
  let κ : Kernel Curve HField := πM.condKernel
  have hfst_π : πM.fst = P.map (ambArcCode p k s) := by
    show (P.map (fun h => (ambArcCode p k s h, h))).map Prod.fst = _
    rw [Measure.map_map measurable_fst hpairm]; rfl
  have hRm : ∀ U : Curve, Measurable (fun h => R_inp (U, h)) := fun U => hRinp_m.comp measurable_prodMk_left
  have hκ_inp_law : ∀ᵐ U ∂P.map (ambArcCode p k s),
      (κ U).map (fun h => R_inp (U, h)) = ((p.afterUp s (qU U) (u_rem U)).actual k).field k := by
    have hReq_P : (fun h => R_inp (ambArcCode p k s h, h)) =ᵐ[P] fun h => (qU (ambArcCode p k s h)).inPocket k h := by
      filter_upwards [hgeom] with h hg
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hUs, hUh, hUopp, -⟩ := hg
      exact hRinp_eq (ambArcCode p k s h) h hUs hUh hUopp
    have hG_R' : Given P (ambArcCode p k s) (fun h => R_inp (ambArcCode p k s h, h))
        (fun U => (κ U).map (fun h => R_inp (U, h))) := by
      have hKm : ∀ E : Set HField, MeasurableSet E →
          Measurable (fun U => (κ U).map (fun h => R_inp (U, h)) E) := fun E hE => by
        have : (fun U => (κ U).map (fun h => R_inp (U, h)) E) =
            fun U => ∫⁻ h, (R_inp ⁻¹' E).indicator 1 (U, h) ∂κ U := funext fun U => by
          rw [Measure.map_apply (hRm U) hE, ← lintegral_indicator_one ((hRm U) hE)]
          all_goals (congr 1; all_goals (funext h; by_cases hm : R_inp (U, h) ∈ E <;> simp [Set.indicator, hm]))
        rw [this]
        exact Measurable.lintegral_kernel_prod_right (f := fun U h => (R_inp ⁻¹' E).indicator 1 (U, h))
          (measurable_const.indicator (hRinp_m hE))
      refine ⟨hU_m.aemeasurable, (hRinp_m.comp hpairm).aemeasurable,
        (Measure.measurable_of_measurable_coe _ hKm).aemeasurable, ?_, fun A B hA hB => ?_⟩
      · exact Eventually.of_forall fun U =>
          (Measure.isProbabilityMeasure_map_iff (hRm U).aemeasurable).2 inferInstance
      · have h1 : P {h | ambArcCode p k s h ∈ A ∧ R_inp (ambArcCode p k s h, h) ∈ B} =
            πM ((A ×ˢ univ) ∩ R_inp ⁻¹' B) := by
          rw [Measure.map_apply hpairm ((hA.prod MeasurableSet.univ).inter (hRinp_m hB))]
          congr 1; ext h; simp
        rw [h1, ← πM.disintegrate κ, Measure.compProd_apply ((hA.prod MeasurableSet.univ).inter (hRinp_m hB)),
          hfst_π]
        dsimp only
        rw [← setLIntegral_map (f := fun U => (κ U).map (fun h => R_inp (U, h)) B) hA (hKm B hB) hU_m,
          ← lintegral_indicator hA]
        refine lintegral_congr fun U => ?_
        by_cases hU : U ∈ A
        · rw [Set.indicator_of_mem hU, Measure.map_apply (hRm U) hB]
          congr 1; ext h; simp [hU]
        · rw [Set.indicator_of_notMem hU]
          have : Prod.mk U ⁻¹' ((A ×ˢ (univ : Set HField)) ∩ R_inp ⁻¹' B) = ∅ := by ext h; simp [hU]
          rw [this, measure_empty]
    have hfresh' := IGBlueprint.Lib.RMk.given_congr hfresh (Filter.EventuallyEq.refl _ _) hReq_P.symm
    exact IGBlueprint.Lib.N5_3.given_kernel_unique hG_R' hfresh'
  -- Helper: push any `P`-a.e. property onto `P.map (ambArcCode p k s)`-a.e. `U` and `κ U`-a.e. `h`!
  have hpush_κ : ∀ {Q : HField → Prop}, (∀ᵐ h ∂P, Q h) →
      ∀ᵐ U ∂P.map (ambArcCode p k s), ∀ᵐ h ∂κ U, Q h := fun {Q} hQ => by
    obtain ⟨N₀, hN0_sub, hN0_m, hN0_0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
    have hint : ∫⁻ U, κ U N₀ ∂P.map (ambArcCode p k s) = 0 := by
      rw [← hfst_π]
      have : ∫⁻ U, κ U N₀ ∂πM.fst = πM (univ ×ˢ N₀) := by
        conv_rhs => rw [← πM.disintegrate κ]
        rw [Measure.compProd_apply_prod MeasurableSet.univ hN0_m, setLIntegral_univ]
      rw [this]
      show (P.map (fun h => (ambArcCode p k s h, h))) _ = 0
      rw [Measure.map_apply hpairm (MeasurableSet.univ.prod hN0_m)]
      rw [show (fun h => (ambArcCode p k s h, h)) ⁻¹' (univ ×ˢ N₀) = N₀ by ext h; simp]
      exact hN0_0
    filter_upwards [(lintegral_eq_zero_iff (κ.measurable_coe hN0_m)).1 hint] with U hU
    rw [ae_iff]; exact measure_mono_null hN0_sub hU
  have hU_eq_κ : ∀ᵐ U ∂P.map (ambArcCode p k s), ∀ᵐ h ∂κ U, ambArcCode p k s h = U := by
    have hm : MeasurableSet {q : Curve × HField | ambArcCode p k s q.2 = q.1} :=
      measurableSet_eq_fun (hU_m.comp measurable_snd) measurable_fst
    have h1 : ∀ᵐ q ∂πM, ambArcCode p k s q.2 = q.1 :=
      (ae_map_iff hpairm.aemeasurable hm).2 (Eventually.of_forall fun _ => rfl)
    rw [← πM.disintegrate κ] at h1
    simpa [hfst_π] using Measure.ae_ae_of_ae_compProd h1
  -- 2. Fixed universal `G_int`, `G_real`, `D_poly`, `R_poly`, `D_real`, `R_real` for `w₀ = p.actual k` and `sd = s.opp`!
  have h41 : N4_6.Launch41 k := fun N A B hN hA hB hAB => (IGBlueprint.n4_1 k hk.1).1 N A B hN hA hB hAB
  obtain ⟨G_int, hGint_m, hGint⟩ := N6_4.exists_interior_graphs hk.1 h41 s.opp
  choose G_real hGreal_m hGreal using fun q : SideRealCapIndex w₀ s.opp =>
    N4_6ReceiverCharts.exists_receiver_graphs hk.1 q.2.2.2.2 h41 s.opp
  have D_poly := fun cs : GoodPolyIndex w₀ s.opp => fun i : N6_4.IntDiskIndex N6_4.stdCap =>
    Classical.choice (
    N6_4.exists_int_disk_charts N6_4.stdCap_valid cs.2.choose_spec i)
  have R_poly := fun cs : GoodPolyIndex w₀ s.opp => fun i : N6_4.IntChartIndex N6_4.stdCap =>
    Classical.choice (
    N6_4.exists_int_receiver_charts N6_4.stdCap_valid cs.2.choose_spec w₀ i (D_poly cs i.1))
  have D_real := fun qr : SideRealCapIndex w₀ s.opp => fun i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap =>
    Classical.choice (
    N4_6ReceiverCharts.exists_disk_charts N6_4.stdCap_valid (N6_4.bankA_good hw₀ qr.2.1 qr.2.2.1 qr.2.2.2.1) i)
  have R_real := fun qr : SideRealCapIndex w₀ s.opp => fun i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap =>
    Classical.choice (
    N4_6ReceiverCharts.exists_receiver_charts N6_4.stdCap_valid (N6_4.bankA_good hw₀ qr.2.1 qr.2.2.1 qr.2.2.2.1) w₀ i (D_real qr i.1))
  -- Fixed `a` sample carrier on `P` (`FixedPolySamples` + `trace_ne_of_bad` + mark avoidance)!
  have hFixed_P : ∀ᵐ h ∂P,
      ∃ a : Stage, a.path = G_w h ∧
        FixedPolySamples k w₀ s.opp G_int G_real D_poly R_poly D_real R_real a h ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ s.opp.ray, a.path.run t = realPt z → -2 < w₀.cum s.opp |z| ∧ z ∉ w₀.marks) := by
    have h1 := ae_of_ae_map (hGwm.prodMk measurable_id).aemeasurable
      (hGwlaw.symm ▸ ae_fixedPolySamples hk hw₀ s.opp G_int hGint_m hGint G_real hGreal_m hGreal D_poly R_poly D_real R_real)
    have hmk_w0 := ae_of_ae_map (hGwm.prodMk measurable_id).aemeasurable
      (hGwlaw.symm ▸ ae_of_ae_map measurable_fst.aemeasurable
        ((N4_5ZT.paired_fst hk.1 hw₀.1).symm ▸ ae_avoid_side_marks_chord hk hw₀ s.opp))
    filter_upwards [h1, hmk_w0] with h ⟨a, hap, hsa⟩ hmk
    refine ⟨a, hap, hsa, fun t ht z hz hrun => ?_⟩
    obtain ⟨B, hp_a, hfr_a⟩ := hsa.2.2.2.2.2.1
    obtain ⟨τ, -, hτL, hτr, -⟩ := run_Ioo_eq_eta_alive hsa.1 hsa.2.1 hsa.2.2.1 hsa.2.2.2.1 ht
    have hηz : a.η τ = (z : ℂ) := OnePoint.coe_injective (hτr.symm.trans hrun)
    have hgt : -2 < w₀.cum s.opp |z| := by
      by_contra hle; push_neg at hle
      have hz0 : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h0 => by rw [h0] at hz; simp [Side.ray] at hz
      have hbad : InteractingSLE.Theorem14.SB.Vq.IsBadPoint w₀.xL w₀.xR w₀.ρL w₀.ρR (z : ℂ) := by
        refine ⟨Complex.ofReal_im z, ?_⟩
        cases hso : s.opp with
        | right =>
          have hz_pos : 0 < z := by simpa [Side.ray, Side.sign, hso] using hz
          rw [hso] at hle
          refine Or.inl ⟨by simpa using hz_pos.le, ?_⟩
          rw [Complex.ofReal_re]; unfold InteractingSLE.Theorem14.SB.Vq.wR
          rw [Finset.sum_filter]
          simp [Word.atSide, Side.select, Word.cum, Word.xR, Word.ρR, hso, abs_of_pos hz_pos, fun j : Fin w₀.right.length => show |(w₀.right[(j:ℕ)]).1| = (w₀.right[(j:ℕ)]).1 from abs_of_nonneg (hw₀.1.2.2.2 j)] at hle ⊢
          convert hle
          all_goals rfl
        | left =>
          have hz_neg : z < 0 := by simpa [Side.ray, Side.sign, hso] using hz
          rw [hso] at hle
          refine Or.inr ⟨by simpa using hz_neg.le, ?_⟩
          rw [Complex.ofReal_re]; unfold InteractingSLE.Theorem14.SB.Vq.wL
          rw [Finset.sum_filter]
          simp [Word.atSide, Side.select, Word.cum, Word.xL, Word.ρL, hso, abs_of_neg hz_neg, fun i : Fin w₀.left.length => show |(w₀.left[(i:ℕ)]).1| = -(w₀.left[(i:ℕ)]).1 from abs_of_nonpos (hw₀.1.2.1 i), neg_le_neg_iff] at hle ⊢
          convert hle
          all_goals rfl
      exact InteractingSLE.Theorem14.SB.Vr.trace_ne_of_bad hp_a hsa.1.1 hτL hbad hz0 hηz
    refine ⟨hgt, fun hzm => ?_⟩
    have hcr : crit k < w₀.cum s.opp |z| := by unfold crit; linarith [hk.2]
    exact hmk z hzm hz hcr (by rw [← hap]; exact ⟨t, Ioo_subset_Icc_self ht, hrun⟩)
  -- 3. `U`-a.e. geometry + opening prefix agreement on every `κ U`-fiber (BOTH `bottom ≤ 0` AND `0 < bottom`)!
  have hU_geom_P : ∀ᵐ U ∂P.map (ambArcCode p k s),
      U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
      (u_rem U).valid ∧ (∀ i, (u_rem U).diff i ≠ 0) ∧
      (∀ x : ℝ, 0 ≤ x → (u_rem U).val x ≤ 0) ∧
      physDescribes s (p.wall s) U (u_rem U) ∧
      (p.afterUp s (qU U) (u_rem U)).valid ∧ (p.afterUp s (qU U) (u_rem U)).endsOK ∧
      (u_rem U).bottom = 0 ∧ (u_rem U).top = 0 := by
    filter_upwards [hpush_κ hgeom, hU_eq_κ] with U hUg hUe
    obtain ⟨h, hgh, heh⟩ := (hUg.and hUe).exists
    subst heh
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hUs, hUh, hUopp, -, -, -, hdesc, hunp, huends, -, -, -⟩ := hgh
    have hpU := afterUp_opp_marks_and_cum hk hp hend hreq hUs hUh hUopp hdesc huends
    have hbot0 : (u_rem (ambArcCode p k s h)).bottom = 0 :=
      le_antisymm (Wall.val_zero hdesc.1 ▸ hunp 0 le_rfl) huends.1
    have htop0 : (u_rem (ambArcCode p k s h)).top = 0 := by
      let M_top : ℝ := 1 + ∑ i : (u_rem (ambArcCode p k s h)).Idx, (u_rem (ambArcCode p k s h)).pos i
      have hM0 : 0 ≤ M_top := by dsimp [M_top]; linarith [Finset.sum_nonneg (s := Finset.univ) (f := (u_rem (ambArcCode p k s h)).pos) fun i _ => (hdesc.1.2 i).le]
      have hval : (u_rem (ambArcCode p k s h)).val M_top = (u_rem (ambArcCode p k s h)).top := by
        unfold Wall.val Wall.top; congr 1
        refine Finset.sum_congr rfl fun i _ => if_pos ?_
        have hle := Finset.single_le_sum (fun j _ => (hdesc.1.2 j).le) (Finset.mem_univ i)
        dsimp [M_top]; linarith
      exact le_antisymm (hval ▸ hunp M_top hM0) huends.2
    exact ⟨hUs, hUh, hUopp, hdesc.1, hdesc.2.1, hunp, hdesc, hpU.1, hpU.2.1, hbot0, htop0⟩
  -- 4. Core fiber theorem: for `P.map (ambArcCode p k s)`-a.e. `U`, on `κ U`, letting `M' := G_{v_U} (R_inp (U, h))`:
  --    whenever `p.avoids (G_w h) ∨ p_U.avoids M'`, we have `M'.map (qU U).chart = G_w h`!
  have hw0_opp_gt : ∀ r : ℝ, 0 ≤ r → -2 < w₀.cum s.opp r := fun r hr => by
    have h1 := hopp r hr
    rw [ambientWord_cum_opp hp k s hr] at h1; unfold avoid at h1; linarith [hk.1]
  have hfiber_match : ∀ᵐ U ∂P.map (ambArcCode p k s),
      let p_U := p.afterUp s (qU U) (u_rem U)
      let v_U := p_U.actual k
      ∀ (G_v : HField → Curve), Measurable G_v → (v_U.field k).map (fun h' => (G_v h', h')) = paired k v_U →
        ∀ᵐ h ∂κ U, (p.avoids (G_w h) ∨ p_U.avoids (G_v (R_inp (U, h)))) →
          (G_v (R_inp (U, h))).map (qU U).chart = G_w h := by
    -- Prepare the opening prefix event ONCE on `P`, dispatching on `(p.wall s).bottom ≤ 0` vs `0 < (p.wall s).bottom`!
    by_cases hbot : (p.wall s).bottom ≤ 0
    · -- **SUBCASE A (`(p.wall s).bottom ≤ 0`)**: deterministic connector step 0 (`x₁ = s.sign * r₁`)!
      -- Use `opening_prefix_match_at_zero_inv` with ONE `U`-independent `G_id` family on `w₀`!
      have hw0_adj : (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0)).ready :=
        N5_2.ready_of_legal (legal_adjacent (Profile.actual_cum_zero_gt_neg_two hk hp hend .left)
          (Profile.actual_cum_zero_gt_neg_two hk hp hend .right))
      choose G_id hGid_m hGid using fun (η : ℚ) (hη : 0 < η) =>
        universal_launch_graph hk.1 (show (0 : ℝ) < (η : ℝ) by exact_mod_cast hη) hw0_adj
      have hGid_w0_P : ∀ᵐ h ∂P, ∀ (η : ℚ) (hη : 0 < η),
          (N37_3.idLaunch w₀).valid (N6_3Nest.semiNest (η : ℝ)) →
          (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k (N37_3.idLaunch w₀) →
          G_id η hη ((N37_3.idLaunch w₀).localField (N6_3Nest.semiNest (η : ℝ)) k h) =
            (N37_3.idLaunch w₀).segment (N6_3Nest.semiNest (η : ℝ)) (G_w h) := by
        have hq : ∀ η : ℚ, ∀ᵐ h ∂P, ∀ (hη : 0 < η),
            (N37_3.idLaunch w₀).valid (N6_3Nest.semiNest (η : ℝ)) →
            (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k (N37_3.idLaunch w₀) →
            G_id η hη ((N37_3.idLaunch w₀).localField (N6_3Nest.semiNest (η : ℝ)) k h) =
              (N37_3.idLaunch w₀).segment (N6_3Nest.semiNest (η : ℝ)) (G_w h) := fun η => by
          by_cases hc : ∃ (hη : 0 < η),
              (N37_3.idLaunch w₀).valid (N6_3Nest.semiNest (η : ℝ)) ∧
              (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k (N37_3.idLaunch w₀)
          · obtain ⟨hη, hv, hm⟩ := hc
            have h1 := ae_of_ae_map (hGwm.prodMk measurable_id).aemeasurable (hGwlaw.symm ▸ hGid η hη (N37_3.idLaunch w₀) hv hm)
            filter_upwards [h1] with h hh _ _ _; exact hh
          · exact Eventually.of_forall fun _ hη hv hm => (hc ⟨hη, hv, hm⟩).elim
        filter_upwards [ae_all_iff.2 hq] with h hh η hη hv hm; exact hh η hη hv hm
      -- Step 0 of `ambCursor p k s h` is a deterministic connector step (since `¬ (ambientWord p k s).ready`!)!
      have hnr0 : ¬ (ambientWord p k s).ready := by
        rw [ambientWord_ready_iff hk hp hend hreq]; linarith
      have hbot_eq0 : (p.wall s).bottom = 0 := le_antisymm hbot (hend s hreq).1
      -- On every `U`-fiber: `U` starts with `[0, x₁] ⊆ s.physicalRay` and stays away from `ball 0 (r₁ / 2) ∩ H`!
      filter_upwards [hU_geom_P, hκ_inp_law, hpush_κ hFixed_P, hpush_κ hGid_w0_P, hpush_κ hgeom,
        hpush_κ (ambCursor_terminates hk hp hend hreq hopp hsamp), hU_eq_κ] with
        U ⟨hUs, hUh, hUopp, huv, hud, hunp, hdesc, hpUv, hpUe, hubot0, hutop0⟩ hκ_law hFixU hGidU hGeomU hTermU hUeU
      intro _ _ G_v hGvm hGvlaw
      set p_U := p.afterUp s (qU U) (u_rem U)
      set v_U := p_U.actual k
      obtain ⟨-, -, hvU_rdy, hmk_iff, hcum_eq, hflank_eq⟩ := afterUp_opp_marks_and_cum hk hp hend hreq hUs hUh hUopp hdesc ⟨hubot0.ge, hutop0.ge⟩
      obtain ⟨-, hqU, hqU_s, hqF, hqL, hqU0, hqU1, hqU_b, -⟩ := incident_side_of_free hUs hUh hUopp
      -- Conformal at `0` for `qU U` via `ambCursor_step1_connector_geom`!
      have hU_conn_zero : ∃ r₀ > 0,
          (∀ x ∈ Ioo (-r₀) r₀, ∃ y : ℝ, (qU U).chart (realPt x) = realPt y ∧ (x < 0 → y < 0) ∧ (0 < x → 0 < y)) ∧
          (∀ x ∈ Ioo (-r₀) r₀, Tendsto (qU U).arg (𝓝[H] (x : ℂ)) (𝓝 0)) := by
        obtain ⟨h₀, ⟨hg₀, ht₀⟩, he₀⟩ := ((hGeomU.and hTermU).and hUeU).exists
        subst he₀
        -- From `hnr0`, step 0 is `connect`: either `forwardDist = ⊤` (so `U = alongRay s`, `qU = id`!) or finite `r₁ > 0`!
        by_cases hd0 : forwardDist s (ambientWord p k s) = ⊤
        · -- `U = alongRay s`, so `qU U` is a positive dilation of `id`!
          have hU_ray : ambArcCode p k s h₀ = alongRay s := by
            obtain ⟨m, hmN, hm0, hm1, -, -, hcw, -, hcp, hUeq, -, -, -, -, -, -, -, -, -, -, -, hconn, -⟩ := hg₀
            have hm_eq0 : m = 0 := by
              by_contra hne
              have hm_pos : 0 < m := Nat.pos_of_ne_zero hne
              have hd_1 : (ambCodeN p k s 1 h₀).1.2.2.1 = true := by simp [ambCodeN, stepCode, hnr0, hd0]
              have hd_m : (ambCodeN p k s m h₀).1.2.2.1 = true := by
                have : ambCodeN p k s m h₀ = (stepCode k s)^[m - 1] (ambCodeN p k s 1 h₀) := by
                  unfold ambCodeN; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm_pos]
                rw [this, stepCode_iterate_done k s _ _ hd_1]; exact hd_1
              exact absurd (hm0.symm.trans hd_m) (by decide)
            subst hm_eq0
            rw [← hcp, hUeq]
            have hE : (ambientWord p k s).sites s ∩ s.ray = ∅ := (forwardDist_eq_top_iff s _).1 hd0
            change ((ambBegin p k s h₀).step k s).past = alongRay s
            unfold Cursor.step
            rw [if_neg (by simp [ambBegin]), if_neg (show ¬ (ambBegin p k s h₀).w.ready from hnr0)]
            unfold Cursor.connect
            simp only [ambBegin, hE, ↓reduceIte, Cursor.complete]
            rw [N1_1.map_id]
            exact N7_3Geometry.const_join_eq (alongRay_start s)
          -- On `alongRay s`, `qU U` is a positive dilation `dilation a` (`a > 0`)!
          have hq_sc : StripChart (qU (ambArcCode p k s h₀)).chart (onSphere (qU (ambArcCode p k s h₀)).dom) (pt 0) pole := by
            have h5 := hqU.2.2.2.2.1
            rw [hqF, hqL, show (ambArcCode p k s h₀).run 0 = pt 0 from hUh.1,
              show (ambArcCode p k s h₀).run 1 = pole from (by rw [← curve_finish_eq_run_one]; exact hUh.2.1)] at h5
            exact h5
          have hdom_half : onSphere (qU (ambArcCode p k s h₀)).dom = half := by
            have h1 : H \ (ambArcCode p k s h₀).finiteTrace = H := by
              rw [hU_ray]
              ext z; simp only [mem_diff, and_iff_left_iff_imp]; intro hz hm
              have hzh : pt z ∈ half := ⟨z, hz, rfl⟩
              change pt z ∈ (alongRay s).trace at hm
              rw [trace_eq_ends_union_openTrace, alongRay_start, alongRay_finish, alongRay_openTrace] at hm
              rcases hm with (hm | hm) | ⟨r, -, hm⟩
              · exact N15_6P.realPt_not_half 0 (by rw [show realPt 0 = pt 0 by simp [realPt], ← hm]; exact hzh)
              · exact N15_6P.pole_not_half (hm ▸ hzh)
              · exact N15_6P.realPt_not_half _ (hm ▸ hzh)
            obtain ⟨z, hz, hcomp⟩ := hqU.2.2.2.1
            have hd : points (qU (ambArcCode p k s h₀)).dom = H := by
              refine hcomp.trans ?_
              rw [h1] at hz ⊢
              exact InteractingSLE.convex_H.isPreconnected.connectedComponentIn hz
            change pt '' points (qU (ambArcCode p k s h₀)).dom = pt '' H
            rw [hd]
          have hsc_id : StripChart id half (pt 0) pole := N17_2Close.stripChart_id
          obtain ⟨a, ha, hdil⟩ := N17_2Chart.stripChart_unique N15_6P.pole_not_half (hdom_half ▸ hq_sc) hsc_id
          refine ⟨1, one_pos, fun x hx => ⟨a * x, ?_, fun hxn => mul_neg_of_pos_of_neg ha hxn, fun hxp => mul_pos ha hxp⟩, fun x hx => ?_⟩
          · rw [hdil (N9_8.realPt_mem_closure_half x)]; simp [dilation, realPt, pt]; rfl
          · have harg_c : EqOn (qU (ambArcCode p k s h₀)).arg (fun _ => 0) H := by
              -- `deriv (localCoord (qU.chart)) z = a > 0`, so `qU.arg z = 0` everywhere on `H` (anchored at `s.opp.sign`)!
              have hder : ∀ z ∈ H, deriv (localCoord (qU (ambArcCode p k s h₀)).chart) z = (a : ℂ) := fun z hz => by
                have heq : EqOn (localCoord (qU (ambArcCode p k s h₀)).chart) (fun w => (a : ℂ) * w) H := fun w hw => by
                  change value ((qU (ambArcCode p k s h₀)).chart (pt w)) = (a : ℂ) * w
                  rw [hdil (N1_1.pt_mem_cl (le_of_lt hw))]; simp [dilation, value, pt]; rfl
                rw [heq.deriv QuantumZipper.isOpen_H hz]
                simpa using (hasDerivAt_id z |>.const_mul (a : ℂ)).deriv
              have harg_2pi : ∀ z ∈ H, ∃ n : ℤ, (qU (ambArcCode p k s h₀)).arg z = 2 * Real.pi * n := fun z hz => by
                have h2 := hqU.2.2.2.2.2.2.2.2.2.1.2 z hz
                rw [hder z hz] at h2
                have h3 := h2.2
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at h3
                have h4 : cis ((qU (ambArcCode p k s h₀)).arg z) = 1 :=
                  mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') (by rw [mul_one]; exact h3.symm)
                unfold cis at h4
                obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h4
                exact ⟨n, by have := congrArg Complex.im hn; simp at this; linarith⟩
              have hconst := const_of_continuous_int_mul (InteractingSLE.convex_H.isPreconnected)
                (N4_5J.pocket_facts hqU).2.2.2.2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)
                (fun z hz => by obtain ⟨n, hn⟩ := harg_2pi z hz; exact ⟨n, by rw [hn]; ring⟩)
              obtain ⟨c, hc⟩ := hconst
              have hray : s.opp.sign ∈ (qU (ambArcCode p k s h₀)).side.ray := by
                rw [hqU_s]; show 0 < s.opp.sign * s.opp.sign; rw [N4_5G.sign_sq]; norm_num
              have hlim := hqU.2.2.2.2.2.2.2.2.2.2 s.opp.sign hray
              haveI : (𝓝[QuantumZipper.H] ((s.opp.sign : ℝ) : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1
                (by rw [show QuantumZipper.H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]; simp)
              have hc0 : c = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => (hc z hz).symm)) hlim
              intro z hz; rw [hc z hz, hc0]
            exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => (harg_c hz).symm)
        · -- Finite `forwardDist`: step 0 connects along `[0, x₁] ⊆ s.physicalRay` (`x₁ = s.sign * r₁`, `r₁ > 0`),
          -- and all subsequent steps stay in `U.openTrace` away from `ball 0 (r₁ / 2) \ [0, x₁]`!
          set r₁ := (forwardDist s (ambientWord p k s)).toReal
          have hr₁ : 0 < r₁ := by
            have hne0 : forwardDist s (ambientWord p k s) ≠ 0 :=
              forwardDist_ne_zero (ambientWord_ordered hp k s) s
            exact ENNReal.toReal_pos hne0 hd0
          -- Because `U` is simple, starts at `pt 0`, contains `[0, x₁] ⊆ s.physicalRay` as its exact initial segment `U.part 0 t₁`,
          -- the tail `U.part t₁ 1` is compact and disjoint from `pt 0` (since `U` is simple and `t₁ > 0`), so it stays outside `ball 0 (r_tail)`!
          have hseg1 : ∀ x : ℝ, 0 ≤ x → x ≤ r₁ → realPt (s.sign * x) ∈ (ambArcCode p k s h₀).trace := by
            intro x hx0 hxr
            -- Step 0 past is `Curve.ofRaw (rawLine (s.sign * r₁))`, whose trace is `{realPt (s.sign * t) | t ∈ [0, r₁]}`,
            -- and `past` only grows by `join` at every step up to `ambArcCode`!
            obtain ⟨m, hmN, hm0, hm1, -, -, hcw, -, hcp, hUeq, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hg₀
            have hpast1_sub : (ambCursor p k s h₀ 1).past.trace ⊆ (ambArcCode p k s h₀).trace := by
              rw [← hcp, hUeq]
              have hgrow : ∀ n ≥ 1, (ambCursor p k s h₀ 1).past.trace ⊆ (ambCursor p k s h₀ n).past.trace := fun n hn => by
                induction n, hn using Nat.le_induction with
                | base => exact subset_rfl
                | succ n hn ih => exact ih.trans (ambCursor_past_mono n (ht₀.1 n).2.2.2.2.2.2.2.1 (ht₀.1 n).2.2.2.2.2.2.2.2.2.2.1
                  fun hd hr => ((ht₀.1 n).2.2.2.2.2.2.2.2.2.2.2 hd hr).1)
              exact hgrow (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
            have hstep0 : (ambCursor p k s h₀ 1).past = Curve.ofRaw (N42_1RecordOperations.rawLine (s.sign * r₁)) := by
              have hE : (ambientWord p k s).sites s ∩ s.ray ≠ ∅ := fun h =>
                hd0 ((forwardDist_eq_top_iff s _).2 h)
              have hr₁E : r₁ = sInf (abs '' ((ambientWord p k s).sites s ∩ s.ray)) := forwardDist_toReal_eq hE
              change ((ambBegin p k s h₀).step k s).past = _
              unfold Cursor.step
              rw [if_neg (by simp [ambBegin]), if_neg (show ¬ (ambBegin p k s h₀).w.ready from hnr0)]
              unfold Cursor.connect
              simp only [ambBegin, hE, ↓reduceIte]
              rw [N1_1.map_id, N42_1RecordOperations.linePiece_eq, hr₁E]
              exact N7_3Geometry.const_join_eq (by rw [linePiece_start]; rfl)
            refine hpast1_sub ?_
            rw [hstep0, N4_1.trace_ofRaw]
            exact ⟨⟨x / r₁, div_nonneg hx0 hr₁.le, (div_le_one hr₁).2 hxr⟩, by
              change realPt (x / r₁ * (s.sign * r₁)) = realPt (s.sign * x)
              congr 1; field_simp⟩
          -- By simplicity of `U`, `realPt (s.sign * r₁) = U.run t₁` with `t₁ ∈ Ioo 0 1`, `U.part 0 t₁` is the segment `[0, x₁]`,
          -- and `U.part t₁ 1` is compact & misses `pt 0`, hence misses `ball 0 r₂` for some `0 < r₂ ≤ r₁`!
          obtain ⟨t₁, ht₁, hUt₁⟩ := hseg1 r₁ hr₁.le le_rfl
          have ht₁0 : 0 < t₁ := lt_of_le_of_ne ht₁.1 fun h0 => by
            have : realPt (s.sign * r₁) = pt 0 := hUt₁.symm.trans (by rw [← h0, ← curve_start_eq_run_zero, hUh.1])
            have : s.sign * r₁ = 0 := N61_1.realPt_injective this
            exact (mul_ne_zero (by cases s <;> simp [Side.sign]) hr₁.ne') this
          have ht₁1 : t₁ < 1 := lt_of_le_of_ne ht₁.2 fun h1 =>
            OnePoint.coe_ne_infty _ (hUt₁.symm.trans (by rw [h1, ← curve_finish_eq_run_one]; exact hUh.2.1))
          have htail_cl : IsClosed (ambArcCode p k s h₀ |>.part t₁ 1).trace := N9_8.isClosed_trace _
          have h0_not_tail : pt 0 ∉ (ambArcCode p k s h₀ |>.part t₁ 1).trace := by
            rw [N15_1.trace_part _ ht₁.1 ht₁.2 le_rfl]; rintro ⟨u, hu, hu0⟩
            have := hUs ⟨ht₁.1.trans hu.1, hu.2⟩ unitInterval.zero_mem (hu0.trans (curve_start_eq_run_zero _ ▸ hUh.1).symm)
            linarith [ht₁0, hu.1]
          obtain ⟨r₂, hr₂, hr₂_b⟩ := Metric.isOpen_iff.1 (htail_cl.isOpen_compl.preimage OnePoint.continuous_coe) (0 : ℂ) h0_not_tail
          set r' := min r₁ r₂
          have hr' : 0 < r' := lt_min hr₁ hr₂
          -- `U.part 0 t₁` equals the exact segment `[0, x₁]` (since `[0, x₁] ⊆ U.trace`, simple, same endpoints!):
          have hpart_eq : ((ambArcCode p k s h₀).part 0 t₁).trace = realPt '' ((s.sign * ·) '' Icc 0 r₁) := by
            let Lseg := Curve.ofRaw (N42_1RecordOperations.rawLine (s.sign * r₁))
            have hLs : Lseg.Simple := by
              change (Curve.ofRaw (N42_1RecordOperations.rawLine (s.sign * r₁))).Simple
              rw [N42_1RecordOperations.linePiece_eq]
              exact linePiece_simple (mul_ne_zero (by cases s <;> simp [Side.sign]) hr₁.ne').symm
            have hL0 : Lseg.start = pt 0 := by
              change (Curve.ofRaw (N42_1RecordOperations.rawLine (s.sign * r₁))).start = pt 0
              rw [N42_1RecordOperations.linePiece_eq, linePiece_start]; rfl
            have hL1 : Lseg.finish = realPt (s.sign * r₁) := by
              change (Curve.ofRaw (N42_1RecordOperations.rawLine (s.sign * r₁))).finish = realPt (s.sign * r₁)
              rw [N42_1RecordOperations.linePiece_eq, linePiece_finish]
            have hLtr : Lseg.trace = realPt '' ((s.sign * ·) '' Icc 0 r₁) := by
              rw [N4_1.trace_ofRaw]; ext p; constructor
              · rintro ⟨u, rfl⟩; exact ⟨s.sign * (r₁ * u), ⟨r₁ * u, ⟨mul_nonneg hr₁.le u.2.1, mul_le_of_le_one_right hr₁.le u.2.2⟩, rfl⟩, by simp only [N42_1RecordOperations.rawLine, ContinuousMap.coe_mk]; exact congrArg realPt (by ring)⟩
              · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨⟨x / r₁, div_nonneg hx.1 hr₁.le, (div_le_one hr₁).2 hx.2⟩, by simp only [N42_1RecordOperations.rawLine, ContinuousMap.coe_mk]; exact congrArg realPt (by field_simp)⟩
            have hL_sub : Lseg.trace ⊆ (ambArcCode p k s h₀).trace := by
              rw [hLtr]; rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hseg1 x hx.1 hx.2
            obtain ⟨s₀, hs₀, heq⟩ := prefix_of_trace_sub hLs hUs
              hL0 hUh.1
              (by rw [hL1]; exact fun h0 => mul_ne_zero (by cases s <;> simp [Side.sign]) hr₁.ne' (N61_1.realPt_injective h0))
              (by rw [hL1, hUh.2.1]; exact OnePoint.coe_ne_infty _)
              (fun q hq0 hq1 => hL_sub ⟨(q : ℝ), ⟨hq0, hq1⟩, rfl⟩)
            have hs0_eq : s₀ = t₁ := hUs (Ioo_subset_Icc_self hs₀) ht₁ (by
              have hfn := congrArg Curve.finish heq
              rw [N31_6.finish_part] at hfn
              simpa [hL1, hUt₁] using hfn.symm)
            rw [← hs0_eq, ← heq, hLtr]
          refine ambCursor_step1_connector_geom hk hp hend hreq hbot hUs hUh hUopp hr'
            (fun x hx0 hxr => hseg1 x hx0 (hxr.trans (min_le_left _ _))) (fun y hy z hz => ?_)
          by_cases hzB : z ∈ pt '' ball (0 : ℂ) (r' / 2)
          · right; right
            obtain ⟨t, ht, rfl⟩ := hz
            have ht_le : t ≤ t₁ := by
              by_contra hgt; push_neg at hgt
              obtain ⟨w, hwB, hwq⟩ := hzB
              have hw_r2 : w ∈ ball (0 : ℂ) r₂ := ball_subset_ball (by linarith [min_le_right r₁ r₂]) hwB
              exact hr₂_b hw_r2 (by rw [N15_1.trace_part _ ht₁.1 ht₁.2 le_rfl]; exact ⟨t, ⟨hgt.le, ht.2.le⟩, hwq.symm⟩)
            have hmem : (ambArcCode p k s h₀).run t ∈ ((ambArcCode p k s h₀).part 0 t₁).trace := by
              rw [N15_1.trace_part _ le_rfl ht₁.1 ht₁.2]; exact ⟨t, ⟨ht.1.le, ht_le⟩, rfl⟩
            rw [hpart_eq] at hmem
            obtain ⟨_, ⟨x, hx, rfl⟩, hx_eq⟩ := hmem
            have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun h0 => by
              have : (ambArcCode p k s h₀).run t = (ambArcCode p k s h₀).run 0 := by
                rw [← hx_eq, ← h0]; change realPt (s.sign * 0) = _; rw [mul_zero, ← curve_start_eq_run_zero, hUh.1]; rfl
              exact ht.1.ne' (hUs (Ioo_subset_Icc_self ht) unitInterval.zero_mem this)
            have hx_lt : x < r' := by
              obtain ⟨w, hwB, hwq⟩ := hzB
              have hw_eq : w = ((s.sign * x : ℝ) : ℂ) := OnePoint.coe_injective (hwq.trans hx_eq.symm)
              rw [hw_eq, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, N14_1.abs_sign,
                one_mul, abs_of_pos hx0] at hwB
              linarith
            exact ⟨x, ⟨hx0, hx_lt⟩, hx_eq.symm⟩
          · exact Or.inr (Or.inl hzB)
      obtain ⟨r₀, hr₀, hreal_both, harg0⟩ := hU_conn_zero
      -- `v_U.cum d 0 = w₀.cum d 0` on BOTH sides (since `u_rem.bottom = 0 = (p.wall s).bottom`!)
      have heq0_U : ∀ d, v_U.cum d 0 = w₀.cum d 0 := fun d => by
        by_cases hds : d = s
        · rw [hds]
          rw [Profile.actual_cum_required hpUv k ((Profile.afterUp_required_iff _ _ _ _ _).2 hreq) le_rfl,
            Profile.actual_cum_required hp k hreq le_rfl]
          simp only [p_U, Profile.afterUp, ↓reduceIte, Wall.val_zero huv, Wall.val_zero (hp.1 s), hubot0, hbot_eq0]
        · have hdo : d = s.opp := by cases s <;> cases d <;> simp_all [Side.opp]
          subst hdo
          by_cases hropp : p.required s.opp
          · rw [Profile.actual_cum_required hpUv k ((Profile.afterUp_required_iff _ _ _ _ _).2 hropp) le_rfl,
              Profile.actual_cum_required hp k hropp le_rfl]
            have hw_opp : p_U.wall s.opp = (p.wall s.opp).inSide (qU U) := by simp [p_U, Profile.afterUp, hds, hropp]
            rw [hw_opp, Wall.val_zero (hpUv.1 s.opp |> fun h => by rwa [← hw_opp]), Wall.val_zero (hp.1 s.opp)]; rfl
          · rw [Profile.actual_cum_free k (fun h => hropp ((Profile.afterUp_required_iff _ _ _ _ _).1 h)) le_rfl,
              Profile.actual_cum_free k hropp le_rfl]; rfl
      obtain ⟨η, hη, hid_v, hid_m, hLinv_v, hLinv_m, hfld_id, hGid_v, hseg_v⟩ :=
        opening_prefix_match_at_zero_inv hk.1 hw₀ hvU_rdy heq0_U hqU hqU0 hqU1 hr₀ hreal_both harg0 G_id hGid
      -- Choose pocket-side `D_polyB`, `R_polyB`, `D_realB`, `R_realB` for THIS FIXED `U` and apply `ae_pocketPolySamples`!
      have D_polyB := fun (cs : GoodPolyIndex w₀ s.opp)
          (hg : (polyBankB v_U (qU U) cs.1).good N6_4.stdCap (polyBankVal w₀ s.opp cs.1) s.opp)
          (i : N6_4.IntDiskIndex N6_4.stdCap) =>
          Classical.choice (N6_4.exists_int_disk_charts N6_4.stdCap_valid hg i)
      have R_polyB := fun (cs : GoodPolyIndex w₀ s.opp)
          (hg : (polyBankB v_U (qU U) cs.1).good N6_4.stdCap (polyBankVal w₀ s.opp cs.1) s.opp)
          (i : N6_4.IntChartIndex N6_4.stdCap) =>
          Classical.choice (N6_4.exists_int_receiver_charts N6_4.stdCap_valid hg v_U i (D_polyB cs hg i.1))
      have D_realB := fun (qr : SideRealCapIndex w₀ s.opp)
          (hg : (bankB_inv v_U (qU U) qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum s.opp |(qr.1.1 : ℝ) - qr.1.2|) s.opp)
          (i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap) =>
          Classical.choice (N4_6ReceiverCharts.exists_disk_charts N6_4.stdCap_valid hg i)
      have R_realB := fun (qr : SideRealCapIndex w₀ s.opp)
          (hg : (bankB_inv v_U (qU U) qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum s.opp |(qr.1.1 : ℝ) - qr.1.2|) s.opp)
          (i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap) =>
          Classical.choice (N4_6ReceiverCharts.exists_receiver_charts N6_4.stdCap_valid hg v_U i (D_realB qr hg i.1))
      have hPoc_v := ae_pocketPolySamples hk hvU_rdy s.opp (qU U) G_int hGint_m hGint G_real hGreal_m hGreal D_polyB R_polyB D_realB R_realB
      -- Also `v_U` avoids active flanks `O_U := {x ∈ s.ray | (qU U).chart (realPt x) ∈ half}` AND `s.opp`-marks!
      let O_U : Set ℝ := {x ∈ s.ray | (qU U).chart (realPt x) ∈ half}
      have hOU_open : IsOpen O_U := by
        have hhalf_op : IsOpen half := by
          have : half = pt '' H := by ext p; simp [half, pt]
          rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H
        have hcont : Continuous (fun x : ℝ => (qU U).chart (realPt x)) :=
          hqU.2.2.2.2.1.1.1.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
            fun x => N9_8.realPt_mem_closure_half x
        exact (N14_1.isOpen_ray s).inter (hhalf_op.preimage hcont)
      have hAv_OU := ae_avoid_open_reading_ge hk hvU_rdy s hOU_open (fun _ hx => hx.1)
        (fun x hx => (hflank_eq x hx.1 hx.2).ge)
      -- Pull `paired k v_U`-a.e. properties back along `h ↦ (G_v (R_inp (U, h)), R_inp (U, h))` on `κ U`!
      have hκ_pair : (κ U).map (fun h => (G_v (R_inp (U, h)), R_inp (U, h))) = paired k v_U := by
        rw [← hGvlaw, ← hκ_law, Measure.map_map (show Measurable (fun h : HField => (G_v h, h)) from hGvm.prodMk measurable_id) (hRm U)]
        rfl
      have hm_κv : Measurable (fun h : HField => (G_v (R_inp (U, h)), R_inp (U, h))) :=
        (hGvm.prodMk measurable_id).comp (hRm U)
      have hPoc_κ := ae_of_ae_map hm_κv.aemeasurable (hκ_pair.symm ▸ hPoc_v)
      have hGid_κ := ae_of_ae_map hm_κv.aemeasurable (hκ_pair.symm ▸ hGid_v)
      have hOU_κ := ae_of_ae_map hm_κv.aemeasurable
        (hκ_pair.symm ▸ ae_of_ae_map measurable_fst.aemeasurable ((N4_5ZT.paired_fst hk.1 hvU_rdy.1).symm ▸ hAv_OU))
      -- Helper: any `z ∈ closure half \ {pt 0, pole}` with `(qU U).chart z ∈ s.physicalRay` MUST lie in `s.physicalRay`!
      have hqU_pre_sray : ∀ z ∈ closure half, z ≠ pt 0 → z ≠ pole → (qU U).chart z ∈ s.physicalRay → z ∈ s.physicalRay := by
        intro z hzcl hz0 hz1 hqs
        have hbase_opp : (qU U).chart '' s.opp.physicalRay = s.opp.physicalRay := by
          have := hqU_b; unfold Pocket.base bank at this; rwa [hqU_s] at this
        rcases mem_closure_half_cases Side.left hzcl with hzH | rfl | rfl | hzL | hzR
        · exfalso
          have hmem_dom : (qU U).chart z ∈ onSphere (qU U).dom := hqU.2.2.2.2.1.1.1.1.2.2.1.1 hzH
          have hmem_half : (qU U).chart z ∈ half := by
            obtain ⟨w, hw, hwz⟩ := hmem_dom
            obtain ⟨z0, -, hcomp0⟩ := hqU.2.2.2.1
            rw [hcomp0] at hw
            exact ⟨w, (connectedComponentIn_subset _ _ hw).1, hwz⟩
          obtain ⟨x, -, hx⟩ := hqs; exact N15_6P.realPt_not_half x (hx ▸ hmem_half)
        · exact (hz0 rfl).elim
        · exact (hz1 rfl).elim
        · cases s with
          | left => exact hzL
          | right =>
            exfalso
            have hq_opp : (qU U).chart z ∈ Side.left.physicalRay := hbase_opp ▸ ⟨z, hzL, rfl⟩
            obtain ⟨x, hx, hxe⟩ := hqs; obtain ⟨y, hy, hye⟩ := hq_opp
            have := N61_1.realPt_injective (hxe.trans hye.symm)
            simp [Side.ray, Side.sign] at hx hy; linarith
        · cases s with
          | right => exact hzR
          | left =>
            exfalso
            have hq_opp : (qU U).chart z ∈ Side.right.physicalRay := hbase_opp ▸ ⟨z, hzR, rfl⟩
            obtain ⟨x, hx, hxe⟩ := hqs; obtain ⟨y, hy, hye⟩ := hq_opp
            have := N61_1.realPt_injective (hxe.trans hye.symm)
            simp [Side.ray, Side.sign] at hx hy; linarith
      -- Now apply `pocket_prefix_continue` (`sd = s.opp`) on `κ U`-a.e. `h`!
      filter_upwards [hFixU, hGidU, hPoc_κ, hGid_κ, hOU_κ] with h hFix_h hGid_a hPoc_h hGid_b hOU_b
      intro hav
      obtain ⟨a, hap, hsa, hbad_a⟩ := hFix_h
      obtain ⟨b, hbp, hsb⟩ := hPoc_h
      rw [← hbp, ← hap]
      have ha_s : a.path.Simple := by obtain ⟨B, hp_a, hfr_a⟩ := hsa.2.2.2.2.2.1; exact stage_path_simple_of_sle hw₀ hfr_a hsa.1 hsa.2.2.2.1 hsa.2.2.2.2.1 hp_a
      have hb_s : b.path.Simple := by obtain ⟨B, hp_b, hfr_b⟩ := hsb.2.2.2.2.2.1; exact stage_path_simple_of_sle hvU_rdy hfr_b hsb.1 hsb.2.2.2.1 hsb.2.2.2.2.1 hp_b
      have ha_tr : a.path.trace ⊆ closure half := stage_path_trace_sub_closure_half hsa.1
      have hb_tr : b.path.trace ⊆ closure half := stage_path_trace_sub_closure_half hsb.1
      have ha_0 : a.path.start = pt 0 := stage_path_start_eq_zero hsa.1
      have hb_0 : b.path.start = pt 0 := stage_path_start_eq_zero hsb.1
      have hReq_h : R_inp (U, h) = (qU U).inPocket k h := hRinp_eq U h hUs hUh hUopp
      have hOU_b' := hOU_b
      rw [show G_v (R_inp (U, h)) = b.path by first | exact hbp.symm | (rw [hReq_h]; exact hbp.symm)] at hOU_b'
      -- Opening prefix from `hGid_a` + `hGid_b` + `hfld_id` + `hseg_v`!
      have hstart : ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ s₀ ∈ Ioo (0 : ℝ) 1, (b.path.part 0 t₀).map (qU U).chart = a.path.part 0 s₀ := by
        rw [hReq_h] at hGid_b hbp
        have hseg_eq : (b.path.through (InverseOn (qU U).chart (closure half) '' (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace)).map (qU U).chart =
            a.path.through (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace := by
          have h1 := hGid_a η hη hid_v hid_m
          rw [← hfld_id h, hGid_b, ← hbp, ← hap, ← hseg_v b.path hb_0 hb_tr] at h1
          rw [N37_3.segment_id (N6_3Nest.semiNest_valid (by exact_mod_cast hη)) _ ha_0 ha_tr] at h1
          exact h1
        set t₀ := b.path.firstTime (InverseOn (qU U).chart (closure half) '' (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace)
        set s₀ := a.path.firstTime (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace
        have hseg' : (b.path.part 0 t₀).map (qU U).chart = a.path.part 0 s₀ := hseg_eq
        -- Check `s₀ < 1` and `t₀ < 1` under `hav : p.avoids (G_w h) ∨ p_U.avoids (G_v (R_inp (U, h)))`!
        have hs0_lt1 : s₀ < 1 := by
          by_contra hge; push_neg at hge
          have hs1 : s₀ = 1 := le_antisymm (N15_3G1Cut.firstTime_mem _ _).2 hge
          rcases hav with hav_a | hav_b
          · have ha_fin : a.path.finish = pole := hap.symm ▸ hav_a.1
            have htr := N4_1.segment_trace_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη)) hid_v ha_0 ha_tr
            rw [show (N37_3.idLaunch w₀).embed '' (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace = (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace from image_id _, Curve.through,
              show a.path.firstTime (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace = 1 from hs1, N1_1.part_zero_one] at htr
            exact hid_v.2.2.2.2.2.1 (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη)))
              (htr (ha_fin ▸ ⟨1, unitInterval.one_mem, rfl⟩)))
          · have hb_fin : b.path.finish = pole := by rw [hReq_h, ← hbp] at hav_b; exact hav_b.1
            have ht0_lt1' : t₀ < 1 := by
              by_contra hge'; push_neg at hge'
              have ht1 : t₀ = 1 := le_antisymm (N15_3G1Cut.firstTime_mem _ _).2 hge'
              have htr := N4_1.segment_trace_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη)) hLinv_v hb_0 hb_tr
              rw [Curve.through, show b.path.firstTime (InverseOn (qU U).chart (closure half) '' (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace) = 1 from ht1, N1_1.part_zero_one] at htr
              exact hLinv_v.2.2.2.2.2.1 (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη)))
                (htr (hb_fin ▸ ⟨1, unitInterval.one_mem, rfl⟩)))
            rw [hs1, N1_1.part_zero_one] at hseg'
            have htr_part : (b.path.part 0 t₀).trace ⊆ closure half := (N30_1Subparts.trace_part_subset le_rfl (show (0:ℝ) ≤ t₀ from (N15_3G1Cut.firstTime_mem _ _).1) (show t₀ ≤ 1 from (N15_3G1Cut.firstTime_mem _ _).2)).trans hb_tr
            have ht0_pos' : 0 < t₀ := (N15_3G1Cut.firstTime_mem _ _).1.lt_of_ne fun h0 => by
              have h1 := congrArg Curve.finish hseg'
              rw [show t₀ = 0 from h0.symm, part_self_eq_const, ← curve_start_eq_run_zero, hb_0, map_const_eq, show (qU U).chart (pt 0) = pt 0 from hqU0] at h1
              exact zero_ne_one (ha_s unitInterval.zero_mem unitInterval.one_mem (ha_0.trans ((curve_finish_const _).symm.trans (h1.trans (curve_finish_eq_run_one _)))))
            have ha_fin_eq : (qU U).chart (b.path.run t₀) = a.path.finish := by
              have h1 := congrArg Curve.finish hseg'
              have hps := N4_5B.simple_part hb_s le_rfl ht0_pos' (N15_3G1Cut.firstTime_mem _ _).2
              rw [(N6_4.map_simple_ends isClosed_closure.isCompact htr_part hqU.2.2.2.2.1.1.1.2 hqU.2.2.2.2.1.2 hps).2.2,
                N31_6.finish_part] at h1
              exact h1
            have hbt_ne1 : b.path.run t₀ ≠ pole := fun hp =>
              ht0_lt1'.ne (hb_s (N15_3G1Cut.firstTime_mem _ _) unitInterval.one_mem (hp.trans (curve_finish_eq_run_one _ ▸ hb_fin).symm))
            have hbt_ne0 : b.path.run t₀ ≠ pt 0 := fun h0 =>
              ht0_pos'.ne' (hb_s (N15_3G1Cut.firstTime_mem _ _) unitInterval.zero_mem (h0.trans (curve_start_eq_run_zero _ ▸ hb_0).symm))
            have ha_fin_ne : a.path.finish ≠ pole := fun hp =>
              hbt_ne1 (hqU.2.2.2.2.1.2 (hb_tr ⟨t₀, N15_3G1Cut.firstTime_mem _ _, rfl⟩) N17_2Chart.pole_mem (ha_fin_eq.trans (hp.trans hqU1.symm)))
            have halife_ne : a.life ≠ ⊤ := fun ht => ha_fin_ne (N42_1InfiniteGeometry.infinite_geometry hsa.1 hsa.2.2.2.2.1 ht).2.1
            obtain ⟨B_a, hp_a, hfr_a⟩ := hsa.2.2.2.2.2.1
            obtain ⟨x₀, hx₀, hx₀_fin, -, -, -⟩ := finite_life_endpoint_on_side hk.1 hw₀ hw0_opp_gt hfr_a hsa.1
              hsa.2.2.2.2.1 hp_a halife_ne
            have hbt_sray : b.path.run t₀ ∈ s.physicalRay :=
              hqU_pre_sray _ (hb_tr ⟨t₀, N15_3G1Cut.firstTime_mem _ _, rfl⟩) hbt_ne0 hbt_ne1 (show (qU U).chart (b.path.run t₀) ∈ s.physicalRay by rw [ha_fin_eq]; exact hx₀_fin ▸ ⟨x₀, hx₀, rfl⟩)
            rw [hReq_h, ← hbp] at hav_b
            exact Set.disjoint_left.1 (hav_b.2 s ((Profile.afterUp_required_iff _ _ _ _ _).2 hreq)) ⟨t₀, N15_3G1Cut.firstTime_mem _ _, rfl⟩ hbt_sray
        have hs0_pos : 0 < s₀ := (N15_3G1Cut.firstTime_mem _ _).1.lt_of_ne fun h0 => by
          have hne_S : {t : ℝ | t ∈ unitInterval ∧ a.path.run t ∈ (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace}.Nonempty := by
            by_contra hem
            have : s₀ = 1 := by
              show sInf (insert 1 {t : ℝ | t ∈ unitInterval ∧ a.path.run t ∈ (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace}) = 1
              rw [Set.not_nonempty_iff_eq_empty.1 hem]; simp
            exact hs0_lt1.ne this
          have hm : a.path.run s₀ ∈ (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace := by
            have : s₀ = sInf {t : ℝ | t ∈ unitInterval ∧ a.path.run t ∈ (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace} := by
              show sInf (insert 1 {t : ℝ | t ∈ unitInterval ∧ a.path.run t ∈ (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace}) = _
              have ⟨x, hx⟩ := hne_S
              rw [csInf_insert ⟨0, fun _ h => h.1.1⟩ ⟨x, hx⟩]
              exact inf_eq_right.2 ((csInf_le ⟨0, fun _ h => h.1.1⟩ hx).trans hx.1.2)
            have hcl := ((ContinuousOn.preimage_isClosed_of_isClosed (N1_2.continuousOn_run _) isClosed_Icc (N9_8.isClosed_trace _)).csInf_mem hne_S ⟨0, fun _ h => h.1.1⟩).2
            exact (congrArg (fun t => a.path.run t ∈ (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace) this).mpr hcl
          rw [show s₀ = 0 from h0.symm, ← curve_start_eq_run_zero, ha_0] at hm
          have hηr : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
          have h2 := norm_eq_of_mem_semiCap_edge hηr hm
          rw [norm_zero] at h2; linarith
        have ht0_pos : 0 < t₀ := (N15_3G1Cut.firstTime_mem _ _).1.lt_of_ne fun h0 => by
          have hfin0 : ((b.path.through (InverseOn (qU U).chart (closure half) '' (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace)).map (qU U).chart).finish = pt 0 := by
            change ((b.path.part 0 t₀).map (qU U).chart).finish = pt 0
            rw [show t₀ = 0 from h0.symm, part_self_eq_const, ← curve_start_eq_run_zero, hb_0, map_const_eq]; exact (curve_finish_const _).trans hqU0
          rw [show (b.path.through (InverseOn (qU U).chart (closure half) '' (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace)).map (qU U).chart = a.path.part 0 s₀ from hseg', N31_6.finish_part] at hfin0
          exact hs0_pos.ne' (ha_s (N15_3G1Cut.firstTime_mem _ _) unitInterval.zero_mem (hfin0.trans (curve_start_eq_run_zero _ ▸ ha_0).symm))
        have ht0_lt1 : t₀ < 1 := by
          rcases lt_or_eq_of_le (N15_3G1Cut.firstTime_mem _ _).2 with hlt | h1
          · exact hlt
          · exfalso
            rcases hav with hav_a | hav_b
            · rw [show t₀ = 1 from h1, N1_1.part_zero_one] at hseg'
              have hbfin : (qU U).chart b.path.finish = a.path.run s₀ := by
                have := congrArg Curve.finish hseg'
                rw [(N6_4.map_simple_ends isClosed_closure.isCompact hb_tr hqU.2.2.2.2.1.1.1.2 hqU.2.2.2.2.1.2 hb_s).2.2,
                  N31_6.finish_part] at this
                exact this
              have ha_fin : a.path.finish = pole := hap.symm ▸ hav_a.1
              have hb_fin_ne : b.path.finish ≠ pole := fun hp => by
                rw [hp, show (qU U).chart pole = pole from hqU1] at hbfin
                exact hs0_lt1.ne (ha_s (N15_3G1Cut.firstTime_mem _ _) unitInterval.one_mem (hbfin.symm.trans (curve_finish_eq_run_one _ ▸ ha_fin).symm))
              have hblife_ne : b.life ≠ ⊤ := fun ht => hb_fin_ne (N42_1InfiniteGeometry.infinite_geometry hsb.1 hsb.2.2.2.2.1 ht).2.1
              obtain ⟨B_b, hp_b, hfr_b⟩ := hsb.2.2.2.2.2.1
              have hvU_opp_gt : ∀ r : ℝ, 0 ≤ r → -2 < v_U.cum s.opp r := fun r hr => by
                rcases hr.eq_or_lt with rfl | hr0
                · exact Profile.actual_cum_zero_gt_neg_two hk hpUv hpUe s.opp
                · have hxr : s.opp.sign * r ∈ s.opp.ray := by show 0 < s.opp.sign * (s.opp.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr0
                  have habs : |s.opp.sign * r| = r := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr0]
                  rw [← habs, hcum_eq _ hxr]
                  exact hw0_opp_gt |(qU U).atReal (s.opp.sign * r)| (abs_nonneg _)
              obtain ⟨x₀, hx₀, hx₀_fin, -, -, -⟩ := finite_life_endpoint_on_side hk.1 hvU_rdy hvU_opp_gt hfr_b
                hsb.1 hsb.2.2.2.2.1 hp_b hblife_ne
              have hq_mem : (qU U).chart (realPt x₀) ∈ U.openTrace := by
                have hb := (incident_side_of_free hUs hUh hUopp).2.2.2.2.2.2.2.2
                have hso : s.opp.opp = s := by cases s <;> rfl
                rw [hso] at hb; exact hb ▸ ⟨realPt x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩
              by_cases hH : (qU U).chart (realPt x₀) ∈ half
              · exact Set.disjoint_left.1 hOU_b' (show x₀ ∈ b.path.realTrace from (show realPt x₀ ∈ b.path.trace by rw [← hx₀_fin, curve_finish_eq_run_one]; exact ⟨1, unitInterval.one_mem, rfl⟩)) ⟨hx₀, hH⟩
              · have hphys : (qU U).chart (realPt x₀) ∈ s.physicalRay := by
                  rcases mem_closure_half_cases Side.left (hUh.2.2 (Set.image_mono Set.Ioo_subset_Icc_self hq_mem)) with h1' | h0 | h1' | hL | hR
                  · exact (hH h1').elim
                  · exfalso; obtain ⟨u, hu, hu0⟩ := hq_mem; exact hu.1.ne' (hUs (Ioo_subset_Icc_self hu) unitInterval.zero_mem (hu0.trans (h0.trans (curve_start_eq_run_zero U ▸ hUh.1).symm)))
                  · exfalso; obtain ⟨u, hu, hu1⟩ := hq_mem; exact hu.2.ne (hUs (Ioo_subset_Icc_self hu) unitInterval.one_mem (hu1.trans (h1'.trans (curve_finish_eq_run_one U ▸ hUh.2.1).symm)))
                  · cases s with | left => exact hL | right => exfalso; obtain ⟨y, hy, hye⟩ := hL; exact Set.disjoint_left.1 hUopp (show realPt y ∈ U.trace by rw [hye]; exact Set.image_mono Set.Ioo_subset_Icc_self hq_mem) hy
                  · cases s with | right => exact hR | left => exfalso; obtain ⟨y, hy, hye⟩ := hR; exact Set.disjoint_left.1 hUopp (show realPt y ∈ U.trace by rw [hye]; exact Set.image_mono Set.Ioo_subset_Icc_self hq_mem) hy
                exact Set.disjoint_left.1 (hap ▸ hav_a.2 s hreq) (by rw [← hx₀_fin, hbfin]; exact ⟨s₀, Ioo_subset_Icc_self ⟨hs0_pos, hs0_lt1⟩, rfl⟩) hphys
            · have hb_fin : b.path.finish = pole := by rw [hReq_h, ← hbp] at hav_b; exact hav_b.1
              have htr := N4_1.segment_trace_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη)) hLinv_v hb_0 hb_tr
              rw [Curve.through, show b.path.firstTime (InverseOn (qU U).chart (closure half) '' (N6_3Nest.semiNest (η : ℝ)).inner.edge.trace) = 1 from h1, N1_1.part_zero_one] at htr
              exact hLinv_v.2.2.2.2.2.1 (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη)))
                (htr (hb_fin ▸ ⟨1, unitInterval.one_mem, rfl⟩)))
        exact ⟨t₀, ⟨ht0_pos, ht0_lt1⟩, s₀, ⟨hs0_pos, hs0_lt1⟩, hseg'⟩
      -- Apply `pocket_prefix_continue` (`sd = s.opp`) and eliminate Disjuncts 2, 3, 4 under `hav : p.avoids a.path ∨ p_U.avoids b.path`!
      rcases pocket_prefix_continue (sd := s.opp) hw₀ hvU_rdy hUs hUh hUopp hqU hqU_s hqU_b
        hmk_iff hcum_eq (fun s' hs' z hz hrun => (hbad_a s' hs' z hz hrun).1)
        hsa (hReq_h ▸ hsb) ha_s hb_s ha_tr hb_tr ha_0 hb_0
        (fun t ht s' hs' heq x hxm hxr hrun => by
          have hqy_ray : (qU U).atReal x ∈ s.opp.ray := (atReal_realInv_props hqU hqU_s hqU_b hqU0 hqU1).1 x hxr |>.1
          have hqy_eq : (qU U).chart (realPt x) = realPt ((qU U).atReal x) := ((atReal_realInv_props hqU hqU_s hqU_b hqU0 hqU1).1 x hxr).2
          have hnm := (hbad_a s' hs' ((qU U).atReal x) hqy_ray (by rw [← heq, hrun, hqy_eq])).2
          exact (hmk_iff x hxr).2 hnm hxm)
        hstart with heq | hdisj2 | hdisj3 | hdisj4
      · exact heq
      · exfalso
        obtain ⟨t, ht, s', hs', -, ⟨x₀, hx₀, hbrun⟩, harun⟩ := hdisj2
        have hso : s.opp.opp = s := by cases s <;> rfl
        have hx₀' : x₀ ∈ s.ray := hso ▸ hx₀
        rcases hav with hav_a | hav_b
        · have hq_mem : (qU U).chart (realPt x₀) ∈ U.openTrace := by
            have hb := (incident_side_of_free hUs hUh hUopp).2.2.2.2.2.2.2.2
            rw [hso] at hb; exact hb ▸ ⟨realPt x₀, ⟨x₀, hx₀', rfl⟩, rfl⟩
          by_cases hH : (qU U).chart (realPt x₀) ∈ half
          · exact Set.disjoint_left.1 hOU_b' (show x₀ ∈ b.path.realTrace from (show realPt x₀ ∈ b.path.trace by rw [hbrun]; exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩)) ⟨hx₀', hH⟩
          · have hphys : (qU U).chart (realPt x₀) ∈ s.physicalRay := by
              rcases mem_closure_half_cases Side.left (hUh.2.2 (Set.image_mono Set.Ioo_subset_Icc_self hq_mem)) with h1' | h0 | h1' | hL | hR
              · exact (hH h1').elim
              · exfalso; obtain ⟨u, hu, hu0⟩ := hq_mem; exact hu.1.ne' (hUs (Ioo_subset_Icc_self hu) unitInterval.zero_mem (hu0.trans (h0.trans (curve_start_eq_run_zero U ▸ hUh.1).symm)))
              · exfalso; obtain ⟨u, hu, hu1⟩ := hq_mem; exact hu.2.ne (hUs (Ioo_subset_Icc_self hu) unitInterval.one_mem (hu1.trans (h1'.trans (curve_finish_eq_run_one U ▸ hUh.2.1).symm)))
              · cases s with | left => exact hL | right => exfalso; obtain ⟨y, hy, hye⟩ := hL; exact Set.disjoint_left.1 hUopp (show realPt y ∈ U.trace by rw [hye]; exact Set.image_mono Set.Ioo_subset_Icc_self hq_mem) hy
              · cases s with | right => exact hR | left => exfalso; obtain ⟨y, hy, hye⟩ := hR; exact Set.disjoint_left.1 hUopp (show realPt y ∈ U.trace by rw [hye]; exact Set.image_mono Set.Ioo_subset_Icc_self hq_mem) hy
            exact Set.disjoint_left.1 (hap ▸ hav_a.2 s hreq) (by rw [hbrun, ← harun]; exact ⟨s', Ioo_subset_Icc_self hs', rfl⟩) hphys
        · exact Set.disjoint_left.1 (Eq.subst (motive := fun c : Curve => Disjoint c.trace s.physicalRay)
          (show G_v (R_inp (U, h)) = b.path by first | exact hbp.symm | (rw [hReq_h]; exact hbp.symm))
          (hav_b.2 s ((Profile.afterUp_required_iff _ _ _ _ _).2 hreq))) (show realPt x₀ ∈ b.path.trace by rw [hbrun]; exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩) ⟨x₀, hx₀', rfl⟩
      · exfalso
        obtain ⟨s', hs', -, hbfin⟩ := hdisj3
        rcases hav with hav_a | hav_b
        · have ha_fin : a.path.finish = pole := hap.symm ▸ hav_a.1
          have hb_fin_ne : b.path.finish ≠ pole := fun hp => by
            rw [hp, show (qU U).chart pole = pole from hqU1] at hbfin
            exact hs'.2.ne (ha_s (Ioo_subset_Icc_self hs') unitInterval.one_mem (hbfin.symm.trans (curve_finish_eq_run_one _ ▸ ha_fin).symm))
          have hblife_ne : b.life ≠ ⊤ := fun ht => hb_fin_ne (N42_1InfiniteGeometry.infinite_geometry hsb.1 hsb.2.2.2.2.1 ht).2.1
          obtain ⟨B_b, hp_b, hfr_b⟩ := hsb.2.2.2.2.2.1
          have hvU_opp_gt : ∀ r : ℝ, 0 ≤ r → -2 < v_U.cum s.opp r := fun r hr => by
            rcases hr.eq_or_lt with rfl | hr0
            · exact Profile.actual_cum_zero_gt_neg_two hk hpUv hpUe s.opp
            · have hxr : s.opp.sign * r ∈ s.opp.ray := by show 0 < s.opp.sign * (s.opp.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr0
              have habs : |s.opp.sign * r| = r := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr0]
              rw [← habs, hcum_eq _ hxr]
              exact hw0_opp_gt |(qU U).atReal (s.opp.sign * r)| (abs_nonneg _)
          obtain ⟨x₀, hx₀, hx₀_fin, -, -, -⟩ := finite_life_endpoint_on_side hk.1 hvU_rdy hvU_opp_gt hfr_b
            hsb.1 hsb.2.2.2.2.1 hp_b hblife_ne
          have hq_mem : (qU U).chart (realPt x₀) ∈ U.openTrace := by
            have hb := (incident_side_of_free hUs hUh hUopp).2.2.2.2.2.2.2.2
            have hso : s.opp.opp = s := by cases s <;> rfl
            rw [hso] at hb; exact hb ▸ ⟨realPt x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩
          by_cases hH : (qU U).chart (realPt x₀) ∈ half
          · exact Set.disjoint_left.1 hOU_b' (show x₀ ∈ b.path.realTrace from (show realPt x₀ ∈ b.path.trace by rw [← hx₀_fin, curve_finish_eq_run_one]; exact ⟨1, unitInterval.one_mem, rfl⟩)) ⟨hx₀, hH⟩
          · have hphys : (qU U).chart (realPt x₀) ∈ s.physicalRay := by
              rcases mem_closure_half_cases Side.left (hUh.2.2 (Set.image_mono Set.Ioo_subset_Icc_self hq_mem)) with h1' | h0 | h1' | hL | hR
              · exact (hH h1').elim
              · exfalso; obtain ⟨u, hu, hu0⟩ := hq_mem; exact hu.1.ne' (hUs (Ioo_subset_Icc_self hu) unitInterval.zero_mem (hu0.trans (h0.trans (curve_start_eq_run_zero U ▸ hUh.1).symm)))
              · exfalso; obtain ⟨u, hu, hu1⟩ := hq_mem; exact hu.2.ne (hUs (Ioo_subset_Icc_self hu) unitInterval.one_mem (hu1.trans (h1'.trans (curve_finish_eq_run_one U ▸ hUh.2.1).symm)))
              · cases s with | left => exact hL | right => exfalso; obtain ⟨y, hy, hye⟩ := hL; exact Set.disjoint_left.1 hUopp (show realPt y ∈ U.trace by rw [hye]; exact Set.image_mono Set.Ioo_subset_Icc_self hq_mem) hy
              · cases s with | right => exact hR | left => exfalso; obtain ⟨y, hy, hye⟩ := hR; exact Set.disjoint_left.1 hUopp (show realPt y ∈ U.trace by rw [hye]; exact Set.image_mono Set.Ioo_subset_Icc_self hq_mem) hy
            exact Set.disjoint_left.1 (hap ▸ hav_a.2 s hreq) (by rw [← hx₀_fin, hbfin]; exact ⟨s', Ioo_subset_Icc_self hs', rfl⟩) hphys
        · have hb_fin : b.path.finish = pole := hbp.symm ▸ hav_b.1
          rw [hb_fin, show (qU U).chart pole = pole from hqU1] at hbfin
          obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive hsa.1 hsa.2.1 hsa.2.2.1 hsa.2.2.2.1 hs'
          exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbfin.symm)
      · exfalso
        obtain ⟨t, ht, -, hqt⟩ := hdisj4
        rcases hav with hav_a | hav_b
        · have ha_fin : a.path.finish = pole := hap.symm ▸ hav_a.1
          have hbt_p : b.path.run t = pole := hqU.2.2.2.2.1.2 (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) N17_2Chart.pole_mem (hqt.trans (ha_fin.trans hqU1.symm))
          obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2.1 ht
          exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbt_p)
        · have hb_fin : b.path.finish = pole := hbp.symm ▸ hav_b.1
          have hbt_ne1 : b.path.run t ≠ pole := fun hp =>
            ht.2.ne (hb_s (Ioo_subset_Icc_self ht) unitInterval.one_mem (hp.trans (curve_finish_eq_run_one _ ▸ hb_fin).symm))
          have hbt_ne0 : b.path.run t ≠ pt 0 := fun h0 =>
            ht.1.ne' (hb_s (Ioo_subset_Icc_self ht) unitInterval.zero_mem (h0.trans (curve_start_eq_run_zero _ ▸ hb_0).symm))
          have ha_fin_ne : a.path.finish ≠ pole := fun hp =>
            hbt_ne1 (hqU.2.2.2.2.1.2 (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) N17_2Chart.pole_mem (hqt.trans (hp.trans hqU1.symm)))
          have halife_ne : a.life ≠ ⊤ := fun htop => ha_fin_ne (N42_1InfiniteGeometry.infinite_geometry hsa.1 hsa.2.2.2.2.1 htop).2.1
          obtain ⟨B_a, hp_a, hfr_a⟩ := hsa.2.2.2.2.2.1
          obtain ⟨x₀, hx₀, hx₀_fin, -, -, -⟩ := finite_life_endpoint_on_side hk.1 hw₀ hw0_opp_gt hfr_a hsa.1
            hsa.2.2.2.2.1 hp_a halife_ne
          have hbt_sray : b.path.run t ∈ s.physicalRay :=
            hqU_pre_sray _ (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) hbt_ne0 hbt_ne1 (by rw [hqt, hx₀_fin]; exact ⟨x₀, hx₀, rfl⟩)
          exact Set.disjoint_left.1 (Eq.subst (motive := fun c : Curve => Disjoint c.trace s.physicalRay)
          (show G_v (R_inp (U, h)) = b.path by first | exact hbp.symm | (rw [hReq_h]; exact hbp.symm))
          (hav_b.2 s ((Profile.afterUp_required_iff _ _ _ _ _).2 hreq))) ⟨t, Ioo_subset_Icc_self ht, rfl⟩ hbt_sray
    · -- **SUBCASE B (`0 < (p.wall s).bottom`)**: `ambientWord p k s` is `ready` → two-angle opening via `opening_two_angle_trace_sub`!
      push_neg at hbot
      have hwA_rdy : (ambientWord p k s).ready := (ambientWord_ready_iff hk hp hend hreq).2 hbot
      -- Choose small `η > 0` below all nonzero marks of `p.actual k` and `ambientWord p k s`!
      have hmk_fin : ((w₀.marks ∪ (ambientWord p k s).marks) \ {0}).Finite :=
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
          ball (0 : ℝ) r ⊆ ((w₀.marks ∪ (ambientWord p k s).marks) \ {0})ᶜ ∧
          ∀ (d : Side) (i : (p.wall d).Idx), r < (p.wall d).pos i :=
        ⟨min r_mk0 (r_ps / 2), lt_min hr_mk0 (by positivity), (ball_subset_ball (min_le_left _ _)).trans hr_mk0_b,
          fun d i => (min_le_right _ _).trans_lt (by linarith [hr_ps_pos d i])⟩
      set η : ℝ := r_mk / 4
      have hη : 0 < η := by positivity
      have h3η : 3 * η < r_mk := by dsimp [η]; linarith
      set N := N6_3Nest.semiNest η
      -- Build the exact `wL, wR` raywise pair via `raywise_opening_pair_left`/`right`!
      have hopen_pair : ∃ (wL wR : Word), wL.legal ∧ wR.legal ∧ Raywise wL ∧ Raywise wR ∧
          DiffBy k (2 * lp k) wL wR ∧
          (N37_3.idLaunch (if s.opp = .right then wL else wR)).matchesOn N k (N37_3.idLaunch (ambientWord p k s)) ∧
          (N37_3.idLaunch (if s.opp = .right then wR else wL)).matchesOn N k (N37_3.idLaunch w₀) ∧
          (if s.opp = .right then wR else wL).cum s.opp 0 = w₀.cum s.opp 0 := by
        cases s with
        | left =>
          obtain ⟨hL, hR, hRL, hRR, -, hdiff, -⟩ := raywise_opening_pair_left hk hp hend hreq hbot
          refine ⟨_, _, hR, hL, hRR, hRL, hdiff, ?_, ?_, ?_⟩
          · -- `ambientWord p k .left` matches `wL` on `N = semiNest η`!
            intro x hx
            have hx_I : x ∈ Ioo (-(3 * η)) (3 * η) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
            have hx_d : dist x 0 < r_mk := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
            refine ⟨by
              simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re, id_eq, OnePoint.elim_some,
                Side.opp, reduceCtorEq, ↓reduceIte]
              constructor
              · intro hm
                have hx0 : x = 0 := by
                  have : (Word.adjacent (-2 + (p.wall .left).bottom) (w₀.cum .right 0 + k / 2)).marks = {0} := by
                    ext u; simp [Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR, eq_comm]
                  rwa [this, mem_singleton_iff] at hm
                rw [hx0]; exact mem_insert 0 _
              · intro hm; by_contra hne; exact hr_mk_b hx_d ⟨Or.inr hm, fun h0 => hne (by rw [h0]; exact mem_insert 0 _)⟩,
              ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun hnm => ?_⟩
            simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re, id_eq, OnePoint.elim_some,
                Side.opp, reduceCtorEq, ↓reduceIte] at hnm ⊢
            have hx0 : x ≠ 0 := fun h0 => hnm (by rw [h0]; exact mem_insert 0 _)
            exact (ambientWord_heights_eq_raywise_left hk.1 hp hreq hr_col hx0 (by rw [Real.dist_eq, sub_zero] at hx_d; exact hx_d)).symm
          · -- `w₀ = p.actual k` matches `wR` on `N = semiNest η`!
            intro x hx
            have hx_I : x ∈ Ioo (-(3 * η)) (3 * η) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
            have hx_d : dist x 0 < r_mk := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
            refine ⟨by
              simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re, id_eq, OnePoint.elim_some,
                Side.opp, reduceCtorEq, ↓reduceIte]
              constructor
              · intro hm
                have hx0 : x = 0 := by
                  have : (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0)).marks = {0} := by
                    ext u; simp [Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR, eq_comm]
                  rwa [this, mem_singleton_iff] at hm
                rw [hx0]; exact mem_insert 0 _
              · intro hm; by_contra hne; exact hr_mk_b hx_d ⟨Or.inl hm, fun h0 => hne (by rw [h0]; exact mem_insert 0 _)⟩,
              ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun hnm => ?_⟩
            simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re, id_eq, OnePoint.elim_some,
                Side.opp, reduceCtorEq, ↓reduceIte] at hnm ⊢
            have hx0 : x ≠ 0 := fun h0 => hnm (by rw [h0]; exact mem_insert 0 _)
            exact (actual_heights_eq_opening_on_collar hp k hr_col hx0 (by rw [Real.dist_eq, sub_zero] at hx_d; exact hx_d)).symm
          · change (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0)).cum .right 0 = w₀.cum .right 0
            exact (N3_2.cum_adjacent_side _ _ _ le_rfl).trans rfl
        | right =>
          obtain ⟨hL, hR, hRL, hRR, -, hdiff, -⟩ := raywise_opening_pair_right hk hp hend hreq hbot
          refine ⟨_, _, hL, hR, hRL, hRR, hdiff, ?_, ?_, ?_⟩
          · intro x hx
            have hx_I : x ∈ Ioo (-(3 * η)) (3 * η) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
            have hx_d : dist x 0 < r_mk := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
            refine ⟨by
              simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re, id_eq, OnePoint.elim_some,
                Side.opp, reduceCtorEq, ↓reduceIte]
              constructor
              · intro hm
                have hx0 : x = 0 := by
                  have : (Word.adjacent (w₀.cum .left 0 + k / 2) (-2 + (p.wall .right).bottom)).marks = {0} := by
                    ext u; simp [Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR, eq_comm]
                  rwa [this, mem_singleton_iff] at hm
                rw [hx0]; exact mem_insert 0 _
              · intro hm; by_contra hne; exact hr_mk_b hx_d ⟨Or.inr hm, fun h0 => hne (by rw [h0]; exact mem_insert 0 _)⟩,
              ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun hnm => ?_⟩
            simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re, id_eq, OnePoint.elim_some,
                Side.opp, reduceCtorEq, ↓reduceIte] at hnm ⊢
            have hx0 : x ≠ 0 := fun h0 => hnm (by rw [h0]; exact mem_insert 0 _)
            exact (ambientWord_heights_eq_raywise_right hk.1 hp hreq hr_col hx0 (by rw [Real.dist_eq, sub_zero] at hx_d; exact hx_d)).symm
          · intro x hx
            have hx_I : x ∈ Ioo (-(3 * η)) (3 * η) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
            have hx_d : dist x 0 < r_mk := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
            refine ⟨by
              simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re, id_eq, OnePoint.elim_some,
                Side.opp, reduceCtorEq, ↓reduceIte]
              constructor
              · intro hm
                have hx0 : x = 0 := by
                  have : (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0)).marks = {0} := by
                    ext u; simp [Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR, eq_comm]
                  rwa [this, mem_singleton_iff] at hm
                rw [hx0]; exact mem_insert 0 _
              · intro hm; by_contra hne; exact hr_mk_b hx_d ⟨Or.inl hm, fun h0 => hne (by rw [h0]; exact mem_insert 0 _)⟩,
              ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun hnm => ?_⟩
            simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re, id_eq, OnePoint.elim_some,
                Side.opp, reduceCtorEq, ↓reduceIte] at hnm ⊢
            have hx0 : x ≠ 0 := fun h0 => hnm (by rw [h0]; exact mem_insert 0 _)
            exact (actual_heights_eq_opening_on_collar hp k hr_col hx0 (by rw [Real.dist_eq, sub_zero] at hx_d; exact hx_d)).symm
          · change (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0)).cum .left 0 = w₀.cum .left 0
            exact (N3_2.cum_adjacent_side _ _ _ le_rfl).trans rfl
      obtain ⟨wL, wR, hL, hR, hRL, hRR, hdiff, hAm, hBm, hw2_cum0⟩ := hopen_pair
      have hshift_back : ((ambientWord p k s).field k).map (fun h => shift h (-s.opp.sign * (2 * lp k))) = w₀.field k := by
        rw [← ambient_shifted_field_law hk.1 hp hreq,
          Measure.map_map (show Measurable (fun h : HField => shift h (-s.opp.sign * (2 * lp k))) from N25_2.measurable_add_fld _)
            (show Measurable (fun h : HField => shift h (-s.sign * (2 * lp k))) from N25_2.measurable_add_fld _)]
        have heq : (fun h : HField => shift (shift h (-s.sign * (2 * lp k))) (-s.opp.sign * (2 * lp k))) = id := funext fun h => by
          rw [N25_2Pin.shift_shift]
          have : -s.sign * (2 * lp k) + -s.opp.sign * (2 * lp k) = 0 := by cases s <;> simp [Side.opp, Side.sign]
          rw [this, N25_2Pin.shift_zero]; rfl
        change Measure.map (fun h : HField => shift (shift h (-s.sign * (2 * lp k))) (-s.opp.sign * (2 * lp k))) _ = _
        rw [heq, Measure.map_id]
      obtain ⟨G_1, G_2, G₀, GoodR, hG1m, hG2m, hGoodRm, hG0_spec, hG1_A, hG2_B, hGoodR_A, hunpack⟩ :=
        opening_two_angle_trace_sub hk hη s.opp hL hR hRL hRR hdiff hwA_rdy hw₀ hAm hBm hshift_back
      -- Pull `hGoodR_A`, `hG1_A`, `hG2_B` from `(ambientWord p k s).field k` back to `P = w₀.field k` via `h ↦ shift h (-s.sign * (2 * lp k))`!
      have hshift_P : P.map (fun h => shift h (-s.sign * (2 * lp k))) = (ambientWord p k s).field k :=
        ambient_shifted_field_law hk.1 hp hreq
      have hGoodR_P : ∀ᵐ h ∂P, (N37_3.idLaunch (ambientWord p k s)).localField N k (shift h (-s.sign * (2 * lp k))) ∈ GoodR :=
        ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable (hshift_P.symm ▸ hGoodR_A)
      have hG2_P : ∀ᵐ h ∂P, (G_w h).through N.inner.edge.trace = G_2 ((N37_3.idLaunch w₀).localField N k h) := by
        have h1 := ae_of_ae_map (hGwm.prodMk measurable_id).aemeasurable (hGwlaw.symm ▸ hG2_B)
        exact h1.mono fun _ h => h.symm
      -- Also `U.through N.inner.edge.trace = G_1 ((idLaunch (ambientWord)).localField N k (shift h ...))` `P`-a.s.
      -- (because step 0 of `ambCursor` is `a₀ = sampleStage (k, ambientWord, shift h ...)`, which is a simple initial prefix of `U`
      -- exiting `N.inner` BEFORE finishing — wait: could `a₀` finish inside `N.inner`?
      -- NO! `a₀` finishes either at `pole` or on `s.physicalRay` at a point `x₀` with `(ambientWord p k s).cum s |x₀| ≤ -2`;
      -- since `3 * η < r_mk`, `(ambientWord p k s).cum s |x| = -2 + (p.wall s).bottom > -2` on `(-r_mk, r_mk)`, so `|x₀| ≥ r_mk > η`,
      -- hence `a₀` exits `N.inner` BEFORE finishing, so `U.through N.inner.edge.trace = a₀.path.through N.inner.edge.trace`!!)!
      have hG1_P : ∀ᵐ h ∂P, (ambArcCode p k s h).through N.inner.edge.trace =
          G_1 ((N37_3.idLaunch (ambientWord p k s)).localField N k (shift h (-s.sign * (2 * lp k)))) := by
        obtain ⟨G_amb, hGamb_m, hGamb_law, hGamb_ae⟩ := exists_chordal_reader hk hwA_rdy
        have h1 := ae_of_ae_map (hGamb_m.prodMk measurable_id).aemeasurable (hGamb_law.symm ▸ hG1_A)
        have h1_P := ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable (hshift_P.symm ▸ h1)
        have ha0_eq : ∀ᵐ h ∂P, (sampleStage (k, ambientWord p k s, shift h (-s.sign * (2 * lp k)))).path =
            G_amb (shift h (-s.sign * (2 * lp k))) := by
          have hs_ae := hsamp.2 k hk (ambientWord p k s) hwA_rdy
          have hcpl_law : ((ambientWord p k s).field k).map (fun h' => (sampleStage (k, ambientWord p k s, h'), h')) =
              coupled k (ambientWord p k s) := by
            have hsnd := N4_1.coupled_snd' hk.1 hwA_rdy.1
            have h2 : (coupled k (ambientWord p k s)).map (fun q : Stage × HField => (sampleStage (k, ambientWord p k s, q.2), q.2)) =
                coupled k (ambientWord p k s) := by
              have hcg : (fun q : Stage × HField => (sampleStage (k, ambientWord p k s, q.2), q.2))
                  =ᵐ[coupled k (ambientWord p k s)] id := hs_ae.mono fun q hq => Prod.ext hq rfl
              rw [Measure.map_congr hcg, Measure.map_id]
            rw [← hsnd, Measure.map_map (show Measurable (fun h' : HField => (sampleStage (k, ambientWord p k s, h'), h')) from
              (hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id) measurable_snd]
            exact h2
          have hpair_eq : ∀ᵐ q ∂coupled k (ambientWord p k s), G_amb q.2 = q.1.path :=
            ae_of_ae_map (N4_5K.aem_pair hk.1 hwA_rdy.1) hGamb_ae
          have h3 := ae_of_ae_map ((hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id).aemeasurable
            (hcpl_law.symm ▸ hpair_eq)
          exact ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable (hshift_P.symm ▸ h3.mono fun _ h => h.symm)
        filter_upwards [h1_P, ha0_eq, hgeom, ambCursor_terminates hk hp hend hreq hopp hsamp] with h hG1h ha0h hgh htermh
        rw [show G_1 (Launch.localField N k (N37_3.idLaunch (ambientWord p k s)) (shift h (-s.sign * (2 * lp k)))) = _ from hG1h,
          show (h + regular hWin fun _ => -s.sign * (2 * lp k)) = shift h (-s.sign * (2 * lp k)) from rfl, ← ha0h]
        -- Step 0 is active (`hwA_rdy`), so `U` starts with `a₀.path` and `a₀.path` exits `N.inner` before finishing!
        set a₀ := sampleStage (k, ambientWord p k s, shift h (-s.sign * (2 * lp k)))
        have hgood0 := (htermh.1 0).2.2.2.2.2.2.2.2.2.2.2 rfl hwA_rdy
        simp only [show (ambCursor p k s h 0).w = ambientWord p k s from rfl,
          show (ambCursor p k s h 0).h = shift h (-s.sign * (2 * lp k)) from rfl] at hgood0
        rw [show sampleStage (k, ambientWord p k s, shift h (-s.sign * (2 * lp k))) = a₀ from rfl] at hgood0
        have hgn0 := N4_6Gen.generated_of_mem hgood0.1
        have ha0_fin_out : a₀.path.finish ∉ pt '' ball (0 : ℂ) r_mk := by
          by_cases htop : a₀.life = ⊤
          · rw [(N42_1InfiniteGeometry.infinite_geometry hgn0 (N2_8Transfer.simpleStage_of_mem hgood0.2.1) htop).2.1]
            rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
          · -- Finite lifetime: `a₀.path.finish = realPt x₀` with `(ambientWord p k s).cum s |x₀| ≤ -2`,
            -- so `|x₀| ≥ r_mk` since on `(-r_mk, r_mk)` the reading is `-2 + (p.wall s).bottom > -2`!
            have hopp0 : ∀ r : ℝ, 0 ≤ r → -2 < (ambientWord p k s).cum s.opp r := fun r hr => by
              have := hopp r hr; unfold avoid at this; linarith [hk.1]
            obtain ⟨x₀, hx₀, hfin0, -, -, hcum_le⟩ :=
              ZipConj.endpoint_of_gen hgood0.1 hgood0.2.1 hgood0.2.2.1 hgood0.2.2.2.1 hwA_rdy.1 hopp0 hgood0.2.2.2.2 htop
            rintro ⟨z, hzB, hz_eq⟩
            have hzx : z = (x₀ : ℂ) := OnePoint.coe_injective (hz_eq.trans hfin0)
            rw [hzx, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hzB
            have hcum_eq0 : (ambientWord p k s).cum s |x₀| = -2 + (p.wall s).bottom := by
              rw [ambientWord_cum_side hp k s (abs_nonneg x₀)]
              congr 1; unfold Wall.val
              have : ∑ i : (p.wall s).Idx, (if (p.wall s).pos i ≤ |x₀| then (p.wall s).diff i else 0) = 0 :=
                Finset.sum_eq_zero fun i _ => if_neg (not_le.2 (by
                  by_contra hle; push_neg at hle
                  have hmk_i : s.sign * (p.wall s).pos i ∈ (ambientWord p k s).marks :=
                    by
                      rw [ambientWord_marks_eq_of_req k hreq]
                      refine (actual_mem_marks_iff k hp hreq ?_).2 ⟨_, List.get_mem _ _, rfl⟩
                      have := (hp.1 s).2 i
                      cases s <;> simpa [Side.ray, Side.sign] using this
                  have hne_i : s.sign * (p.wall s).pos i ≠ 0 :=
                    mul_ne_zero (by cases s <;> simp [Side.sign]) ((hp.1 s).2 i).ne'
                  exact hr_mk_b (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, N14_1.abs_sign, one_mul, abs_of_pos ((hp.1 s).2 i)]; exact hle.trans_lt hzB)
                    ⟨Or.inr hmk_i, hne_i⟩))
              rw [this, add_zero]
            linarith
        -- Since `a₀.path` starts at `pt 0` and finishes outside `pt '' ball 0 r_mk ⊇ closure (onSphere N.inner.inside)`,
        -- `a₀.path` hits `N.inner.edge.trace` strictly before `1`, and `U` agrees with `a₀.path` up to that hit!
        have ha0_pre : ∃ t_a ∈ Ioo (0 : ℝ) 1, (ambArcCode p k s h).part 0 t_a = a₀.path ∨ ambArcCode p k s h = a₀.path := by
          obtain ⟨m, hmN, hm0, hm1, -, -, hcw, -, hcp, hUeq, hUs, hUh, -⟩ := hgh
          try rw [hcp] at hUs
          try rw [hcp] at hUh
          by_cases htop : a₀.life = ⊤
          · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Or.inr ?_⟩
            have hm_eq0 : m = 0 := by
              by_contra hne
              have hm_pos : 0 < m := Nat.pos_of_ne_zero hne
              have htop' : (sampleStage (k, ambientWord p k s, shift h (-(s.sign * (2 * lp k))))).life = ⊤ := by
                rw [← neg_mul]; exact htop
              have hd_1 : (ambCodeN p k s 1 h).1.2.2.1 = true := by simp [ambCodeN, stepCode, hwA_rdy, htop']
              have hd_m : (ambCodeN p k s m h).1.2.2.1 = true := by
                have : ambCodeN p k s m h = (stepCode k s)^[m - 1] (ambCodeN p k s 1 h) := by
                  unfold ambCodeN; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm_pos]
                rw [this, stepCode_iterate_done k s _ _ hd_1]; exact hd_1
              exact absurd (hm0.symm.trans hd_m) (by decide)
            subst hm_eq0
            rw [← hcp, hUeq]; simp [ambCursor, Cursor.step, ambBegin, hwA_rdy]
            rw [show -(s.sign * (2 * lp k)) = -s.sign * (2 * lp k) from (neg_mul _ _).symm]
            simp only [Cursor.activeStep]
            rw [if_pos (show (sampleStage (k, ambientWord p k s, shift h (-s.sign * (2 * lp k)))).life = ⊤ from htop)]
            show (Curve.const (pt 0)).join (a₀.path.map id) = a₀.path
            rw [N1_1.map_id]; exact N7_3Geometry.const_join_eq (show a₀.path.start = pt 0 from stage_path_start_eq_zero hgn0)
          · -- `a₀.path` is the step-0 past, and `U = join a₀.path tail`, so `a₀.path = U.part 0 t_a`!
            have hsub : a₀.path.trace ⊆ (ambArcCode p k s h).trace := by
              rw [← hcp, hUeq]
              have hgrow : ∀ n ≥ 1, (ambCursor p k s h 1).past.trace ⊆ (ambCursor p k s h n).past.trace := fun n hn => by
                induction n, hn using Nat.le_induction with
                | base => exact subset_rfl
                | succ n hn ih => exact ih.trans (ambCursor_past_mono n (htermh.1 n).2.2.2.2.2.2.2.1 (htermh.1 n).2.2.2.2.2.2.2.2.2.2.1
                  fun hd hr => ((htermh.1 n).2.2.2.2.2.2.2.2.2.2.2 hd hr).1)
              have hst1 : (ambCursor p k s h 1).past = a₀.path := by
                simp [ambCursor, Cursor.step, ambBegin, hwA_rdy]
                rw [show -(s.sign * (2 * lp k)) = -s.sign * (2 * lp k) from (neg_mul _ _).symm]
                simp only [Cursor.activeStep]
                rw [if_neg (show ¬ (sampleStage (k, ambientWord p k s, shift h (-s.sign * (2 * lp k)))).life = ⊤ from htop)]
                show (Curve.const (pt 0)).join (a₀.path.map id) = a₀.path
                rw [N1_1.map_id]; exact N7_3Geometry.const_join_eq (show a₀.path.start = pt 0 from stage_path_start_eq_zero hgn0)
              exact hst1 ▸ hgrow (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
            have ha0_s : a₀.path.Simple := ZipConj.path_simple_of_gen hgood0.1 hgood0.2.1 hgood0.2.2.1 hgood0.2.2.2.1 hwA_rdy.1 (fun r hr => by
              have := hopp r hr; unfold avoid at this; linarith [hk.1]) hgood0.2.2.2.2
            have ha0_0 : a₀.path.start = pt 0 := stage_path_start_eq_zero hgn0
            have ha0_fn0 : a₀.path.finish ≠ pt 0 := fun h0 => ha0_fin_out ⟨0, mem_ball_self hr_mk, h0.symm⟩
            have ha0_fnU : a₀.path.finish ≠ (ambArcCode p k s h).finish := by
              rw [hUh.2.1]; intro hp; exact htop (life_top_of_finish_pole hgn0 hp)
            obtain ⟨t_a, ht_a, heq_a⟩ := prefix_of_trace_sub ha0_s hUs ha0_0 hUh.1 ha0_fn0 ha0_fnU
              (fun q hq0 hq1 => hsub ⟨(q : ℝ), ⟨hq0, hq1⟩, rfl⟩)
            exact ⟨t_a, ht_a, Or.inl heq_a.symm⟩
        obtain ⟨t_a, ht_a, hpre_a | heq_a⟩ := ha0_pre
        · -- `U.part 0 t_a = a₀.path`, and `a₀.path` hits `N.inner.edge.trace` before `1`, hence `U.through E = a₀.path.through E`!
          have ha0_hits : {t : ℝ | t ∈ unitInterval ∧ a₀.path.run t ∈ N.inner.edge.trace}.Nonempty := by
            by_contra hem
            have htr_sub := N4_1.segment_trace_subset (N6_3Nest.semiNest_valid hη)
              (N37_3.idLaunch_valid (N6_3Nest.semiNest_valid hη) hwA_rdy)
              (stage_path_start_eq_zero hgn0) (stage_path_trace_sub_closure_half hgn0)
            have hft1 : a₀.path.firstTime N.inner.edge.trace = 1 := by
              show sInf (insert 1 {t : ℝ | t ∈ unitInterval ∧ a₀.path.run t ∈ N.inner.edge.trace}) = 1
              rw [Set.not_nonempty_iff_eq_empty.1 hem]; simp
            rw [show (N37_3.idLaunch (ambientWord p k s)).embed '' N.inner.edge.trace = N.inner.edge.trace from image_id _, Curve.through, hft1, N1_1.part_zero_one] at htr_sub
            have hfin_cl : a₀.path.finish ∈ closure (onSphere N.inner.inside) := by
              have := htr_sub ⟨1, unitInterval.one_mem, rfl⟩
              rwa [show (N37_3.idLaunch (ambientWord p k s)).embed = id from rfl, image_id] at this
            have hcl_in : closure (onSphere N.inner.inside) = pt '' N6_3Nest.cdisk η := by
              show closure (pt '' interior (halfDisk η)) = pt '' N6_3Nest.cdisk η
              rw [(N26_2.isOpen_halfDisk η).interior_eq]; exact N6_3Nest.closure_semi hη
            rw [hcl_in] at hfin_cl
            obtain ⟨z, hz, hz_eq⟩ := hfin_cl
            exact ha0_fin_out ⟨z, mem_ball_zero_iff.2 (hz.2.trans_lt (by linarith)), hz_eq⟩
          rw [← hpre_a] at ha0_hits ⊢
          exact (through_part_eq_of_hits (ambArcCode p k s h) (N9_8.isClosed_trace _) ht_a.1.le ht_a.2.le ha0_hits).symm
        · rw [heq_a]
      -- Now finish EVERY `κ U`-fiber via `hunpack` + `pocket_prefix_continue` (`sd = s.opp`)!
      filter_upwards [hU_geom_P, hκ_inp_law, hpush_κ hFixed_P, hpush_κ hGoodR_P, hpush_κ hG1_P, hpush_κ hG2_P, hU_eq_κ] with
        U ⟨hUs, hUh, hUopp, huv, hud, hunp, hdesc, hpUv, hpUe, hubot0, hutop0⟩ hκ_law hFixU hGoodU hG1U hG2U hUeU
      intro _ _ G_v hGvm hGvlaw
      set p_U := p.afterUp s (qU U) (u_rem U)
      set v_U := p_U.actual k
      obtain ⟨-, -, hvU_rdy, hmk_iff, hcum_eq, hflank_eq⟩ := afterUp_opp_marks_and_cum hk hp hend hreq hUs hUh hUopp hdesc ⟨hubot0.ge, hutop0.ge⟩
      obtain ⟨-, hqU, hqU_s, -, -, hqU0, hqU1, hqU_b, -⟩ := incident_side_of_free hUs hUh hUopp
      -- Choose pocket-side `D_polyB`, `R_polyB`, `D_realB`, `R_realB` for THIS FIXED `U` and apply `ae_pocketPolySamples`!
      have D_polyB := fun (cs : GoodPolyIndex w₀ s.opp)
          (hg : (polyBankB v_U (qU U) cs.1).good N6_4.stdCap (polyBankVal w₀ s.opp cs.1) s.opp)
          (i : N6_4.IntDiskIndex N6_4.stdCap) =>
          Classical.choice (N6_4.exists_int_disk_charts N6_4.stdCap_valid hg i)
      have R_polyB := fun (cs : GoodPolyIndex w₀ s.opp)
          (hg : (polyBankB v_U (qU U) cs.1).good N6_4.stdCap (polyBankVal w₀ s.opp cs.1) s.opp)
          (i : N6_4.IntChartIndex N6_4.stdCap) =>
          Classical.choice (N6_4.exists_int_receiver_charts N6_4.stdCap_valid hg v_U i (D_polyB cs hg i.1))
      have D_realB := fun (qr : SideRealCapIndex w₀ s.opp)
          (hg : (bankB_inv v_U (qU U) qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum s.opp |(qr.1.1 : ℝ) - qr.1.2|) s.opp)
          (i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap) =>
          Classical.choice (N4_6ReceiverCharts.exists_disk_charts N6_4.stdCap_valid hg i)
      have R_realB := fun (qr : SideRealCapIndex w₀ s.opp)
          (hg : (bankB_inv v_U (qU U) qr.1.1 qr.1.2).good N6_4.stdCap (w₀.cum s.opp |(qr.1.1 : ℝ) - qr.1.2|) s.opp)
          (i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap) =>
          Classical.choice (N4_6ReceiverCharts.exists_receiver_charts N6_4.stdCap_valid hg v_U i (D_realB qr hg i.1))
      have hPoc_v := ae_pocketPolySamples hk hvU_rdy s.opp (qU U) G_int hGint_m hGint G_real hGreal_m hGreal D_polyB R_polyB D_realB R_realB
      let O_U : Set ℝ := {x ∈ s.ray | (qU U).chart (realPt x) ∈ half}
      have hOU_open : IsOpen O_U := by
        have hhalf_op : IsOpen half := by
          have : half = pt '' H := by ext p; simp [half, pt]
          rw [this]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H
        have hcont : Continuous (fun x : ℝ => (qU U).chart (realPt x)) :=
          hqU.2.2.2.2.1.1.1.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
            fun x => N9_8.realPt_mem_closure_half x
        exact (N14_1.isOpen_ray s).inter (hhalf_op.preimage hcont)
      have hAv_OU := ae_avoid_open_reading_ge hk hvU_rdy s hOU_open (fun _ hx => hx.1)
        (fun x hx => (hflank_eq x hx.1 hx.2).ge)
      have hκ_pair : (κ U).map (fun h => (G_v (R_inp (U, h)), R_inp (U, h))) = paired k v_U := by
        rw [← hGvlaw, ← hκ_law, Measure.map_map (show Measurable (fun h : HField => (G_v h, h)) from hGvm.prodMk measurable_id) (hRm U)]
        rfl
      have hm_κv : Measurable (fun h : HField => (G_v (R_inp (U, h)), R_inp (U, h))) :=
        (hGvm.prodMk measurable_id).comp (hRm U)
      have hPoc_κ := ae_of_ae_map hm_κv.aemeasurable (hκ_pair.symm ▸ hPoc_v)
      have hOU_κ := ae_of_ae_map hm_κv.aemeasurable
        (hκ_pair.symm ▸ ae_of_ae_map measurable_fst.aemeasurable ((N4_5ZT.paired_fst hk.1 hvU_rdy.1).symm ▸ hAv_OU))
      -- Pull `G₀ η' hη'` launch agreement for THIS FIXED `U` onto `κ U`!
      have hG0_κ : ∀ᵐ h ∂κ U, ∀ (η' : ℚ) (hη' : 0 < η'),
          let N' := N6_3Nest.semiNest (η' : ℝ)
          let q_U := incident U s.opp.sign
          let q_γ := incident (radialExtend (U.through N.inner.edge.trace)) s.opp.sign
          let Ψ : SphereMap := InverseOn q_U.chart (closure half) ∘ q_γ.chart
          let L : Launch := ⟨v_U, Ψ, fun z => q_γ.arg z - q_U.arg (localCoord Ψ z)⟩
          L.valid N' → (N37_3.idLaunch (Word.adjacent (if s.opp = .left then (if s.opp = .right then wR else wL).cum .left 0 else avoid k)
            (if s.opp = .right then (if s.opp = .right then wR else wL).cum .right 0 else avoid k))).matchesOn N' k L →
          G₀ η' hη' (L.localField N' k (q_U.inPocket k h)) = L.segment N' (G_v (R_inp (U, h))) := by
        have hq : ∀ η' : ℚ, ∀ᵐ h ∂κ U, ∀ (hη' : 0 < η'),
            let N' := N6_3Nest.semiNest (η' : ℝ)
            let q_U := incident U s.opp.sign
            let q_γ := incident (radialExtend (U.through N.inner.edge.trace)) s.opp.sign
            let Ψ : SphereMap := InverseOn q_U.chart (closure half) ∘ q_γ.chart
            let L : Launch := ⟨v_U, Ψ, fun z => q_γ.arg z - q_U.arg (localCoord Ψ z)⟩
            L.valid N' → (N37_3.idLaunch (Word.adjacent (if s.opp = .left then (if s.opp = .right then wR else wL).cum .left 0 else avoid k)
              (if s.opp = .right then (if s.opp = .right then wR else wL).cum .right 0 else avoid k))).matchesOn N' k L →
            G₀ η' hη' (L.localField N' k (q_U.inPocket k h)) = L.segment N' (G_v (R_inp (U, h))) := fun η' => by
          by_cases hc : ∃ (hη' : 0 < η'),
              let N' := N6_3Nest.semiNest (η' : ℝ)
              let q_U := incident U s.opp.sign
              let q_γ := incident (radialExtend (U.through N.inner.edge.trace)) s.opp.sign
              let Ψ : SphereMap := InverseOn q_U.chart (closure half) ∘ q_γ.chart
              let L : Launch := ⟨v_U, Ψ, fun z => q_γ.arg z - q_U.arg (localCoord Ψ z)⟩
              L.valid N' ∧ (N37_3.idLaunch (Word.adjacent (if s.opp = .left then (if s.opp = .right then wR else wL).cum .left 0 else avoid k)
                (if s.opp = .right then (if s.opp = .right then wR else wL).cum .right 0 else avoid k))).matchesOn N' k L
          · obtain ⟨hη', hc'⟩ := hc
            dsimp only at hc'
            obtain ⟨hLv, hLm⟩ := hc'
            have h1 := ae_of_ae_map hm_κv.aemeasurable (hκ_pair.symm ▸ (hG0_spec η' hη').2 _ hLv hLm)
            filter_upwards [h1] with h hh
            intro _
            dsimp only
            intro _ _
            rw [hRinp_eq U h hUs hUh hUopp] at hh ⊢
            exact hh
          · refine Eventually.of_forall fun _ hη' => ?_
            dsimp only
            intro hLv hLm
            exact (hc ⟨hη', by dsimp only; exact ⟨hLv, hLm⟩⟩).elim
        filter_upwards [ae_all_iff.2 hq] with h hh; exact hh
      -- Check `v_U.cum s.opp 0 = w_2.cum s.opp 0` and `v_U.cum s.opp.opp 0 = avoid k`!
      have hvU_sd : v_U.cum s.opp 0 = (if s.opp = .right then wR else wL).cum s.opp 0 := by
        rw [hw2_cum0]
        by_cases hropp : p.required s.opp
        · rw [Profile.actual_cum_required hpUv k ((Profile.afterUp_required_iff _ _ _ _ _).2 hropp) le_rfl,
            Profile.actual_cum_required hp k hropp le_rfl]
          have hne : s.opp ≠ s := by cases s <;> decide
          have hw_opp : p_U.wall s.opp = (p.wall s.opp).inSide (qU U) := by simp [p_U, Profile.afterUp, hne, hropp]
          rw [hw_opp, Wall.val_zero (by rw [← hw_opp]; exact hpUv.1 s.opp), Wall.val_zero (hp.1 s.opp)]; rfl
        · rw [Profile.actual_cum_free k (fun h => hropp ((Profile.afterUp_required_iff _ _ _ _ _).1 h)) le_rfl,
            Profile.actual_cum_free k hropp le_rfl]; rfl
      have hvU_opp : v_U.cum s.opp.opp 0 = avoid k := by
        have hso : s.opp.opp = s := by cases s <;> rfl
        rw [hso, Profile.actual_cum_required hpUv k ((Profile.afterUp_required_iff _ _ _ _ _).2 hreq) le_rfl]
        simp only [p_U, Profile.afterUp, ↓reduceIte, Wall.val_zero huv, hubot0, add_zero]
      -- Helper: any `z ∈ closure half \ {pt 0, pole}` with `(qU U).chart z ∈ s.physicalRay` MUST lie in `s.physicalRay`!
      have hqU_pre_sray : ∀ z ∈ closure half, z ≠ pt 0 → z ≠ pole → (qU U).chart z ∈ s.physicalRay → z ∈ s.physicalRay := by
        intro z hzcl hz0 hz1 hqs
        have hbase_opp : (qU U).chart '' s.opp.physicalRay = s.opp.physicalRay := by
          have := hqU_b; unfold Pocket.base bank at this; rwa [hqU_s] at this
        rcases mem_closure_half_cases Side.left hzcl with hzH | rfl | rfl | hzL | hzR
        · exfalso
          have hmem_dom : (qU U).chart z ∈ onSphere (qU U).dom := hqU.2.2.2.2.1.1.1.1.2.2.1.1 hzH
          have hmem_half : (qU U).chart z ∈ half := by
            obtain ⟨w, hw, hwz⟩ := hmem_dom
            obtain ⟨z0, -, hcomp0⟩ := hqU.2.2.2.1
            rw [hcomp0] at hw
            exact ⟨w, (connectedComponentIn_subset _ _ hw).1, hwz⟩
          obtain ⟨x, -, hx⟩ := hqs; exact N15_6P.realPt_not_half x (hx ▸ hmem_half)
        · exact (hz0 rfl).elim
        · exact (hz1 rfl).elim
        · cases s with
          | left => exact hzL
          | right =>
            exfalso
            have hq_opp : (qU U).chart z ∈ Side.left.physicalRay := hbase_opp ▸ ⟨z, hzL, rfl⟩
            obtain ⟨x, hx, hxe⟩ := hqs; obtain ⟨y, hy, hye⟩ := hq_opp
            have := N61_1.realPt_injective (hxe.trans hye.symm)
            simp [Side.ray, Side.sign] at hx hy; linarith
        · cases s with
          | right => exact hzR
          | left =>
            exfalso
            have hq_opp : (qU U).chart z ∈ Side.right.physicalRay := hbase_opp ▸ ⟨z, hzR, rfl⟩
            obtain ⟨x, hx, hxe⟩ := hqs; obtain ⟨y, hy, hye⟩ := hq_opp
            have := N61_1.realPt_injective (hxe.trans hye.symm)
            simp [Side.ray, Side.sign] at hx hy; linarith
      -- Combine everything on `κ U`-a.e. `h`!
      filter_upwards [hFixU, hGoodU, hG1U, hG2U, hUeU, hPoc_κ, hOU_κ, hG0_κ] with
        h ⟨a, hap, hsa, hbad_a⟩ hGoodh hG1h hG2h hUeh ⟨b, hbp, hsb⟩ hOU_b hG0_b hav
      rw [← hbp, ← hap]
      have ha_s : a.path.Simple := by obtain ⟨B, hp_a, hfr_a⟩ := hsa.2.2.2.2.2.1; exact stage_path_simple_of_sle hw₀ hfr_a hsa.1 hsa.2.2.2.1 hsa.2.2.2.2.1 hp_a
      have hb_s : b.path.Simple := by obtain ⟨B, hp_b, hfr_b⟩ := hsb.2.2.2.2.2.1; exact stage_path_simple_of_sle hvU_rdy hfr_b hsb.1 hsb.2.2.2.1 hsb.2.2.2.2.1 hp_b
      have ha_tr : a.path.trace ⊆ closure half := stage_path_trace_sub_closure_half hsa.1
      have hb_tr : b.path.trace ⊆ closure half := stage_path_trace_sub_closure_half hsb.1
      have ha_0 : a.path.start = pt 0 := stage_path_start_eq_zero hsa.1
      have hb_0 : b.path.start = pt 0 := stage_path_start_eq_zero hsb.1
      have hb_fin_ne0 : b.path.finish ≠ pt 0 := fun h0 =>
        zero_ne_one (hb_s unitInterval.zero_mem unitInterval.one_mem (hb_0.trans h0.symm))
      have hReq_h : R_inp (U, h) = (qU U).inPocket k h := hRinp_eq U h hUs hUh hUopp
      have hOU_b' := hOU_b
      rw [show G_v (R_inp (U, h)) = b.path by first | exact hbp.symm | (rw [hReq_h]; exact hbp.symm)] at hOU_b'
      have hsh_id : shift (shift h (-s.sign * (2 * lp k))) (-s.opp.sign * (2 * lp k)) = h := by
        rw [N25_2Pin.shift_shift]
        have : -s.sign * (2 * lp k) + -s.opp.sign * (2 * lp k) = 0 := by cases s <;> simp [Side.opp, Side.sign]
        rw [this, N25_2Pin.shift_zero]
      -- Direct opening prefix via `hunpack` on `b.path` (NO `M_ext` needed!)!
      have hstart : ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ s₀ ∈ Ioo (0 : ℝ) 1, (b.path.part 0 t₀).map (qU U).chart = a.path.part 0 s₀ :=
        hunpack (shift h (-s.sign * (2 * lp k))) U a.path b.path v_U hGoodh hUs hUh hUopp
          (by rw [← hUeh, hG1h]) ha_s ha_0 (by rw [hsh_id, hap, hG2h])
          hb_s hb_0 hb_tr hb_fin_ne0 hvU_rdy hvU_sd hvU_opp
          (fun η' hη' hLv hLm => by rw [hsh_id, hG0_b η' hη' hLv hLm, ← hbp])
      -- Apply `pocket_prefix_continue` (`sd = s.opp`) and eliminate Disjuncts 2, 3, 4 under `hav : p.avoids a.path ∨ p_U.avoids b.path`!
      rcases pocket_prefix_continue (sd := s.opp) hw₀ hvU_rdy hUs hUh hUopp hqU hqU_s hqU_b
        hmk_iff hcum_eq (fun s' hs' z hz hrun => (hbad_a s' hs' z hz hrun).1)
        hsa (hReq_h ▸ hsb) ha_s hb_s ha_tr hb_tr ha_0 hb_0
        (fun t ht s' hs' heq x hxm hxr hrun => by
          have hqy_ray : (qU U).atReal x ∈ s.opp.ray := (atReal_realInv_props hqU hqU_s hqU_b hqU0 hqU1).1 x hxr |>.1
          have hqy_eq : (qU U).chart (realPt x) = realPt ((qU U).atReal x) := ((atReal_realInv_props hqU hqU_s hqU_b hqU0 hqU1).1 x hxr).2
          have hnm := (hbad_a s' hs' ((qU U).atReal x) hqy_ray (by rw [← heq, hrun, hqy_eq])).2
          exact (hmk_iff x hxr).2 hnm hxm)
        hstart with heq | hdisj2 | hdisj3 | hdisj4
      · exact heq
      · exfalso
        obtain ⟨t, ht, s', hs', -, ⟨x₀, hx₀, hbrun⟩, harun⟩ := hdisj2
        have hso : s.opp.opp = s := by cases s <;> rfl
        have hx₀' : x₀ ∈ s.ray := hso ▸ hx₀
        rcases hav with hav_a | hav_b
        · have hq_mem : (qU U).chart (realPt x₀) ∈ U.openTrace := by
            have hb := (incident_side_of_free hUs hUh hUopp).2.2.2.2.2.2.2.2
            rw [hso] at hb; exact hb ▸ ⟨realPt x₀, ⟨x₀, hx₀', rfl⟩, rfl⟩
          by_cases hH : (qU U).chart (realPt x₀) ∈ half
          · exact Set.disjoint_left.1 hOU_b' (show x₀ ∈ b.path.realTrace from (show realPt x₀ ∈ b.path.trace by rw [hbrun]; exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩)) ⟨hx₀', hH⟩
          · have hphys : (qU U).chart (realPt x₀) ∈ s.physicalRay := by
              rcases mem_closure_half_cases Side.left (hUh.2.2 (Set.image_mono Set.Ioo_subset_Icc_self hq_mem)) with h1' | h0 | h1' | hL | hR
              · exact (hH h1').elim
              · exfalso; obtain ⟨u, hu, hu0⟩ := hq_mem; exact hu.1.ne' (hUs (Ioo_subset_Icc_self hu) unitInterval.zero_mem (hu0.trans (h0.trans (curve_start_eq_run_zero U ▸ hUh.1).symm)))
              · exfalso; obtain ⟨u, hu, hu1⟩ := hq_mem; exact hu.2.ne (hUs (Ioo_subset_Icc_self hu) unitInterval.one_mem (hu1.trans (h1'.trans (curve_finish_eq_run_one U ▸ hUh.2.1).symm)))
              · cases s with | left => exact hL | right => exfalso; obtain ⟨y, hy, hye⟩ := hL; exact Set.disjoint_left.1 hUopp (show realPt y ∈ U.trace by rw [hye]; exact Set.image_mono Set.Ioo_subset_Icc_self hq_mem) hy
              · cases s with | right => exact hR | left => exfalso; obtain ⟨y, hy, hye⟩ := hR; exact Set.disjoint_left.1 hUopp (show realPt y ∈ U.trace by rw [hye]; exact Set.image_mono Set.Ioo_subset_Icc_self hq_mem) hy
            exact Set.disjoint_left.1 (hap ▸ hav_a.2 s hreq) (by rw [hbrun, ← harun]; exact ⟨s', Ioo_subset_Icc_self hs', rfl⟩) hphys
        · exact Set.disjoint_left.1 (Eq.subst (motive := fun c : Curve => Disjoint c.trace s.physicalRay)
          (show G_v (R_inp (U, h)) = b.path by first | exact hbp.symm | (rw [hReq_h]; exact hbp.symm))
          (hav_b.2 s ((Profile.afterUp_required_iff _ _ _ _ _).2 hreq))) (show realPt x₀ ∈ b.path.trace by rw [hbrun]; exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩) ⟨x₀, hx₀', rfl⟩
      · exfalso
        obtain ⟨s', hs', -, hbfin⟩ := hdisj3
        rcases hav with hav_a | hav_b
        · have ha_fin : a.path.finish = pole := hap.symm ▸ hav_a.1
          have hb_fin_ne : b.path.finish ≠ pole := fun hp => by
            rw [hp, show (qU U).chart pole = pole from hqU1] at hbfin
            exact hs'.2.ne (ha_s (Ioo_subset_Icc_self hs') unitInterval.one_mem (hbfin.symm.trans (curve_finish_eq_run_one _ ▸ ha_fin).symm))
          have hblife_ne : b.life ≠ ⊤ := fun ht => hb_fin_ne (N42_1InfiniteGeometry.infinite_geometry hsb.1 hsb.2.2.2.2.1 ht).2.1
          obtain ⟨B_b, hp_b, hfr_b⟩ := hsb.2.2.2.2.2.1
          have hvU_opp_gt : ∀ r : ℝ, 0 ≤ r → -2 < v_U.cum s.opp r := fun r hr => by
            rcases hr.eq_or_lt with rfl | hr0
            · exact Profile.actual_cum_zero_gt_neg_two hk hpUv hpUe s.opp
            · have hxr : s.opp.sign * r ∈ s.opp.ray := by show 0 < s.opp.sign * (s.opp.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr0
              have habs : |s.opp.sign * r| = r := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr0]
              rw [← habs, hcum_eq _ hxr]
              exact hw0_opp_gt |(qU U).atReal (s.opp.sign * r)| (abs_nonneg _)
          obtain ⟨x₀, hx₀, hx₀_fin, -, -, -⟩ := finite_life_endpoint_on_side hk.1 hvU_rdy hvU_opp_gt hfr_b
            hsb.1 hsb.2.2.2.2.1 hp_b hblife_ne
          have hq_mem : (qU U).chart (realPt x₀) ∈ U.openTrace := by
            have hb := (incident_side_of_free hUs hUh hUopp).2.2.2.2.2.2.2.2
            have hso : s.opp.opp = s := by cases s <;> rfl
            rw [hso] at hb; exact hb ▸ ⟨realPt x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩
          by_cases hH : (qU U).chart (realPt x₀) ∈ half
          · exact Set.disjoint_left.1 hOU_b' (show x₀ ∈ b.path.realTrace from (show realPt x₀ ∈ b.path.trace by rw [← hx₀_fin, curve_finish_eq_run_one]; exact ⟨1, unitInterval.one_mem, rfl⟩)) ⟨hx₀, hH⟩
          · have hphys : (qU U).chart (realPt x₀) ∈ s.physicalRay := by
              rcases mem_closure_half_cases Side.left (hUh.2.2 (Set.image_mono Set.Ioo_subset_Icc_self hq_mem)) with h1' | h0 | h1' | hL | hR
              · exact (hH h1').elim
              · exfalso; obtain ⟨u, hu, hu0⟩ := hq_mem; exact hu.1.ne' (hUs (Ioo_subset_Icc_self hu) unitInterval.zero_mem (hu0.trans (h0.trans (curve_start_eq_run_zero U ▸ hUh.1).symm)))
              · exfalso; obtain ⟨u, hu, hu1⟩ := hq_mem; exact hu.2.ne (hUs (Ioo_subset_Icc_self hu) unitInterval.one_mem (hu1.trans (h1'.trans (curve_finish_eq_run_one U ▸ hUh.2.1).symm)))
              · cases s with | left => exact hL | right => exfalso; obtain ⟨y, hy, hye⟩ := hL; exact Set.disjoint_left.1 hUopp (show realPt y ∈ U.trace by rw [hye]; exact Set.image_mono Set.Ioo_subset_Icc_self hq_mem) hy
              · cases s with | right => exact hR | left => exfalso; obtain ⟨y, hy, hye⟩ := hR; exact Set.disjoint_left.1 hUopp (show realPt y ∈ U.trace by rw [hye]; exact Set.image_mono Set.Ioo_subset_Icc_self hq_mem) hy
            exact Set.disjoint_left.1 (hap ▸ hav_a.2 s hreq) (by rw [← hx₀_fin, hbfin]; exact ⟨s', Ioo_subset_Icc_self hs', rfl⟩) hphys
        · have hb_fin : b.path.finish = pole := hbp.symm ▸ hav_b.1
          rw [hb_fin, show (qU U).chart pole = pole from hqU1] at hbfin
          obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive hsa.1 hsa.2.1 hsa.2.2.1 hsa.2.2.2.1 hs'
          exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbfin.symm)
      · exfalso
        obtain ⟨t, ht, -, hqt⟩ := hdisj4
        rcases hav with hav_a | hav_b
        · have ha_fin : a.path.finish = pole := hap.symm ▸ hav_a.1
          have hbt_p : b.path.run t = pole := hqU.2.2.2.2.1.2 (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) N17_2Chart.pole_mem (hqt.trans (ha_fin.trans hqU1.symm))
          obtain ⟨τ, -, -, hτr, -⟩ := run_Ioo_eq_eta_alive hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2.1 ht
          exact OnePoint.coe_ne_infty _ (hτr.symm.trans hbt_p)
        · have hb_fin : b.path.finish = pole := hbp.symm ▸ hav_b.1
          have hbt_ne1 : b.path.run t ≠ pole := fun hp =>
            ht.2.ne (hb_s (Ioo_subset_Icc_self ht) unitInterval.one_mem (hp.trans (curve_finish_eq_run_one _ ▸ hb_fin).symm))
          have hbt_ne0 : b.path.run t ≠ pt 0 := fun h0 =>
            ht.1.ne' (hb_s (Ioo_subset_Icc_self ht) unitInterval.zero_mem (h0.trans (curve_start_eq_run_zero _ ▸ hb_0).symm))
          have ha_fin_ne : a.path.finish ≠ pole := fun hp =>
            hbt_ne1 (hqU.2.2.2.2.1.2 (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) N17_2Chart.pole_mem (hqt.trans (hp.trans hqU1.symm)))
          have halife_ne : a.life ≠ ⊤ := fun htop => ha_fin_ne (N42_1InfiniteGeometry.infinite_geometry hsa.1 hsa.2.2.2.2.1 htop).2.1
          obtain ⟨B_a, hp_a, hfr_a⟩ := hsa.2.2.2.2.2.1
          obtain ⟨x₀, hx₀, hx₀_fin, -, -, -⟩ := finite_life_endpoint_on_side hk.1 hw₀ hw0_opp_gt hfr_a hsa.1
            hsa.2.2.2.2.1 hp_a halife_ne
          have hbt_sray : b.path.run t ∈ s.physicalRay :=
            hqU_pre_sray _ (hb_tr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) hbt_ne0 hbt_ne1 (by rw [hqt, hx₀_fin]; exact ⟨x₀, hx₀, rfl⟩)
          exact Set.disjoint_left.1 (Eq.subst (motive := fun c : Curve => Disjoint c.trace s.physicalRay)
          (show G_v (R_inp (U, h)) = b.path by first | exact hbp.symm | (rw [hReq_h]; exact hbp.symm))
          (hav_b.2 s ((Profile.afterUp_required_iff _ _ _ _ _).2 hreq))) ⟨t, Ioo_subset_Icc_self ht, rfl⟩ hbt_sray
  -- 5. Combine `hfiber_match`, `afterUp_avoids_iff_map`, and `given_normalize_restrict`
  --    to obtain BOTH conclusions of `comparison1` on `restrictedPaired p k`!
  obtain ⟨hRP_prob, -, hRP_ac⟩ := restrictedPaired_prob_and_fst hk hp hend (h72 p hp)
  have hU_map_ac : (restrictedPaired p k).map U_code ≪ P.map (ambArcCode p k s) := by
    have h1 : (paired k w₀).map U_code = P.map (ambArcCode p k s) := by
      change (paired k w₀).map U_code = (w₀.field k).map (ambArcCode p k s)
      rw [← N37_3.paired_snd hk.1 hw₀.1, Measure.map_map hU_m measurable_snd]; rfl
    rw [← h1]; exact hRP_ac.map hUcode_m
  refine ⟨?_, ?_⟩
  · filter_upwards [hU_map_ac hU_geom_P] with U hU
    exact ⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2.1, hU.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.2.1⟩
  · -- First show `Given (paired k w₀) U_code Prod.fst (fun U => (κ U).map G_w)`, apply `given_normalize_restrict`
    -- on `Q = {p | p.avoids p.2}`, and then identify `normalize (((κ U).map G_w).restrict avoids) = inChart (qU U).chart (p_U.ordinaryLaw k)`!
    have hG_P_gw : Given P (ambArcCode p k s) G_w (fun U => (κ U).map G_w) := by
      have hG_id : Given P (ambArcCode p k s) id (fun U => κ U) := by
        refine ⟨hU_m.aemeasurable, measurable_id.aemeasurable, κ.measurable.aemeasurable,
          Eventually.of_forall fun _ => inferInstance, fun A B hA hB => ?_⟩
        have h1 : P {h | ambArcCode p k s h ∈ A ∧ h ∈ B} = πM (A ×ˢ B) := by
          rw [Measure.map_apply hpairm (hA.prod hB)]; rfl
        change P {h | ambArcCode p k s h ∈ A ∧ h ∈ B} = _
        rw [h1, ← πM.disintegrate κ, Measure.compProd_apply_prod hA hB, hfst_π,
          ← setLIntegral_map hA (κ.measurable_coe hB) hU_m]
      exact given_map_snd hGwm hG_id
    have hG_pair : Given (paired k w₀) U_code Prod.fst (fun U => (κ U).map G_w) := by
      rw [← hGwlaw]
      have h1 : Given (P.map (fun h => (G_w h, h))) U_code Prod.fst (fun U => (κ U).map G_w) := by
        have hmap_eq : (P.map (fun h => (G_w h, h))).map U_code = P.map (ambArcCode p k s) := by
          rw [Measure.map_map hUcode_m (show Measurable (fun h : HField => (G_w h, h)) from hGwm.prodMk measurable_id)]; rfl
        refine ⟨hUcode_m.aemeasurable, measurable_fst.aemeasurable, hmap_eq ▸ hG_P_gw.2.2.1,
          hmap_eq ▸ hG_P_gw.2.2.2.1, fun A B hA hB => ?_⟩
        rw [Measure.map_apply (show Measurable (fun h : HField => (G_w h, h)) from hGwm.prodMk measurable_id)
          (show MeasurableSet {z : Curve × HField | U_code z ∈ A ∧ z.1 ∈ B} from (hUcode_m hA).inter (measurable_fst hB))]
        have hpre : (fun h => (G_w h, h)) ⁻¹' {z | U_code z ∈ A ∧ z.1 ∈ B} =
            {h | ambArcCode p k s h ∈ A ∧ G_w h ∈ B} := rfl
        rw [hpre, hG_P_gw.2.2.2.2 A B hA hB]
        have hfm : AEMeasurable (fun U => (κ U).map G_w B) (P.map (ambArcCode p k s)) :=
          (Measure.measurable_coe hB).comp_aemeasurable hG_P_gw.2.2.1
        rw [← setLIntegral_map_aem hA hfm hU_m.aemeasurable, ← hmap_eq, setLIntegral_map_aem hA (hmap_eq ▸ hfm) hUcode_m.aemeasurable]
      exact h1
    have hQ_m : MeasurableSet {q : Curve × Curve | p.avoids q.2} := measurable_snd (measurableSet_avoids p)
    have hpos : 0 < paired k w₀ {z : Curve × HField | p.avoids z.1} := by
      have h1 : paired k w₀ {z : Curve × HField | p.avoids z.1} = p.mass k := by
        change paired k w₀ (Prod.fst ⁻¹' {c : Curve | p.avoids c}) = p.mass k
        rw [← Measure.map_apply measurable_fst (measurableSet_avoids p), N4_5ZT.paired_fst hk.1 hw₀.1]
        simp [Profile.mass, Profile.restricted, Measure.restrict_apply_univ]
        rfl
      rw [h1]; exact (ordinaryLaw_of_n7_2 hend (h72 p hp)).1
    haveI : IsProbabilityMeasure (paired k w₀) := N4_5K.isProb_paired hk hw₀
    obtain ⟨-, -, hG_norm⟩ := given_normalize_restrict hUcode_m measurable_fst hG_pair hQ_m hpos
    refine N20_0.given_kernel_congr hG_norm ?_
    filter_upwards [hU_map_ac hU_geom_P, hU_map_ac hκ_inp_law, hU_map_ac hfiber_match] with
      U ⟨hUs, hUh, hUopp, huv, _, _, hdesc, hpUv, hpUe, hubot0, hutop0⟩ hκ_law hfm
    set p_U := p.afterUp s (qU U) (u_rem U)
    set v_U := p_U.actual k
    have hvU_rdy : v_U.ready := (afterUp_opp_marks_and_cum hk hp hend hreq hUs hUh hUopp hdesc ⟨hubot0.ge, hutop0.ge⟩).2.2.1
    obtain ⟨G_v, hGvm, hGvlaw, -⟩ := exists_chordal_reader hk hvU_rdy
    have hmatch_U := hfm G_v hGvm hGvlaw
    -- Show `((κ U).map G_w).restrict {c | p.avoids c} = inChart (qU U).chart (p_U.restricted k)`!
    have hrest_eq : ((κ U).map G_w).restrict {c : Curve | p.avoids c} = inChart (qU U).chart (p_U.restricted k) := by
      have hch_v : (κ U).map (fun h => G_v (R_inp (U, h))) = chordal k v_U := by
        rw [← N4_5ZT.paired_fst hk.1 hvU_rdy.1, ← hGvlaw, ← hκ_law,
          Measure.map_map measurable_fst (show Measurable (fun h : HField => (G_v h, h)) from hGvm.prodMk measurable_id),
          Measure.map_map (show Measurable (Prod.fst ∘ fun h : HField => (G_v h, h)) from hGvm) (hRm U)]
        rfl
      have hAv_v : ∀ᵐ h ∂κ U, p_U.avoids (G_v (R_inp (U, h))) ↔ p.avoids ((G_v (R_inp (U, h))).map (qU U).chart) := by
        have hflank := (afterUp_opp_marks_and_cum hk hp hend hreq hUs hUh hUopp hdesc ⟨hubot0.ge, hutop0.ge⟩).2.2.2.2.2
        have hAv_OU := ae_avoid_open_reading_ge hk hvU_rdy s (afterUp_flank_isOpen hUs hUh hUopp)
          (fun _ hx => hx.1) (fun x hx => (hflank x hx.1 hx.2).ge)
        have htr_v : ∀ᵐ c ∂chordal k v_U, c.trace ⊆ closure half := N3_2.ae_trace hk.1 hvU_rdy.1
        have htr_κ := ae_of_ae_map (hGvm.comp (hRm U)).aemeasurable (hch_v.symm ▸ htr_v)
        have hOU_κ := ae_of_ae_map (hGvm.comp (hRm U)).aemeasurable (hch_v.symm ▸ hAv_OU)
        filter_upwards [htr_κ, hOU_κ] with h htr hOU
        have hiff := afterUp_avoids_iff_map (u_rem := physRemaining s (p.wall s) U) hreq hUs hUh hUopp htr
        dsimp only [Function.comp_apply] at hiff htr
        refine hiff.trans ?_
        exact ⟨fun h' => h'.1, fun h' => ⟨h', disjoint_openTrace_of_flank hUs hUh hUopp htr hOU (h'.2 s hreq)⟩⟩
      have hset_ae : ∀ A : Set Curve,
          ({h : HField | G_w h ∈ A ∧ p.avoids (G_w h)} : Set HField) =ᵐ[κ U]
            {h : HField | (G_v (R_inp (U, h))).map (qU U).chart ∈ A ∧ p_U.avoids (G_v (R_inp (U, h)))} := fun A => by
        filter_upwards [hmatch_U, hAv_v] with h hmh hav_iff
        refine propext ?_
        change (G_w h ∈ A ∧ p.avoids (G_w h)) ↔ ((G_v (R_inp (U, h))).map (qU U).chart ∈ A ∧ p_U.avoids (G_v (R_inp (U, h))))
        constructor
        · rintro ⟨hA', hp'⟩
          have heq := hmh (Or.inl hp')
          exact ⟨heq.symm ▸ hA', hav_iff.2 (heq.symm ▸ hp')⟩
        · rintro ⟨hA', hpU'⟩
          have heq := hmh (Or.inr hpU')
          exact ⟨heq ▸ hA', heq ▸ hav_iff.1 hpU'⟩
      ext A hA
      have hm_v : Measurable (fun h : HField => G_v (R_inp (U, h))) :=
        hGvm.comp (hRm U)
      have hae_map_ch : AEMeasurable (fun c : Curve => c.map (qU U).chart) (chordal k v_U) :=
        N14_1.aemeasurable_map_chordal hk.1 hvU_rdy.1 (incident_side_of_free hUs hUh hUopp).2.1.2.2.2.2.1.1.1.2
      have hae_map : AEMeasurable (fun c : Curve => c.map (qU U).chart) (p_U.restricted k) :=
        hae_map_ch.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
      have hmeas_rhs : inChart (qU U).chart (p_U.restricted k) A =
          κ U {h : HField | (G_v (R_inp (U, h))).map (qU U).chart ∈ A ∧ p_U.avoids (G_v (R_inp (U, h)))} := by
        rw [inChart, Measure.map_apply_of_aemeasurable hae_map hA]
        let f_mk := hae_map_ch.mk (fun c : Curve => c.map (qU U).chart)
        have hf_m : Measurable f_mk := hae_map_ch.measurable_mk
        have hf_ae : (fun c : Curve => c.map (qU U).chart) =ᵐ[chordal k v_U] f_mk := hae_map_ch.ae_eq_mk
        have hf_ae_r : (fun c : Curve => c.map (qU U).chart) =ᵐ[p_U.restricted k] f_mk :=
          (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) hf_ae
        have hpre_ae1 : ((fun c : Curve => c.map (qU U).chart) ⁻¹' A : Set Curve) =ᵐ[p_U.restricted k] f_mk ⁻¹' A := by
          filter_upwards [hf_ae_r] with c hc; exact propext (by simp [hc])
        have hpre_ae2 : ({h : HField | f_mk (G_v (R_inp (U, h))) ∈ A ∧ p_U.avoids (G_v (R_inp (U, h)))} : Set HField) =ᵐ[κ U]
            {h : HField | (G_v (R_inp (U, h))).map (qU U).chart ∈ A ∧ p_U.avoids (G_v (R_inp (U, h)))} := by
          filter_upwards [ae_of_ae_map hm_v.aemeasurable (hch_v.symm ▸ hf_ae)] with h hh
          exact propext (by simp [hh])
        rw [measure_congr hpre_ae1, Profile.restricted, Measure.restrict_apply (hf_m hA),
          ← hch_v, Measure.map_apply hm_v ((hf_m hA).inter (measurableSet_avoids p_U))]
        exact measure_congr hpre_ae2
      rw [Measure.restrict_apply hA, Measure.map_apply hGwm (hA.inter (measurableSet_avoids p)), hmeas_rhs]
      exact measure_congr (hset_ae A)
    rw [hrest_eq]
    have hae : AEMeasurable (fun c : Curve => c.map (qU U).chart) (p_U.restricted k) :=
      (N14_1.aemeasurable_map_chordal hk.1 hvU_rdy.1 (incident_side_of_free hUs hUh hUopp).2.1.2.2.2.2.1.1.1.2).mono_ac
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    unfold Profile.ordinaryLaw inChart normalize
    rw [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, preimage_univ, Measure.map_smul]
    exact hae

end IGBlueprint.Lib.N7_4
