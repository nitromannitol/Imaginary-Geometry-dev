import IGBlueprint.Lib.N11_1RepReadKer
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N11_1FinStaWall
import IGBlueprint.Lib.N11_1FinCan

/-! # Node 11.1: `Read`, the law of the field given the record -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint
open IGBlueprint.Lib.N4_1Parts (Good)
open IGBlueprint.Lib.N11_1FinHit
open IGBlueprint.Lib.N11_1FinRec
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE cutE_coe)
open IGBlueprint.Lib.N11_1FinGeo (pt_open)

variable {n N : ℕ} {k δ B : ℝ} {P : Partition n} {S : PrefixStop}

/-! ### The law before the curve -/

/-- The mean depends only on its values off the path. -/
theorem Mean.congr {w : Word} {a : Stage} {T : ℝ≥0∞} {m m' : ℂ → ℝ} (h : Mean k w a T m)
    (e : EqOn m m' (off (cutE a T))) : Mean k w a T m' where
  harm z hz := by
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 (h.harm z hz)
    filter_upwards [(isOpen_offc _).mem_nhds hz] with y hy using e hy
  conv K h1 h2 h3 h4 s hs := (h.conv K h1 h2 h3 h4 s hs).congr_right (e.mono h4)
  calm x hx := (h.calm x hx).congr' (by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [e hz])
  far hp := (h.far hp).congr' (by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    rw [e hz])
  side z hz := by
    obtain ⟨Y, b, l, Bad, g, hs⟩ := h.side z hz
    exact ⟨Y, b, l, Bad, g, hs.diff, hs.bij, hs.dat, hs.lift,
      fun y hy => (e (connectedComponentIn_subset _ _ hy)).symm.trans (hs.eq y hy), hs.free⟩

theorem cut_zero {w : Word} {a : Stage} (ha : Fine w a) : cutE a 0 = Curve.const (pt 0) := by
  rw [← ENNReal.coe_zero, cutE_coe, path_cut ha.reg.gen]
  have h0 : a.η 0 = 0 := ha.reg.gen.1.1
  refine congrArg Curve.ofFun (funext fun u => ?_)
  show pt (a.η (((0 : ℝ≥0) : ℝ) * u).toNNReal) = pt 0
  rw [NNReal.coe_zero, zero_mul, Real.toNNReal_zero, h0]

theorem const_core (hP : P.valid N B δ) : (Curve.const (pt 0)).map P.core = Curve.const (pt 0) :=
  N17_2Chart.ofFun_congr fun u => by
    show P.core ((Curve.const (pt 0)).run u) = pt 0
    rw [N42_1Fin.const_run _ _ u.2, core_zero hP]

theorem law_zero (hC : Conv) (hk : ordinary k) (hP : P.valid N B δ) {a : Stage} (ha : Fine P.d.w a) :
    Law k P (Curve.const (pt 0)) (P.d.w.field k) (P.d.w.mean k) := by
  have hF : IsProbabilityMeasure (P.d.w.field k) := N7_1F.isProb_word k P.d.w
  obtain ⟨m, hm⟩ := hC k P.d.w a 0 hk hP.1.1 ha zero_le
  have hm' := hm.congr (hm.at_zero ha)
  have hcut := (const_core hP).trans (cut_zero ha).symm
  have h0 : pt 0 ∈ closure half := by
    have : (0 : ℂ) ∈ closure IGBlueprint.H := by
      have e : closure IGBlueprint.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
      rw [e]; simp
    exact image_closure_subset_closure_image pt_open.continuous (mem_image_of_mem _ this)
  refine ⟨hF, ?_, ?_, a, 0, ha, zero_le, hcut, hm', ?_⟩
  · rw [DefectA06.trace_const]
    exact singleton_subset_iff.2 h0
  · rw [trace_zero hP, disjoint_singleton_left]
    intro h1
    obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 h1
    exact (N11_1FinSta.gate_ne hP i hz).2.2 e
  · have hη := N4_3Start.eta_continuous ha.reg.gen
    refine law_all hη (isOpen_offc _) (fun z hz => hz.1) (by rw [hcut]; exact hm'.harm) fun i _ => ?_
    have hG := N25_2.gff_gffLaw N7_1F.hWin_adm (N7_1F.locInt_mean k P.d.w)
    have h1 := N26_1Fin.gff_char N7_1F.hWin_adm hG (tst i)
    have h2 : Qe a 0 (tst i) = greenCov (points hWin) (tst i) (tst i) := by
      have h3 : ∀ j : ℕ, N11_1FinKer.offCov a (min 0 (j : ℝ≥0∞)).toNNReal (tst i) =
          greenCov (points hWin) (tst i) (tst i) := fun j => by
        rw [min_eq_left zero_le, ENNReal.toNNReal_zero, N11_1FinKer.offCov]
        congr 1
        have h4 : a.track 0 = {0} := by
          rw [Stage.track, Icc_self, image_singleton, ha.reg.gen.1.1]
        rw [h4]
        refine sdiff_eq_left.2 (disjoint_left.2 ?_)
        rintro z hz ⟨-, h5⟩
        rw [mem_singleton_iff.1 h5] at hz
        exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)
      simp only [Qe, h3, ciInf_const]
    rw [h2, ← h1]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    simp only [cis, id, mul_comm]

/-! ### The kernel -/

theorem restrict_prod {T Z : Type} [MeasurableSpace T] [MeasurableSpace Z] {μ : Measure T} [IsFiniteMeasure μ]
    {K : Kernel T Z} [IsMarkovKernel K] {D : Set T} (hD : MeasurableSet D) :
    (μ.compProd K).restrict (Prod.fst ⁻¹' D) = (μ.restrict D).compProd K := by
  ext A hA
  have h1 : MeasurableSet (A ∩ Prod.fst ⁻¹' D : Set (T × Z)) := hA.inter (measurable_fst hD)
  rw [Measure.restrict_apply hA, Measure.compProd_apply h1, Measure.compProd_apply hA,
    ← lintegral_indicator hD]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ D
  · rw [indicator_of_mem ht]
    congr 1
    ext z
    exact ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩
  · rw [indicator_of_notMem ht]
    refine measure_mono_null (fun z hz => ?_) measure_empty
    exact ht hz.2

/-- **(6) The conditional law of the field given the record.** -/
theorem read : Read := by
  intro hC k δ B n N hk _ P S hP hS
  have hw : P.d.w.ready := hP.1.1
  obtain ⟨Ω, _, hs, Q, hQ, _, _, _, _, β, _, _, hcp⟩ := N11_1FinKer.exists_canon hk.1 hw.1
  obtain ⟨F, X, hG⟩ : ∃ F X, Good k P.d.w Q F X β := ⟨_, _, N11_1FinKer.good_of_coupling hk.1 hw.1 hcp⟩
  obtain ⟨ρ, hρ⟩ := exists_cpl hk.1 hw.1 hG
  have hρp := hρ.prob
  obtain ⟨e, he, he'⟩ := exists_past hk hP hS hG
  have hem : Measurable e := he.mono (iSup_le fun i => N2_2Integrand.stop_le _) le_rfl
  obtain ⟨r, hr, hr'⟩ := exists_rd hk hP hS hG
  have hf := rd_fine hk hw hG
  have hprob : IsProbabilityMeasure (chordal k P.d.w) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  have hD := dn_meas hP
  -- the confined curves
  have hconf : ({c | P.confined S c} : Set Curve) =ᵐ[chordal k P.d.w] r ⁻¹' Dn P := by
    filter_upwards [hr'] with c ⟨h1, a, h2, h3⟩
    refine propext ?_
    show P.confined S c ↔ r c ∈ Dn P
    rw [h1, ← h3]
    exact conf_iff hP hS h2
  have hread : (P.read S) =ᵐ[chordal k P.d.w] r := hr'.mono fun c h => h.1.symm
  have : Nonempty HField := ⟨0⟩
  have hem2 : Measurable fun p : Ω × HField => e p.1 := hem.comp measurable_fst
  let K : Kernel Curve HField := condDistrib (fun p : Ω × HField => p.2) (fun p => e p.1) ρ
  have hmap : ρ.map (fun p => e p.1) = Q.map e := by
    rw [← hρ.fst, Measure.map_map hem measurable_fst]; rfl
  have hK : ρ.map (fun p => (e p.1, p.2)) = (Q.map e).compProd K := by
    rw [← hmap]
    exact (compProd_map_condDistrib hem2.aemeasurable measurable_snd.aemeasurable).symm
  have hμ : IsProbabilityMeasure (Q.map e) :=
    (Measure.isProbabilityMeasure_map_iff hem.aemeasurable).2 inferInstance
  have hre : ∀ᵐ ω ∂Q, r (pth X ω) = e ω := by
    have h1 := hr'
    rw [← pth_law hk hw hG] at h1
    filter_upwards [ae_of_ae_map (pth_meas hG).aemeasurable h1, he', hG.reg] with ω a1 a2 a3
    rw [a1.1, a2, pth_eq a3.2]
  -- the law of the records
  have hrec : P.records k S = (Q.map e).restrict (Dn P) := by
    unfold Partition.records
    rw [Measure.restrict_congr_set hconf, Measure.map_congr (ae_restrict_of_ae hread),
      ← Measure.restrict_map hr hD, ← pth_law hk hw hG, Measure.map_map hr (pth_meas hG)]
    exact congrArg (fun μ : Measure Curve => μ.restrict (Dn P)) (Measure.map_congr hre)
  have hpair : (paired k P.d.w).map (fun x => (r x.1, x.2)) = ρ.map fun p => (e p.1, p.2) := by
    have h1 := N4_1.aemeasurable_pathPair hk.1 hw.1
    have h2 : Measurable fun x : Curve × HField => (r x.1, x.2) :=
      (hr.comp measurable_fst).prodMk measurable_snd
    have h3 : Measurable fun p : Ω × HField => (X p.1, p.2) :=
      (hG.meas.comp measurable_fst).prodMk measurable_snd
    unfold paired
    rw [AEMeasurable.map_map_of_aemeasurable h2.aemeasurable h1, ← hρ.law,
      AEMeasurable.map_map_of_aemeasurable (by rw [hρ.law]; exact h2.comp_aemeasurable h1) h3.aemeasurable]
    refine Measure.map_congr ?_
    have h4 : ∀ᵐ ω ∂Q, r (X ω).path = e ω := by
      filter_upwards [hre, hG.reg] with ω a1 a2
      rw [← pth_eq a2.2, a1]
    rw [← hρ.fst] at h4
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h4] with p hp
    exact Prod.ext hp rfl
  have hwhole : whole k P S = (P.records k S).compProd K := by
    have hq : Measure.QuasiMeasurePreserving Prod.fst (paired k P.d.w) (chordal k P.d.w) :=
      ⟨measurable_fst, by rw [N4_5ZT.paired_fst hk.1 hw.1]⟩
    have h2 : Measurable fun x : Curve × HField => (r x.1, x.2) :=
      (hr.comp measurable_fst).prodMk measurable_snd
    have h3 : (fun x : Curve × HField => (P.read S x.1, x.2)) =ᵐ[paired k P.d.w] fun x => (r x.1, x.2) := by
      filter_upwards [hq.ae hread] with x hx
      exact Prod.ext hx rfl
    unfold whole
    rw [show {x : Curve × HField | P.confined S x.1} = Prod.fst ⁻¹' {c | P.confined S c} from rfl,
      Measure.restrict_congr_set (hq.preimage_ae_eq hconf), Measure.map_congr (ae_restrict_of_ae h3),
      hrec, ← restrict_prod hD, ← hK, ← hpair, Measure.restrict_map h2 (measurable_fst hD)]
    rfl
  obtain ⟨ω, hω⟩ := hf.exists
  refine ⟨(hr hD).nullMeasurableSet.congr hconf.symm,
    (hr.aemeasurable.congr hread.symm).restrict, law_zero hC hk hP hω, K, inferInstance, hwhole, ?_⟩
  rw [hrec, ae_restrict_iff' hD]
  filter_upwards [rd_fib hem.aemeasurable (law_ae hC hk hP hS hG hρ he he' hK)] with t ht
  obtain ⟨ω, h1, rfl⟩ := ht
  exact h1

end IGBlueprint.Lib.N11_1Rep
