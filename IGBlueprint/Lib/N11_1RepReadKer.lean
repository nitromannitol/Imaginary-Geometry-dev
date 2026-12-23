import IGBlueprint.Lib.N11_1RepReadRec

/-! # Node 11.1, the law of the field given the record: the characters of the kernel -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint
open IGBlueprint.Lib.N11_1FinFin (half_compact)
open IGBlueprint.Lib.N4_1Parts (Good)
open IGBlueprint.Lib.N11_1FinHit
open IGBlueprint.Lib.N11_1FinRec
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)
open IGBlueprint.Lib.N4_1Kernel (measurable_cexp_test norm_cexp_test)

/-- The integral against a kernel of a function of the record is read off the integrals over the events of the
record, if the answer is determined by the record on the event `O`. -/
theorem kernel_char {Ω T Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace T]
    [StandardBorelSpace T] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : Measure (Ω × Z)} [IsProbabilityMeasure ρ] {e : Ω → T} (he : Measurable e) {K : Kernel T Z}
    [IsMarkovKernel K] (hK : ρ.map (fun p => (e p.1, p.2)) = (P.map e).compProd K) {f : Z → ℂ}
    (hf : Measurable f) (hf1 : ∀ z, ‖f z‖ ≤ 1) {V : Ω → ℂ} (hV : AEMeasurable V P)
    (hV1 : ∀ᵐ ω ∂P, ‖V ω‖ ≤ 1)
    (h : ∀ A, MeasurableSet A → ∫ p in Prod.fst ⁻¹' (e ⁻¹' A), f p.2 ∂ρ = ∫ ω in e ⁻¹' A, V ω ∂P)
    {O : Set T} (hO : MeasurableSet O) {Gd : Set Ω} (hGd : ∀ᵐ ω ∂P, ω ∈ Gd)
    (hinj : ∀ x ∈ Gd, ∀ y ∈ Gd, e x = e y → e x ∈ O → V x = V y) :
    ∀ᵐ ω ∂P, e ω ∈ O → ∫ z, f z ∂K (e ω) = V ω := by
  have hμ : IsProbabilityMeasure (P.map e) := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  let V' : Ω → ℂ := (e ⁻¹' O).indicator (hV.mk V)
  have hV' : Measurable V' := hV.measurable_mk.indicator (he hO)
  have hVV : ∀ᵐ ω ∂P, V' ω = (e ⁻¹' O).indicator V ω := by
    filter_upwards [hV.ae_eq_mk] with ω h1
    simp only [V', indicator, h1]
  obtain ⟨g, hg, hge⟩ := N11_1FinFac.factor (P := P) he hV' (hGd.and hVV) fun x hx y hy hxy => by
    rw [hx.2, hy.2]
    by_cases hxO : e x ∈ O
    · rw [indicator_of_mem (show x ∈ e ⁻¹' O from hxO),
        indicator_of_mem (show y ∈ e ⁻¹' O by rw [mem_preimage, ← hxy]; exact hxO), hinj x hx.1 y hy.1 hxy hxO]
    · rw [indicator_of_notMem (show x ∉ e ⁻¹' O from hxO),
        indicator_of_notMem (show y ∉ e ⁻¹' O by rw [mem_preimage, ← hxy]; exact hxO)]
  have hem : Measurable fun p : Ω × Z => (e p.1, p.2) := (he.comp measurable_fst).prodMk measurable_snd
  have hfi : Integrable (fun p : T × Z => f p.2) ((P.map e).compProd K) :=
    Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable 1 (Eventually.of_forall fun p => hf1 p.2)
  have hJ : Integrable (fun t => ∫ z, f z ∂K t) (P.map e) := by
    have h1 : Integrable (fun p : T × Z => f p.2)
        ((Kernel.const Unit (P.map e) ⊗ₖ Kernel.prodMkLeft Unit K) ()) := hfi
    simpa using h1.integral_compProd
  have hgi : Integrable g (P.map e) := by
    refine (integrable_map_measure hg.aestronglyMeasurable he.aemeasurable).2 ?_
    refine Integrable.of_bound (hg.comp he).aestronglyMeasurable 1 ?_
    filter_upwards [hge, hVV, hV1] with ω h1 h2 h3
    rw [Function.comp_apply, ← h1, h2]
    exact (norm_indicator_le_norm_self V ω).trans h3
  have key : O.indicator (fun t => ∫ z, f z ∂K t) =ᵐ[P.map e] g := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hJ.indicator hO) hgi fun A hA _ => ?_
    have hAO := hA.inter hO
    rw [setIntegral_indicator hO]
    have e1 : ∫ t in A ∩ O, ∫ z, f z ∂K t ∂P.map e = ∫ p in Prod.fst ⁻¹' (e ⁻¹' (A ∩ O)), f p.2 ∂ρ := by
      have h1 := Measure.setIntegral_compProd (μ := P.map e) (κ := K) hAO MeasurableSet.univ
        (f := fun p : T × Z => f p.2) hfi.integrableOn
      simp only [Measure.restrict_univ] at h1
      have hs : AEStronglyMeasurable (fun p : T × Z => f p.2) (ρ.map fun p => (e p.1, p.2)) :=
        (hf.comp measurable_snd).aestronglyMeasurable
      rw [← h1, ← hK, setIntegral_map (hAO.prod MeasurableSet.univ) hs hem.aemeasurable]
      congr 2
      ext p
      simp
    rw [e1, h _ hAO, setIntegral_map hA hg.aestronglyMeasurable he.aemeasurable, preimage_inter,
      ← setIntegral_indicator (he hO)]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hge, hVV] with ω h1 h2
    rw [← h1, h2]
  filter_upwards [ae_of_ae_map he.aemeasurable key, hge, hVV] with ω h1 h2 h3 hω
  rw [indicator_of_mem hω] at h1
  rw [h1, ← h2, h3, indicator_of_mem (show ω ∈ e ⁻¹' O from hω)]

variable {n N : ℕ} {k δ B : ℝ} {P : Partition n} {S : PrefixStop}

/-- The records which miss the support of a test. -/
def Ot (P : Partition n) (φ : HTest) : Set Curve :=
  {t | Disjoint (mapOnTrace (closure half) P.core t).trace (pt '' tsupport φ)}

theorem ot_meas (hP : P.valid N B δ) (φ : HTest) : MeasurableSet (Ot P φ) :=
  (measurable_mapOnTrace half_compact (core_cont hP)) (N19_1Rep.meas_miss
    (φ.hasCompactSupport.isCompact.image N4_1.continuous_pt).isClosed)

theorem ot_iff {φ : HTest} {t : Curve} (ht : t.trace ⊆ closure half) :
    t ∈ Ot P φ ↔ tsupport φ ⊆ off (t.map P.core) := by
  show Disjoint _ _ ↔ _
  rw [mapOnTrace_apply ht]
  refine ⟨fun h z hz => ⟨φ.tsupport_subset hz, fun h1 => disjoint_left.1 h h1 ⟨z, hz, rfl⟩⟩,
    fun h => disjoint_right.2 ?_⟩
  rintro _ ⟨z, hz, rfl⟩ h1
  exact (h hz).2 h1

section Evolution

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {Q : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ}

theorem endCov_aem (hk : 0 < k) {w : Word} (hw : w.ready) (hG : Good k w Q F X β) {G : Set Curve}
    (hup : Upward G) (φ : HTest) : AEMeasurable (fun ω => endCov G (X ω) φ) Q := by
  have hE := IGBlueprint.Lib.N4_1Kernel.ev_of_good hG
  have hreg : ∀ᵐ ω ∂Q, (X ω).generated := hG.reg.mono fun _ h => h.2
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun i ω => N11_1FinKer.offCov (X ω) (stopN G i (X ω)) φ)
    (fun i => ⟨_, (N4_1Kernel.measurable_vcov_ev hE (stops hk hw hG hup i) φ φ).mono
      (N2_2Integrand.stop_le (stops hk hw hG hup i)) le_rfl, ?_⟩) ?_
  · filter_upwards [N4_1Kernel.vcov_eq_greenCov_of_le hE hk hreg (stops_le i)] with ω h
    exact (h φ).symm
  · filter_upwards [hreg] with ω h
    exact tendsto_endCov G (N4_3Start.eta_continuous h) φ

/-- **The kernel has the Gaussian character at one test off the record.** -/
theorem char_one (hC : Conv) (hk : ordinary k) (hP : P.valid N B δ) (hS : S.Valid) (hG : Good k P.d.w Q F X β)
    {ρ : Measure (Ω × HField)} (hρ : Cpl hG ρ) {e : Ω → Curve}
    (he : Measurable[⨆ i, (stops hk.1 hP.1.1 hG (dec_up hP hS) i).measurableSpace] e)
    (he' : ∀ᵐ ω ∂Q, e ω = P.read S (X ω).path) {K : Kernel Curve HField} [IsMarkovKernel K]
    (hK : ρ.map (fun p => (e p.1, p.2)) = (Q.map e).compProd K) (φ : HTest) :
    ∀ᵐ ω ∂Q, tsupport φ ⊆ off ((e ω).map P.core) →
      ∀ m, Mean k P.d.w (X ω) (stop (Dec P S) (X ω)) m →
        ∫ h : HField, cexp (I * ((h φ : ℝ) : ℂ)) ∂K (e ω) =
          charGaussian (∫ z, m z * φ z) (Qe (X ω) (stop (Dec P S) (X ω)) φ) := by
  have hw : P.d.w.ready := hP.1.1
  have hup := dec_up hP hS
  have hQ : IsProbabilityMeasure Q := hG.evol.1
  have hρp := hρ.prob
  have hle : (⨆ i, (stops hk.1 hw hG hup i).measurableSpace) ≤ mΩ :=
    iSup_le fun i => N2_2Integrand.stop_le _
  have hem : Measurable e := he.mono hle le_rfl
  obtain ⟨M, a, h1, h2, h3, h4⟩ := hρ.limit hk.1 hw hup φ
  have hA : Lim hk.1 hw hG hup φ a := ⟨M, h1, h3⟩
  have hf := rd_fine hk hw hG
  have hval := end_val hk.1 hw hG hup hρ hf hA
  have hcv := endCov_aem hk.1 hw hG hup φ
  have hcut : ∀ᵐ ω ∂Q, (e ω).trace ⊆ closure half ∧
      cutE (X ω) (stop (Dec P S) (X ω)) = (e ω).map P.core := by
    filter_upwards [he', hf] with ω a1 a2
    obtain ⟨b1, -, b2⟩ := read_cut hP hS a2.reg a2.simple.1
    rw [a1]; exact ⟨b1, b2⟩
  have hres := kernel_char hem hK (measurable_cexp_test φ) (norm_cexp_test φ)
    (V := fun ω => charGaussian (a ω) (endCov (Dec P S) (X ω) φ))
    (continuous_charG.measurable.comp_aemeasurable (h2.aemeasurable.prodMk hcv)) (by
      filter_upwards [hf] with ω h
      exact norm_charG (endCov_nonneg _ (N4_3Start.eta_continuous h.reg.gen) φ))
    (fun A hA => h4 _ (he hA)) (ot_meas hP φ)
    (hf.and (hcut.and hval)) (by
      rintro x ⟨fx, ⟨tx, cx⟩, vx⟩ y ⟨fy, ⟨ty, cy⟩, vy⟩ hxy hO
      have hs := (ot_iff tx).1 hO
      obtain ⟨m, hm⟩ := hC k P.d.w (X x) _ hk hw fx (stop_le_life _ _)
      obtain ⟨m', hm'⟩ := hC k P.d.w (X y) _ hk hw fy (stop_le_life _ _)
      have ec : cutE (X x) (stop (Dec P S) (X x)) = cutE (X y) (stop (Dec P S) (X y)) := by
        rw [cx, cy, hxy]
      have e1 := vx (by rw [cx]; exact hs) m hm
      have e2 := vy (by rw [cy, ← hxy]; exact hs) m' hm'
      have e3 : a x = a y := by
        rw [e1, e2]
        have hu := hm.unique hm' fx fy (stop_le_life _ _) (stop_le_life _ _) ec
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ tsupport φ
        · simp only [hu (show z ∈ off _ by rw [cx]; exact hs hz)]
        · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
      obtain ⟨g1, g2⟩ := same_cut fx fy (stop_le_life _ _) (stop_le_life _ _) ec
      have e4 : endCov (Dec P S) (X x) φ = endCov (Dec P S) (X y) φ := by
        have := cov_eq g2 φ
        rw [g1] at this
        show (⨅ j : ℕ, N11_1FinKer.offCov (X x) (min (stop (Dec P S) (X x)) (j : ℝ≥0∞)).toNNReal φ) = _
        rw [g1]; exact this
      show charGaussian _ _ = charGaussian _ _
      rw [e3, e4])
  filter_upwards [hres, hcut, hval] with ω a1 a2 a3 hs m hm
  rw [a1 ((ot_iff a2.1).2 hs), a3 (by rw [a2.2]; exact hs) m hm]
  rfl

/-- **The kernel is the law of the field given the record.** -/
theorem law_ae (hC : Conv) (hk : ordinary k) (hP : P.valid N B δ) (hS : S.Valid) (hG : Good k P.d.w Q F X β)
    {ρ : Measure (Ω × HField)} (hρ : Cpl hG ρ) {e : Ω → Curve}
    (he : Measurable[⨆ i, (stops hk.1 hP.1.1 hG (dec_up hP hS) i).measurableSpace] e)
    (he' : ∀ᵐ ω ∂Q, e ω = P.read S (X ω).path) {K : Kernel Curve HField} [IsMarkovKernel K]
    (hK : ρ.map (fun p => (e p.1, p.2)) = (Q.map e).compProd K) :
    ∀ᵐ ω ∂Q, e ω ∈ Dn P → ∃ m, Law k P (e ω) (K (e ω)) m := by
  have hw : P.d.w.ready := hP.1.1
  filter_upwards [ae_all_iff.2 fun i : Tix => char_one hC hk hP hS hG hρ he he' hK (tst i),
    he', rd_fine hk hw hG] with ω h1 h2 hf hD
  obtain ⟨b1, -, b2⟩ := read_cut hP hS hf.reg hf.simple.1
  rw [← h2] at b1 b2
  obtain ⟨m, hm⟩ := hC k P.d.w (X ω) _ hk hw hf (stop_le_life (Dec P S) _)
  refine ⟨m, inferInstance, b1, ?_, X ω, _, hf, stop_le_life _ _, b2.symm, hm, ?_⟩
  · have : Disjoint (mapOnTrace (closure half) P.core (e ω)).trace P.excluded := hD
    rwa [mapOnTrace_apply b1] at this
  · refine law_all (N4_3Start.eta_continuous hf.reg.gen) (isOpen_offc _) (fun z hz => hz.1)
      (by rw [← b2]; exact hm.harm) fun i hi => h1 i hi m hm

end Evolution

end IGBlueprint.Lib.N11_1Rep
