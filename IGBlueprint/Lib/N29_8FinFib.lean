import IGBlueprint.Lib.N29_8FinSurv
import IGBlueprint.Lib.N21_3Clopen

/-!
# Node 29.8: the conditional law at clock times

`Fib`: at rational ray times the field has the conditional Gaussian law of the exterior with the force mean.
`law_at`: the same at every stopping time of the clock information, in integrated form.
`chr_meas`: the character is known at fixed clock times.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {J : ℚ → MeasurableSpace Ω}
  {I : Ω → Set ℝ} {Z : Ω → ℝ → ℂ} {f : Ω → HField} {q b : ℝ} {w : Word} {W : Ω → ℝ≥0 → ℝ} {M : ℚ → Ω → HField}

/-- The character of the force mean along the path. -/
def Ch (I : Ω → Set ℝ) (Z : Ω → ℝ → ℂ) (q : ℝ) (w : Word) (b : ℝ) (W : Ω → ℝ≥0 → ℝ) (φ : HTest) (ω : Ω) : ℝ≥0 → ℂ :=
  chr (pth I Z ω) q w b (W ω) φ

/-- The conditional Gaussian law of `f` at the rational ray times, with a harmonic mean. The law may be given more
information than the past `J t` (for example the mean itself); on surviving tests its character is known from `J t`. -/
structure Fib (P : Measure Ω) (J : ℚ → MeasurableSpace Ω) (I : Ω → Set ℝ) (Z : Ω → ℝ → ℂ) (f : Ω → HField)
    (q : ℝ) (w : Word) (b : ℝ) (W : Ω → ℝ≥0 → ℝ) (M : ℚ → Ω → HField) : Prop where
  obs : Obs P J I Z
  fm : Measurable f
  drv : ∀ ω, (pth I Z ω).driven (W ω)
  law : ∀ t : ℚ, ∃ J' : MeasurableSpace Ω, J t ≤ J' ∧ J' ≤ mΩ ∧ ∀ φ : HTest, ∀ᵐ ω ∂P, (t : ℝ) ∈ I ω → Z ω t ∈ H →
    condExp J' P (fun ω => cis (f ω φ)) ω =
      charGaussian (M t ω φ) (greenCov (H \ (pth I Z ω).track (ckt I Z t ω)) φ φ)
  harm : ∀ t : ℚ, ∀ᵐ ω ∂P, (t : ℝ) ∈ I ω → Z ω t ∈ H →
    HarmonicDist (M t ω) (H \ (pth I Z ω).track (ckt I Z t ω))
  mean : ∀ t : ℚ, ∀ᵐ ω ∂P, (t : ℝ) ∈ I ω → Z ω t ∈ H → ∀ φ, (pth I Z ω).survives φ (ckt I Z t ω) →
    M t ω φ = ∫ z, (pth I Z ω).forceMean q w b (ckt I Z t ω) (W ω (ckt I Z t ω)) 0 z * φ z
  known : ∀ (t : ℚ) (φ : HTest), ∃ v : Ω → ℂ, StronglyMeasurable[J t] v ∧ ∀ᵐ ω ∂P, (t : ℝ) ∈ I ω → Z ω t ∈ H →
    (pth I Z ω).survives φ (ckt I Z t ω) → v ω = Ch I Z q w b W φ ω (ckt I Z t ω)

theorem ext_clopen {a : HalfPath} (ha : a.valid) (t : ℝ≥0) :
    a.exterior t ⊆ H \ a.track t ∧ IsOpen ((H \ a.track t) \ a.exterior t) := by
  have hcl : IsClosed (a.track t) := (N29_3.isCompact_image ha.1 t).isClosed
  have hE : a.exterior t = QuantumZipper.H \ fillH (a.track t) := ext_eq ha t
  have h1 : a.exterior t ⊆ H \ a.track t := by rw [hE]; exact HalfPlaneSep.H_diff_fillH_subset_H_diff hcl
  refine ⟨h1, isOpen_iff_mem_nhds.2 ?_⟩
  rintro z ⟨hzV, hzE⟩
  have hO : IsOpen (H \ a.track t) := QuantumZipper.isOpen_H.sdiff hcl
  refine mem_of_superset ((hO.connectedComponentIn (x := z)).mem_nhds (mem_connectedComponentIn hzV))
    fun y hy => ⟨connectedComponentIn_subset _ _ hy, fun hyE => hzE ?_⟩
  rw [hE] at hyE ⊢
  have h2 := HalfPlaneSep.connectedComponentIn_subset_H_diff_fillH hcl hyE
  refine h2 ?_
  rw [show QuantumZipper.H \ a.track t = H \ a.track t from rfl, ← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn hzV

/-- The energy of a surviving test only sees the exterior. -/
theorem green_ext {a : HalfPath} (ha : a.valid) {t : ℝ≥0} {φ : HTest} (hs : a.survives φ t) :
    greenCov (H \ a.track t) φ φ = greenCov (a.exterior t) φ φ := by
  obtain ⟨h1, h2⟩ := ext_clopen ha t
  have hO : IsOpen (H \ a.track t) := QuantumZipper.isOpen_H.sdiff (N29_3.isCompact_image ha.1 t).isClosed
  exact N21_3.zeroGFFTestCov_eq_of_isClopen_general (ext_open ha t) h1 h2
    fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hs h)

theorem Fib.val (h : Fib P J I Z f q w b W M) (ω : Ω) : (pth I Z ω).valid := pth_valid h.obs ω

theorem Fib.dr (h : Fib P J I Z f q w b W M) (ω : Ω) (T : ℝ≥0) :
    Drv (pth I Z ω) (Wc (pth I Z ω) (W ω) (T + 1)) (W ω) T :=
  driven_drv (h.val ω) (pth_inj h.obs ω) (h.drv ω) T

theorem cisf_meas (hf : Measurable f) (φ : HTest) : Measurable fun ω => cis (f ω φ) := by
  unfold cis
  exact Complex.continuous_exp.measurable.comp ((Complex.measurable_ofReal.comp
    ((LQGMetric.measurable_distOn_apply φ).comp hf)).mul_const _)

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := by unfold cis; rw [Complex.norm_exp_ofReal_mul_I]

theorem live_meas (h : Obs P J I Z) (t : ℚ) (φ : HTest) :
    MeasurableSet[J t] {ω | (t : ℝ) ∈ I ω ∧ Z ω t ∈ H ∧ (pth I Z ω).survives φ (ckt I Z t ω)} := by
  have e : {ω | (t : ℝ) ∈ I ω ∧ Z ω t ∈ H ∧ (pth I Z ω).survives φ (ckt I Z t ω)} =
      {ω | ({ω | (t : ℝ) ∈ I ω}.indicator fun ω => Z ω t) ω ∈ H} ∩
        {ω | (t : ℝ) ∈ I ω ∧ tsupport φ ⊆ (pth I Z ω).exterior (ckt I Z t ω)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff]
    by_cases ht : (t : ℝ) ∈ I ω
    · rw [indicator_of_mem (show ω ∈ {ω | (t : ℝ) ∈ I ω} from ht)]
      simp only [ht, true_and]; rfl
    · simp [ht]
  rw [e]
  exact @MeasurableSet.inter _ (J t) _ _ (h.pos t QuantumZipper.isOpen_H.measurableSet)
    (surv_meas h t φ.hasCompactSupport.isCompact)

omit mΩ in
theorem law_aux {J J' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y v : Ω → ℂ} {L : Set Ω} (h1 : J ≤ J') (h2 : J' ≤ mΩ) (hL : MeasurableSet[J] L) (hY : Integrable Y P)
    (hv : StronglyMeasurable[J] v) (e1 : ∀ᵐ ω ∂P, ω ∈ L → condExp J' P Y ω = v ω) :
    ∀ᵐ ω ∂P, ω ∈ L → condExp J P Y ω = v ω := by
  have e1' : L.indicator (condExp J' P Y) =ᵐ[P] L.indicator v := e1.mono fun ω h => by
    by_cases hω : ω ∈ L
    · rw [indicator_of_mem hω, indicator_of_mem hω, h hω]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
  have h5 : condExp J' P (L.indicator Y) =ᵐ[P] L.indicator (condExp J' P Y) := condExp_indicator hY (h1 _ hL)
  have hi : Integrable (L.indicator v) P := (integrable_condExp.indicator (h2 _ (h1 _ hL))).congr e1'
  have e2 : condExp J P (L.indicator Y) =ᵐ[P] L.indicator v := by
    refine (condExp_condExp_of_le h1 h2).symm.trans ((condExp_congr_ae (h5.trans e1')).trans ?_)
    rw [condExp_of_stronglyMeasurable (h1.trans h2) (hv.indicator hL) hi]
  filter_upwards [e2, condExp_indicator hY hL] with ω a1 a2 hω
  rw [a1, indicator_of_mem hω, indicator_of_mem hω] at a2
  exact a2.symm

theorem Fib.law' (h : Fib P J I Z f q w b W M) [IsProbabilityMeasure P] (t : ℚ) (φ : HTest) :
    ∀ᵐ ω ∂P, (t : ℝ) ∈ I ω → Z ω t ∈ H → (pth I Z ω).survives φ (ckt I Z t ω) →
      condExp (J t) P (fun ω => cis (f ω φ)) ω = Ch I Z q w b W φ ω (ckt I Z t ω) := by
  obtain ⟨v, hv, h4⟩ := h.known t φ
  have hYi : Integrable (fun ω => cis (f ω φ)) P :=
    Integrable.of_bound (cisf_meas h.fm φ).aestronglyMeasurable 1 (ae_of_all _ fun ω => (norm_cis _).le)
  have hm := h.mean t
  have hval := h.val
  have hL := live_meas h.obs t φ
  have key : ∀ᵐ ω ∂P, ω ∈ {ω | (t : ℝ) ∈ I ω ∧ Z ω t ∈ H ∧ (pth I Z ω).survives φ (ckt I Z t ω)} →
      condExp (J t) P (fun ω => cis (f ω φ)) ω = v ω := by
    obtain ⟨J', h1, h2, h3⟩ := h.law t
    refine @law_aux Ω (J t) J' mΩ P _ _ v _ h1 h2 hL hYi hv ?_
    filter_upwards [h3 φ, hm, h4] with ω a1 a2 a3 hω
    obtain ⟨b1, b2, b3⟩ := hω
    rw [a1 b1 b2, a2 b1 b2 φ b3, green_ext (hval ω) b3, a3 b1 b2 b3]
    rfl
  filter_upwards [key, h4] with ω a1 a2 b1 b2 b3
  rw [a1 ⟨b1, b2, b3⟩, a2 b1 b2 b3]

/-- **The conditional law at a stopping time of the clock.** -/
theorem Fib.law_at (h : Fib P J I Z f q w b W M) [IsProbabilityMeasure P] (hw : w.legal) {T : Ω → ℝ≥0}
    (hT : ST (obsF h.obs) T) {S : Set Ω} (hS : MeasurableSet[hT.measurableSpace] S) (φ : HTest)
    (hs : ∀ ω ∈ S, (pth I Z ω).survives φ (T ω)) :
    ∫ ω in S, cis (f ω φ) ∂P = ∫ ω in S, Ch I Z q w b W φ ω (T ω) ∂P := by
  have hY : Integrable (fun ω => cis (f ω φ)) P :=
    Integrable.of_bound (cisf_meas h.fm φ).aestronglyMeasurable 1 (ae_of_all _ fun ω => (norm_cis _).le)
  refine pass h.obs (stp_of_st h.obs hT) (past_of_st h.obs hT hS) (A := fun ω s => (pth I Z ω).survives φ s)
    (K := 1) (fun t => surv_meas h.obs t φ.hasCompactSupport.isCompact) (cisf_meas h.fm φ).aestronglyMeasurable
    (fun ω => (norm_cis _).le) (fun t => ?_) (fun ω s hs' => chr_le (h.val ω) _ hs')
    (fun ω hω => surv_right (h.dr ω _) (hs ω hω)) (fun ω hω => chr_right (h.dr ω _) hw (hs ω hω)) ?_
  · refine ((stronglyMeasurable_condExp (m := J t) (μ := P) (f := fun ω => cis (f ω φ))).mono
      (h.obs.le t)).aestronglyMeasurable.congr ?_
    exact (ae_restrict_iff' (h.obs.le t _ (live_meas h.obs t φ))).2
      ((h.law' t φ).mono fun ω h1 h2 => h1 h2.1 h2.2.1 h2.2.2)
  · intro t D hD hDs
    have hDm := h.obs.le t _ hD
    rw [← setIntegral_condExp (h.obs.le t) hY hD]
    refine setIntegral_congr_ae hDm ?_
    filter_upwards [h.law' t φ] with ω h1 h2
    obtain ⟨h3, h4, h5⟩ := hDs ω h2
    exact h1 h3 h4 h5

theorem meas_limC {Ω : Type} [MeasurableSpace Ω] {f : ℕ → Ω → ℂ} (h : ∀ n, Measurable (f n)) :
    Measurable fun ω => limUnder atTop fun n => f n ω :=
  (StronglyMeasurable.limUnder fun n => (h n).stronglyMeasurable).measurable

/-- **The character is known at fixed clock times.** -/
theorem Fib.chr_meas (h : Fib P J I Z f q w b W M) [IsProbabilityMeasure P] (hw : w.legal) (u : ℝ≥0) (φ : HTest) :
    ∃ G : Ω → ℂ, Measurable[obsF h.obs u] G ∧
      ∀ᵐ ω ∂P, (pth I Z ω).survives φ u → G ω = Ch I Z q w b W φ ω u := by
  classical
  set T : Ω → ℝ≥0 := fun _ => u with hTd
  have hT : Stp J I Z T := past_const h.obs u
  set g : ℚ → Ω → ℂ := fun t => condExp (J t) P fun ω => cis (f ω φ) with hg
  set D : ℕ → ℚ → Set Ω := fun n q => sel I Z T n q ∩
    {ω | (q : ℝ) ∈ I ω ∧ (pth I Z ω).survives φ (ckt I Z q ω)} with hD
  have hDm : ∀ n q, MeasurableSet[J q] (D n q) := fun n q =>
    @MeasurableSet.inter _ (J q) _ _ (sel_meas h.obs hT n q) (surv_meas h.obs q φ.hasCompactSupport.isCompact)
  have hone : ∀ n ω (B : Finset ℚ) (q : ℚ), B ⊆ grd n → q ∈ B → ω ∈ sel I Z T n q →
      ∑ q' ∈ B, (D n q').indicator (g q') ω = (D n q).indicator (g q) ω := fun n ω B q hB hq hω => by
    refine Finset.sum_eq_single q (fun q' hq' hne => ?_) fun hc => absurd hq hc
    exact indicator_of_notMem (fun hc => hne (sel_unique (hB hq') (hB hq) hc.1 hω)) _
  set G : Ω → ℂ := fun ω => limUnder atTop fun n => ∑ q ∈ grd n, (D n q).indicator (g q) ω with hG
  have hsum : ∀ (t : ℚ) ω, ω ∈ pastT I Z T t → ∀ᶠ n in atTop, ∑ q ∈ grd n, (D n q).indicator (g q) ω =
      ∑ q ∈ (grd n).filter (· ≤ t), (D n q).indicator (g q) ω := fun t ω ht => by
    have hr := h.obs.run ω
    filter_upwards [sel_ev h.obs T ω (sub_pos.2 ht.2)] with n hn
    obtain ⟨q, hq, hs, hc⟩ := hn
    have hqt : q ≤ t := by
      have h1 : ck (I ω) (Z ω) q < ck (I ω) (Z ω) t := by linarith
      exact_mod_cast (((ck_mono hr).lt_iff_lt hs.1.1.1 ht.1).1 h1).le
    rw [hone n ω _ q subset_rfl hq hs, hone n ω _ q (Finset.filter_subset _ _) (Finset.mem_filter.2 ⟨hq, hqt⟩) hs]
  refine ⟨G, fun B hB => ?_, ?_⟩
  · have key : ∀ t, MeasurableSet[J t] (G ⁻¹' B ∩ pastT I Z (fun _ => u) t) := fun t => by
      have e : G ⁻¹' B ∩ pastT I Z (fun _ => u) t = pastT I Z T t ∩
          (fun ω => limUnder atTop fun n => ∑ q ∈ (grd n).filter (· ≤ t), (D n q).indicator (g q) ω) ⁻¹' B := by
        ext ω
        simp only [mem_inter_iff, mem_preimage]
        rw [and_comm]
        refine and_congr_right fun ht => ?_
        have : G ω = limUnder atTop fun n => ∑ q ∈ (grd n).filter (· ≤ t), (D n q).indicator (g q) ω := by
          rw [hG]
          simp only [limUnder]
          rw [Filter.map_congr (hsum t ω ht)]
        rw [this]
      rw [e]
      refine @MeasurableSet.inter _ (J t) _ _ (hT t) ?_
      have hL := @meas_limC Ω (J t) (fun n ω => ∑ q ∈ (grd n).filter (· ≤ t), (D n q).indicator (g q) ω)
        (fun n => ?_)
      · exact hL hB
      refine @Finset.measurable_sum _ _ _ _ _ _ (J t) _ _ fun q hq => ?_
      have hle := h.obs.mono (Finset.mem_filter.1 hq).2
      have h9 : MeasurableSet[J t] (D n q) := hle _ (hDm n q)
      have h10 : Measurable[J t] (g q) := stronglyMeasurable_condExp.measurable.mono hle le_rfl
      exact Measurable.indicator h10 h9
    exact ⟨mem_of_past h.obs key, key⟩
  · filter_upwards [ae_all_iff.2 fun t => h.law' t φ] with ω h1 hs
    refine Tendsto.limUnder_eq ?_
    have hr := h.obs.run ω
    refine tendsto_def.2 fun V hV => ?_
    have h2 := (surv_right (h.dr ω _) hs).and ((chr_right (q := q) (b := b) (h.dr ω _) hw hs).eventually hV)
    obtain ⟨v, hv, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one u)).1 h2
    have hv' : (0 : ℝ) < v - u := sub_pos.2 (by exact_mod_cast hv)
    filter_upwards [sel_ev h.obs T ω hv'] with n hn
    obtain ⟨q, hq, hs', hc⟩ := hn
    obtain ⟨h3, h4, h5⟩ := elig_iff.1 hs'.1
    have h0 : (0 : ℝ) ≤ ck (I ω) (Z ω) q := u.coe_nonneg.trans h4.le
    have h6 : (ckt I Z q ω) ∈ Ioo u v := by
      refine ⟨?_, ?_⟩
      · rw [← NNReal.coe_lt_coe]; unfold ckt; rw [Real.coe_toNNReal _ h0]; exact h4
      · rw [← NNReal.coe_lt_coe]; unfold ckt; rw [Real.coe_toNNReal _ h0]; linarith
    obtain ⟨h7, h8⟩ := hsub h6
    rw [mem_preimage, hone n ω _ q subset_rfl hq hs', indicator_of_mem (show ω ∈ D n q from ⟨hs', h3, h7⟩)]
    simp only [hg]
    rw [h1 q h3 h5 h7]
    exact h8

end IGBlueprint.Lib.N29_8Fin
