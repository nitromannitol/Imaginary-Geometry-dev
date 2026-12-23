import IGBlueprint.Lib.N21_1PartsTerminal
import IGBlueprint.Lib.N21_1PartsWord
import IGBlueprint.Lib.N21_1DiskMarginal

/-!
# Node 21.1: the conditional restart of the joint law from its characters

`given_restart`: if the recharted field has, given the whole path, the terminal characters of the
word at the cut (the conclusion of `RestartCore`), then the restarted pair has the joint law of the
word at the cut as its conditional law given the stopped record.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Parts

open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.RMk (Rec)

/-- The conditional character at the cut, bounded by one everywhere. -/
def cutChar (q C : ℝ) (φ : DiskTest) (J : Rec × Radial → ℝ) (p : Rec × Radial) : ℂ :=
  charGaussian (against (p.1.2.2.harmonic q C) φ - J p) (max (termRead φ p.2) 0)

theorem norm_cutChar_le (q C : ℝ) (φ : DiskTest) (J : Rec × Radial → ℝ) (p : Rec × Radial) :
    ‖cutChar q C φ J p‖ ≤ 1 := by
  unfold cutChar charGaussian
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.2
  have h : 0 ≤ max (termRead φ p.2) 0 := le_max_right _ _
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
    Complex.ofReal_re, zero_mul, one_mul, sub_zero, zero_sub, Complex.div_ofNat_re]
  linarith

theorem measurable_cutChar (q C : ℝ) (φ : DiskTest) {J : Rec × Radial → ℝ} (hJ : Measurable J) :
    Measurable (cutChar q C φ J) := by
  have hh : Measurable fun a : CircleWord => against (a.harmonic q C) φ :=
    ((measurable_wordHarmonic q C).mul
      (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hc : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
  exact hc.measurable.comp (((hh.comp measurable_fst.snd.snd).sub hJ).prodMk
    (((measurable_termRead φ).comp measurable_snd).max measurable_const))

theorem given_restart {q b C : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) (hk : ¬a.killed)
    {P : Measure DiskPair} (hP : DiskTerminal q b C a P)
    {L L₀ : CircleWord → Measure DiskPair}
    (hL : ∀ c : CircleWord, c.ordered → ¬c.killed → DiskTerminal q b C c (L c))
    (hL₀ : Measurable L₀) (hLe : ∀ c : CircleWord, c.ordered → L₀ c = L c)
    {τ : Radial → ℝ≥0} (hτ : RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ)
    {h : DiskPair → DiskField} :
    let ν := P.restrict {x | (τ x.1 : ℝ≥0∞) < x.1.life}
    let R := (radial q (b/Real.sqrt q) a).restrict {r | (τ r : ℝ≥0∞) < r.life}
    AEMeasurable h ν →
    (∀ φ : DiskTest, ∃ J : Rec × Radial → ℝ, Measurable J ∧
      (∀ᵐ z ∂R.map (fun r => r.record a (τ r)), TerminalRead q b z.2.2 φ (fun r => J (z,r))) ∧
      ∀ S : Set Radial, MeasurableSet S →
        ∫ x in Prod.fst ⁻¹' S, cis (h x φ) ∂ν =
          ∫ r in S, charGaussian
            (against ((r.atCut a (τ r)).harmonic q C) φ - J (r.record a (τ r), r.rest (τ r)))
            (termCov (r.rest (τ r)) φ) ∂R) →
    Given ν (fun x => x.1.record a (τ x.1)) (fun x => (x.1.rest (τ x.1), h x)) (fun z => L z.2.2) := by
  intro ν R hh hchar
  set μ := b/Real.sqrt q with hμ
  have : IsProbabilityMeasure (radial q μ a) := isProbabilityMeasure_radial hq ha
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure hq ha
  let s : Set Radial := {r | (τ r : ℝ≥0∞) < r.life}
  have hs : NullMeasurableSet s (radial q μ a) :=
    nullMeasurableSet_lt (measurable_coe_nnreal_ennreal.comp_aemeasurable hτ.1)
      IGBlueprint.Lib.OneUnique.measurable_life.aemeasurable
  -- the path marginal of the live restriction
  have hνR : ν.map Prod.fst = R := map_fst_restrict hP.1 hs
  have hfst : AEMeasurable (Prod.fst : DiskPair → Radial) ν := measurable_fst.aemeasurable
  let rec' (r : Radial) : Rec := r.record a (τ r)
  let rst (r : Radial) : Radial := r.rest (τ r)
  have hG : Given R rec' rst (fun z => radial q μ z.2.2) := radialMarkov_given_all hq ha τ hτ
  have hrec : AEMeasurable (rec' ∘ Prod.fst) ν :=
    (hνR.symm ▸ hG.1 : AEMeasurable rec' (ν.map Prod.fst)).comp_measurable measurable_fst
  have hrst : AEMeasurable (rst ∘ Prod.fst) ν :=
    (hνR.symm ▸ hG.2.1 : AEMeasurable rst (ν.map Prod.fst)).comp_measurable measurable_fst
  have hmaprec : ν.map (rec' ∘ Prod.fst) = R.map rec' := by
    rw [← AEMeasurable.map_map_of_aemeasurable (hνR.symm ▸ hG.1) hfst, hνR]
  -- the cut is ordered and live
  have hgood : ∀ᵐ z ∂R.map rec', z.2.2.ordered ∧ ¬z.2.2.killed := by
    have hm : MeasurableSet {z : Rec | z.2.2.ordered ∧ ¬z.2.2.killed} :=
      (measurableSet_ordered.inter measurableSet_killed.compl).preimage measurable_snd.snd
    refine (ae_map_iff hG.1 hm).2 ?_
    filter_upwards [ae_restrict_of_ae (ae_live_cut (μ := μ) hq ha hk), ae_restrict_mem₀ hs] with r hr hrs
    exact hr _ hrs
  let K : Rec → Measure DiskPair := fun z => L z.2.2
  have hKm : AEMeasurable K (R.map rec') :=
    (hL₀.comp measurable_snd.snd).aemeasurable.congr (hgood.mono fun z hz => hLe _ hz.1)
  have hKp : ∀ᵐ z ∂R.map rec', IsProbabilityMeasure (K z) :=
    hgood.mono fun z hz => (hL _ hz.1 hz.2).isProbabilityMeasure hq hz.1
  obtain ⟨κ, hκ, hκK⟩ := IGBlueprint.Lib.N1_1.exists_markov_version hKm hKp
  obtain ⟨κ₁, hκ₁, hκ₁K, hjoint⟩ := IGBlueprint.Lib.N1_1.map_pair_eq_compProd hG
  let g (r : Radial) : Rec × Radial := (rec' r, rst r)
  have hg : AEMeasurable g R := hG.1.prodMk hG.2.1
  have hgν : AEMeasurable (g ∘ Prod.fst) ν := hrec.prodMk hrst
  -- the two joint laws of the record and the restarted pair
  let as : Rec × DiskPair → (Rec × Radial) × DiskField := fun p => ((p.1, p.2.1), p.2.2)
  have has : Measurable as := (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have hlaw : ν.map (fun x => (g x.1, h x)) = ((R.map rec') ⊗ₘ κ).map as := by
    have hgh : AEMeasurable (fun x : DiskPair => (g x.1, h x)) ν := hgν.prodMk hh
    apply pair_ext
    intro A hA φ
    obtain ⟨J, hJm, hJt, hJ⟩ := hchar φ
    have hcm : Measurable fun x : (Rec × Radial) × DiskField => cis (x.2 φ) :=
      (measurable_cis_apply φ).comp measurable_snd
    rw [setIntegral_map (measurable_fst hA) hcm.aestronglyMeasurable hgh,
      setIntegral_map (measurable_fst hA) hcm.aestronglyMeasurable has.aemeasurable]
    let S' := hg.mk g ⁻¹' A
    have hS' : MeasurableSet S' := hg.measurable_mk hA
    have hSS : (g ⁻¹' A : Set Radial) =ᵐ[R] S' := by
      filter_upwards [hg.ae_eq_mk] with r hr
      change (g r ∈ A) = (hg.mk g r ∈ A)
      rw [hr]
    have hSS₁ : ∀ᵐ r ∂ν.map Prod.fst, (r ∈ g ⁻¹' A) = (r ∈ S') := hνR.symm ▸ hSS
    have hSν : ((fun x : DiskPair => (g x.1, h x)) ⁻¹' (Prod.fst ⁻¹' A)) =ᵐ[ν] Prod.fst ⁻¹' S' :=
      (ae_of_ae_map hfst hSS₁).mono fun x hx => hx
    have hΨ := measurable_cutChar q C φ hJm
    have hΨi (m : Measure (Rec × Radial)) [IsFiniteMeasure m] :
        Integrable (A.indicator (cutChar q C φ J)) m :=
      ((integrable_const (1 : ℝ)).mono' hΨ.aestronglyMeasurable
        (ae_of_all _ (norm_cutChar_le q C φ J))).indicator hA
    -- the rest has continuous paths and nonnegative terminal variance
    have hrestgood : ∀ᵐ r ∂R, rst r ∈ IGBlueprint.Lib.RadTransfer.Cont ∧ 0 ≤ termRead φ (rst r) := by
      have hE : MeasurableSet {p : Rec × Radial |
          p.2 ∈ IGBlueprint.Lib.RadTransfer.Cont ∧ 0 ≤ termRead φ p.2} :=
        (IGBlueprint.Lib.RadTransfer.measurableSet_cont.inter
          (measurableSet_le measurable_const (measurable_termRead φ))).preimage measurable_snd
      exact IGBlueprint.Lib.N1_1.ae_of_given hG hE
        (hgood.mono fun z hz => ae_cont_termRead hq hz.1 φ)
    have eL : ∫ x in (fun x : DiskPair => (g x.1, h x)) ⁻¹' (Prod.fst ⁻¹' A), cis (h x φ) ∂ν =
        ∫ z, ∫ r, A.indicator (cutChar q C φ J) (z, r) ∂κ₁ z ∂R.map rec' := by
      rw [setIntegral_congr_set hSν, hJ S' hS', ← setIntegral_congr_set hSS,
        ← Measure.integral_compProd (hΨi _), ← hjoint, integral_indicator hA,
        setIntegral_map hA hΨ.aestronglyMeasurable hg]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hrestgood] with r hr
      unfold cutChar
      rw [max_eq_left hr.2, termRead_eq hr.1.1]
      rfl
    have eR : ∫ p in as ⁻¹' (Prod.fst ⁻¹' A), cis ((as p).2 φ) ∂((R.map rec') ⊗ₘ κ) =
        ∫ z, ∫ r, A.indicator (cutChar q C φ J) (z, r) ∂κ₁ z ∂R.map rec' := by
      have hm : Measurable fun p : Rec × DiskPair => cis (p.2.2 φ) :=
        (measurable_cis_apply φ).comp measurable_snd.snd
      have hAs : MeasurableSet (as ⁻¹' (Prod.fst ⁻¹' A)) := has (measurable_fst hA)
      have hi : Integrable ((as ⁻¹' (Prod.fst ⁻¹' A)).indicator
          fun p : Rec × DiskPair => cis (p.2.2 φ)) ((R.map rec') ⊗ₘ κ) :=
        ((integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
          (ae_of_all _ fun p => (norm_cis _).le)).indicator hAs
      rw [← integral_indicator hAs]
      change ∫ p, (as ⁻¹' (Prod.fst ⁻¹' A)).indicator
        (fun p : Rec × DiskPair => cis (p.2.2 φ)) p ∂((R.map rec') ⊗ₘ κ) = _
      rw [Measure.integral_compProd hi]
      refine integral_congr_ae ?_
      filter_upwards [hgood, hκK, hκ₁K, hJt] with z hz hzK hz₁ hzJ
      rw [hzK, hz₁]
      let Az : Set Radial := Prod.mk z ⁻¹' A
      have hAz : MeasurableSet Az := measurable_prodMk_left hA
      obtain ⟨J₀, hJ₀, e₀⟩ := (hL _ hz.1 hz.2).2 φ
      have hJJ := tendstoInMeasure_ae_unique hJ₀.2 hzJ.2
      calc ∫ y, (as ⁻¹' (Prod.fst ⁻¹' A)).indicator
              (fun p : Rec × DiskPair => cis (p.2.2 φ)) (z, y) ∂L z.2.2
          = ∫ y in Prod.fst ⁻¹' Az, cis (y.2 φ) ∂L z.2.2 := by
            rw [← integral_indicator (measurable_fst hAz)]
            rfl
        _ = _ := e₀ Az hAz
        _ = ∫ r in Az, cutChar q C φ J (z, r) ∂radial q μ z.2.2 := by
            refine integral_congr_ae (ae_restrict_of_ae ?_)
            filter_upwards [hJJ, ae_cont_termRead (μ := μ) hq hz.1 φ] with r hr hc
            unfold cutChar
            rw [max_eq_left hc.2, termRead_eq hc.1.1, hr]
        _ = ∫ r, A.indicator (cutChar q C φ J) (z, r) ∂radial q μ z.2.2 := by
            rw [← integral_indicator hAz]
            rfl
    exact eL.trans eR.symm
  refine ⟨hrec, hrst.prodMk hh, ?_, ?_, fun A B hA hB => ?_⟩
  · exact hmaprec ▸ hKm
  · exact hmaprec ▸ hKp
  · have hmeas : MeasurableSet {p : (Rec × Radial) × DiskField | p.1.1 ∈ A ∧ (p.1.2, p.2) ∈ B} :=
      (measurable_fst.fst hA).inter ((measurable_fst.snd.prodMk measurable_snd) hB)
    have e := congrArg (fun m => m {p : (Rec × Radial) × DiskField | p.1.1 ∈ A ∧ (p.1.2, p.2) ∈ B}) hlaw
    beta_reduce at e
    have hgh : AEMeasurable (fun x : DiskPair => (g x.1, h x)) ν := hgν.prodMk hh
    rw [Measure.map_apply_of_aemeasurable hgh hmeas, Measure.map_apply has hmeas,
      show as ⁻¹' {p : (Rec × Radial) × DiskField | p.1.1 ∈ A ∧ (p.1.2, p.2) ∈ B} = A ×ˢ B from rfl,
      Measure.compProd_apply_prod hA hB] at e
    refine e.trans ?_
    have hKB : AEMeasurable (fun z => K z B) (ν.map (rec' ∘ Prod.fst)) :=
      (Measure.measurable_coe hB).comp_aemeasurable (hmaprec ▸ hKm)
    calc ∫⁻ z in A, κ z B ∂R.map rec' = ∫⁻ z in A, K z B ∂ν.map (rec' ∘ Prod.fst) := by
          rw [hmaprec]
          exact lintegral_congr_ae (ae_restrict_of_ae (hκK.mono fun z hz => by simp only [hz]))
      _ = ∫⁻ x in (rec' ∘ Prod.fst) ⁻¹' A, K ((rec' ∘ Prod.fst) x) B ∂ν := by
          have hKB' := hKB.restrict (s := A)
          rw [Measure.restrict_map_of_aemeasurable hrec hA] at hKB' ⊢
          exact lintegral_map' hKB' hrec.restrict

end IGBlueprint.Lib.N21_1Parts
