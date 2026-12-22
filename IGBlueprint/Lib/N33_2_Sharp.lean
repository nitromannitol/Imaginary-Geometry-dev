import IGBlueprint.S33VisitsData
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N33_2_StoppedBound
import IGBlueprint.Lib.N30_2KnownMean

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 24: the lower bound forces the character at the stop. -/

namespace IGBlueprint.Lib.N33_2

theorem Sharp {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (U : Window) (P : Measure Ω) [IsProbabilityMeasure P] (e : Visits Ω Y) (he : e.valid U P)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F) (S : Ω → ℝ≥0∞)
    (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) (m : ℂ → ℝ) (h : Ω → Fld U) (hh : GFF P h m) (ht : e.tested P h m) (hu : Greenian U) (hr : Recorded P hs.measurableSpace (e.atTime S)) (hk : ∀ j, ∃ g : ℝ≥0 × Y → Y, Measurable g ∧ ∀ᵐ x ∂P, ∀ t : ℝ≥0, e.cursor j x ≤ (t:ℝ≥0∞) →
      g (t,e.record t x) = e.record (e.cursor j x).toNNReal x) (hv : ∀ j, let T := e.cursor j
      let Q := P.restrict {x | T x < e.T x}
      let G := readSigma Q (e.raw T)
      ∀ φ : Test U, ∃ f : Ω → ℝ, Measurable[G] f ∧ ∀ᵐ x ∂Q,
        tsupport φ ⊆ points (e.atTime T x) →
        condExp G Q (fun y => cis (h y φ)) x = charGaussian (f x) (greenCov (points (e.atTime T x)) φ φ)) (M : Ω → Fld U)
    (hmk : SplitMean (.proper U m) P (hs.measurableSpace ⊔ readSigma P M) h (e.atTime S) M) (φ : Test U) :
    ∀ᵐ x ∂P, tsupport φ ⊆ points (e.atTime S x) →
      condExp hs.measurableSpace P (fun y => cis (h y φ)) x = charGaussian (M x φ) (greenCov (points (e.atTime S x)) φ φ) := by
  letI : MeasurableSpace Ω := mΩ
  set Yc : Ω → ℂ := fun y => cis (h y φ) with hYc
  have hYm : Measurable Yc :=
    continuous_cis.measurable.comp ((N25_2.measurable_eval φ).comp hh.2.1)
  have hYn : ∀ x, ‖Yc x‖ = 1 := fun x => norm_cis _
  have hYi : Integrable Yc P :=
    Integrable.of_bound hYm.aestronglyMeasurable 1 (.of_forall fun x => (hYn x).le)
  obtain ⟨G, hGdef⟩ : ∃ G : MeasurableSpace Ω, G = hs.measurableSpace := ⟨_, rfl⟩
  letI : MeasurableSpace Ω := mΩ
  have hG : (G : MeasurableSpace Ω) ≤ mΩ := by
    rw [show (G : MeasurableSpace Ω) = _ from hGdef]; exact hs.measurableSpace_le
  obtain ⟨B, hBdef⟩ : ∃ B : MeasurableSpace Ω,
      B = hs.measurableSpace ⊔ (letI := mΩ; readSigma P M) := ⟨_, rfl⟩
  letI : MeasurableSpace Ω := mΩ
  have hB : (B : MeasurableSpace Ω) ≤ mΩ := by
    rw [show (B : MeasurableSpace Ω) = _ from hBdef]
    exact sup_le hs.measurableSpace_le (MeasurableSpace.generateFrom_le fun _ hA => hA.1)
  have hGB : (G : MeasurableSpace Ω) ≤ B := by
    rw [show (G : MeasurableSpace Ω) = _ from hGdef, show (B : MeasurableSpace Ω) = _ from hBdef]
    exact le_sup_left
  set Z : Ω → ℂ := P[Yc|B] with hZ
  set X : Ω → ℂ := P[Yc|G] with hX
  -- the character given the past and the mean
  obtain ⟨-, hMm, hMrec, -, -, -, hchar⟩ := hmk
  rw [← show (B : MeasurableSpace Ω) = _ from hBdef] at hMrec hchar
  obtain ⟨M', hM'm, hMM'⟩ : ∃ M' : Ω → ℝ, Measurable[B] M' ∧
      ∀ᵐ x ∂P, M' x = M x φ := by
    have h1 : AEMeasurable (fun x => M x φ) P :=
      (N25_2.measurable_eval φ).comp_aemeasurable hMm
    have hK : ∀ s : Set ℝ, MeasurableSet s →
        Known P B ((h1.mk _) ⁻¹' s) := by
      intro s hs'
      have h2 := hMrec.2 _ (N25_2.measurable_eval φ hs')
      refine known_ae h2 (h1.ae_eq_mk.mono fun x hx => ?_)
      change h1.mk _ x ∈ s ↔ M x φ ∈ s
      rw [← hx]
    obtain ⟨M', hM'm, hM'e⟩ := N30_2KnownMean.exists_measurable_of_known_cuts (P := P) (G := B)
      (M := h1.mk _) (fun q => hK (Iio (q : ℝ)) measurableSet_Iio)
    exact ⟨M', hM'm, (hM'e.symm.trans h1.ae_eq_mk.symm)⟩
  have hZc : ∀ᵐ x ∂P, Z x = charGaussian (M x φ) (greenCov (points (e.atTime S x)) φ φ) := by
    have h1 : P[fun x => cis ((h x - M x) φ)|B]
        =ᵐ[P] fun x => charGaussian 0 (greenCov (points (e.atTime S x)) φ φ) := hchar φ
    set Y' : Ω → ℂ := fun x => cis ((h x - M x) φ) with hY'
    have hY'eq : ∀ x, Yc x = cis (M x φ) * Y' x := by
      intro x
      change cis (h x φ) = cis (M x φ) * cis (h x φ - M x φ)
      unfold cis
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    set c : Ω → ℂ := fun x => cis (M' x) with hc
    have hcm : StronglyMeasurable[B] c :=
      (continuous_cis.measurable.comp hM'm).stronglyMeasurable
    have hY'm : AEStronglyMeasurable Y' P := by
      have h2 : AEMeasurable (fun x => h x φ - M x φ) P :=
        ((N25_2.measurable_eval φ).comp hh.2.1).aemeasurable.sub
          ((N25_2.measurable_eval φ).comp_aemeasurable hMm)
      exact (continuous_cis.measurable.comp_aemeasurable h2).aestronglyMeasurable
    have hY'i : Integrable Y' P :=
      Integrable.of_bound hY'm 1 (.of_forall fun x => (norm_cis _).le)
    have hYc' : Yc =ᵐ[P] fun x => c x * Y' x := hMM'.mono fun x hx => by
      rw [hY'eq x, hc]
      simp only [hx]
    have hcY : Integrable (fun x => c x * Y' x) P := hYi.congr hYc'
    have h2 : P[fun x => c x * Y' x|B] =ᵐ[P] fun x => c x * (P[Y'|B]) x :=
      condExp_bilin_of_stronglyMeasurable_left (μ := P) (B := ContinuousLinearMap.mul ℝ ℂ)
        hcm hcY hY'i
    have h3 : Z =ᵐ[P] P[fun x => c x * Y' x|B] := condExp_congr_ae hYc'
    filter_upwards [h3, h2, h1, hMM'] with x a1 a2 a3 a4
    rw [a1, a2, a3, charGaussian_eq_cis_mul (M x φ), hc]
    simp only [a4]
  have hZn : ∀ᵐ x ∂P, ‖Z x‖ ^ 2 = Real.exp (-greenCov (points (e.atTime S x)) φ φ) := by
    refine hZc.mono fun x hx => ?_
    rw [hx]
    unfold charGaussian
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1
    simp
    ring
  -- a measurable version of the support event
  have hCv : ∃ E : Set Ω, MeasurableSet[G] E ∧
      ∀ᵐ x ∂P, x ∈ {x | tsupport φ ⊆ points (e.atTime S x)} ↔ x ∈ E := by
    rw [show (G : MeasurableSpace Ω) = _ from hGdef]
    exact hr.2 _ (CompactWindow (tsupport φ) φ.hasCompactSupport)
  obtain ⟨E, hE, hCE⟩ := hCv
  have hEm : MeasurableSet E := hG _ hE
  have hCE' : {x | tsupport φ ⊆ points (e.atTime S x)} =ᵐ[P] E := eventuallyEq_set.2 hCE
  have hb : ∀ M₀ : MeasurableSpace Ω, ∀ᵐ x ∂P, ‖(P[Yc|M₀]) x‖ ≤ 1 := fun M₀ =>
    ae_bdd_norm_condExp_of_ae_bdd_norm (m := M₀) (.of_forall fun x => (hYn x).le)
  have hZb : ∀ᵐ x ∂P, ‖Z x‖ ≤ 1 := hb B
  have hXb : ∀ᵐ x ∂P, ‖X x‖ ≤ 1 := hb G
  have hZm : AEStronglyMeasurable Z P := (stronglyMeasurable_condExp.mono hB).aestronglyMeasurable
  have hXG : StronglyMeasurable[G] X := stronglyMeasurable_condExp
  have hXm : AEStronglyMeasurable X P := (hXG.mono hG).aestronglyMeasurable
  have hZi : Integrable Z P := integrable_condExp
  have hXZ : X =ᵐ[P] P[Z|G] := (condExp_condExp_of_le hGB hB).symm
  -- orthogonality
  set c : Ω → ℂ := E.indicator (fun x => (starRingEnd ℂ) (X x)) with hc
  have hcG : StronglyMeasurable[G] c :=
    (Complex.continuous_conj.comp_stronglyMeasurable hXG).indicator hE
  have hcm : AEStronglyMeasurable c P := (hcG.mono hG).aestronglyMeasurable
  have hcb : ∀ᵐ x ∂P, ‖c x‖ ≤ 1 := hXb.mono fun x hx => by
    refine (norm_indicator_le_norm_self _ _).trans ?_
    simpa only [RCLike.norm_conj] using hx
  have hbd : ∀ F₁ F₂ : Ω → ℂ, AEStronglyMeasurable F₁ P → AEStronglyMeasurable F₂ P →
      (∀ᵐ x ∂P, ‖F₁ x‖ ≤ 1) → (∀ᵐ x ∂P, ‖F₂ x‖ ≤ 1) → Integrable (fun x => F₁ x * F₂ x) P := by
    intro F₁ F₂ a b a' b'
    refine Integrable.of_bound (a.mul b) 1 ?_
    filter_upwards [a', b'] with x h1 h2
    rw [norm_mul]
    exact mul_le_one₀ h1 (norm_nonneg _) h2
  have hcZ : Integrable (fun x => c x * Z x) P := hbd c Z hcm hZm hcb hZb
  have hpair : (∫ x, c x * Z x ∂P) = ∫ x, c x * X x ∂P := by
    have h1 : P[fun x => c x * Z x|G] =ᵐ[P] fun x => c x * (P[Z|G]) x :=
      condExp_bilin_of_stronglyMeasurable_left (μ := P) (B := ContinuousLinearMap.mul ℝ ℂ)
        hcG hcZ hZi
    rw [← integral_condExp hG (μ := P) (f := fun x => c x * Z x), integral_congr_ae h1]
    exact integral_congr_ae (hXZ.mono fun x hx => by simp only [hx])
  have hsq : ∀ F₁ : Ω → ℂ, AEStronglyMeasurable F₁ P → (∀ᵐ x ∂P, ‖F₁ x‖ ≤ 1) →
      Integrable (fun x => ‖F₁ x‖ ^ 2) P := by
    intro F₁ a a'
    refine Integrable.of_bound (a.norm.pow 2) 1 (a'.mono fun x hx => ?_)
    change ‖‖F₁ x‖ ^ 2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) hx
  have hZ2 := hsq Z hZm hZb
  have hX2 := hsq X hXm hXb
  have hcX : (∫ x, c x * X x ∂P) = ((∫ x in E, ‖X x‖ ^ 2 ∂P : ℝ) : ℂ) := by
    rw [← integral_indicator hEm, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change c x * X x = ((E.indicator (fun y => ‖X y‖ ^ 2) x : ℝ) : ℂ)
    by_cases hx : x ∈ E
    · rw [hc, indicator_of_mem hx, indicator_of_mem hx, Complex.conj_mul']
      push_cast
      ring
    · rw [hc, indicator_of_notMem hx, indicator_of_notMem hx, zero_mul, Complex.ofReal_zero]
  have hre : (∫ x, (c x * Z x).re ∂P) = ∫ x in E, ‖X x‖ ^ 2 ∂P := by
    have h1 := integral_re hcZ
    simp only [RCLike.re_to_complex] at h1
    rw [h1, hpair, hcX, Complex.ofReal_re]
  have hdiff : (∫ x in E, ‖Z x - X x‖ ^ 2 ∂P)
      = (∫ x in E, ‖Z x‖ ^ 2 ∂P) - ∫ x in E, ‖X x‖ ^ 2 ∂P := by
    have h1 : (∫ x in E, ‖Z x - X x‖ ^ 2 ∂P)
        = ∫ x in E, (‖Z x‖ ^ 2 + ‖X x‖ ^ 2) - 2 * (c x * Z x).re ∂P := by
      refine setIntegral_congr_fun hEm fun x hx => ?_
      rw [hc, indicator_of_mem hx]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have h2 : (∫ x in E, (c x * Z x).re ∂P) = ∫ x, (c x * Z x).re ∂P := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      rw [hc, indicator_of_notMem hx, zero_mul, Complex.zero_re]
    have h3 : Integrable (fun x => (c x * Z x).re) P := hcZ.re
    have h4 : Integrable (fun x => ‖Z x‖ ^ 2 + ‖X x‖ ^ 2) P := hZ2.add hX2
    rw [h1, integral_sub h4.integrableOn (h3.const_mul 2).integrableOn,
      integral_add hZ2.integrableOn hX2.integrableOn, integral_const_mul, h2, hre]
    ring
  have hle : (∫ x in E, ‖Z x‖ ^ 2 ∂P) ≤ ∫ x in E, ‖X x‖ ^ 2 ∂P := by
    have h1 := StoppedBound U P e he F hf S hs hl m h hh ht hu hr hk hv φ
    rw [← show (G : MeasurableSpace Ω) = _ from hGdef] at h1
    rw [setIntegral_congr_set hCE', setIntegral_congr_set hCE'] at h1
    refine le_trans (le_of_eq ?_) h1
    exact setIntegral_congr_ae hEm (hZn.mono fun x hx _ => hx)
  have hzero : (∫ x in E, ‖Z x - X x‖ ^ 2 ∂P) = 0 :=
    le_antisymm (by rw [hdiff]; linarith) (integral_nonneg fun x => sq_nonneg _)
  have hZX : Integrable (fun x => ‖Z x - X x‖ ^ 2) P := by
    refine Integrable.of_bound ((hZm.sub hXm).norm.pow 2) 4 ?_
    filter_upwards [hZb, hXb] with x h1 h2
    change ‖‖Z x - X x‖ ^ 2‖ ≤ 4
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have := (norm_sub_le (Z x) (X x)).trans (add_le_add h1 h2)
    nlinarith [norm_nonneg (Z x - X x)]
  have h0 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hZX.integrableOn).1 hzero
  have h0' := (ae_restrict_iff' hEm).1 h0
  rw [← show (G : MeasurableSpace Ω) = _ from hGdef]
  change ∀ᵐ x ∂P, tsupport φ ⊆ points (e.atTime S x) →
    X x = charGaussian (M x φ) (greenCov (points (e.atTime S x)) φ φ)
  filter_upwards [h0', hCE, hZc] with x h1 h2 h3 hx
  have h4 := h1 (h2.1 hx)
  have h5 : Z x - X x = 0 := by simpa using h4
  rw [← h3]
  exact (sub_eq_zero.1 h5).symm

end IGBlueprint.Lib.N33_2
