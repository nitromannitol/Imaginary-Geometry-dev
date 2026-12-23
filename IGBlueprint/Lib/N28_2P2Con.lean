import IGBlueprint.Lib.N27_4FinLaw

/-!
# Node 28.2, piece P2: the field at the first contact is independent of the past

`contact_indep`: on the event that the two lines meet, the field in the chart at the first contact is independent of
the retained past (the two paths up to the first contact), because its conditional law is the law of a field with
constant data on both sides of the root.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N28_2P2

open InteractingSLE InteractingSLE.Restart LQGMetric IGBlueprint IGBlueprint.Lib.N27_4Fin

/-- The mean of a sorted word depends on its heights off a finite set only. -/
theorem mean_of_fn {c c' : BoundaryWord} (hc : c.IsSorted) (hc' : c'.IsSorted) {E : Finset ℝ}
    (h : ∀ y ∉ E, c.fn y = c'.fn y) : EqOn c.mean c'.mean QuantumZipper.H := by
  classical
  let J : Finset ℝ := c.jumps ∪ c'.jumps ∪ E
  have hJ : IsPiecewiseConstantBoundaryData c.fn J := fun y hy =>
    c.isPiecewiseConstantBoundaryData y fun h1 => hy (by simp [J, h1])
  obtain ⟨u, -, hu⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hJ
  have h1 := c.isBoundedHarmonicExtension_mean hc
  have h2 := c'.isBoundedHarmonicExtension_mean hc'
  have e1 : EqOn c.mean u QuantumZipper.H := hu _ ⟨h1.1, h1.2.1, fun x hx => h1.2.2 x fun h3 => hx (by
    have : x ∈ c.jumps := h3
    simp [J, this])⟩
  have e2 : EqOn c'.mean u QuantumZipper.H := hu _ ⟨h2.1, h2.2.1, fun x hx => by
    have h3 : x ∉ c'.jumps ∧ x ∉ E := by
      constructor <;> intro h4 <;> exact hx (by simp [J, h4])
    rw [h x h3.2]
    exact h2.2.2 x fun h4 => h3.1 h4⟩
  exact e1.trans e2.symm

theorem gauss_of_fn {c c' : BoundaryWord} (hc : c.IsSorted) (hc' : c'.IsSorted) {E : Finset ℝ}
    (h : ∀ y ∉ E, c.fn y = c'.fn y) (φ : TestOn upperHalfPlaneOpens) : gaussCF c φ = gaussCF c' φ := by
  unfold gaussCF
  rw [BoundaryWord.integral_mul_eq_of_eqOn (mean_of_fn hc hc' h) φ]

/-- Constant characters given a σ-algebra, on one of its events, give independence there. -/
theorem prod_of_char {Ω : Type} {𝒢 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ) {M : Set Ω} (hM : MeasurableSet[𝒢] M)
    {X : Ω → DistOn upperHalfPlaneOpens} (hX : Measurable X) {c₀ : BoundaryWord}
    (hG : ∀ φ : TestOn upperHalfPlaneOpens, ∀ᵐ ω ∂P, ω ∈ M →
      P[fun ω' => Complex.exp (Complex.I * (X ω' φ : ℂ)) | 𝒢] ω = gaussCF c₀ φ)
    {Y : Type} [MeasurableSpace Y] {y : Ω → Y} (hy : Measurable[𝒢] y) :
    (P.restrict M).map (fun ω => (y ω, X ω)) = ((P.restrict M).map y).prod c₀.gffLaw := by
  have hy' : Measurable y := hy.mono h𝒢 le_rfl
  have hMm : MeasurableSet M := h𝒢 _ hM
  have key : ∀ A : Set Ω, MeasurableSet[𝒢] A → A ⊆ M → (P.restrict A).map X = P A • c₀.gffLaw := by
    intro A hA hAM
    have : IsFiniteMeasure (P A • c₀.gffLaw) := ⟨by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
    refine ext_of_integral_cexp_ratComb fun k => ?_
    set φ := ratComb upperHalfPlaneOpens k
    have hm : Measurable fun g : DistOn upperHalfPlaneOpens => Complex.exp (Complex.I * (g φ : ℂ)) :=
      GFF.measurable_exp_I_mul (measurable_distOn_apply φ)
    have hi : Integrable (fun ω => Complex.exp (Complex.I * (X ω φ : ℂ))) P :=
      Integrable.of_bound (hm.comp hX).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => (Complex.norm_exp_I_mul_ofReal _).le)
    rw [integral_map hX.aemeasurable hm.aestronglyMeasurable, integral_smul_measure, ← gaussCF_eq_integral,
      ← setIntegral_condExp h𝒢 hi hA, setIntegral_congr_ae (g := fun _ => gaussCF c₀ φ) (h𝒢 _ hA) ?_]
    · rw [setIntegral_const]; rfl
    · filter_upwards [hG φ] with ω h1 h2 using h1 (hAM h2)
  refine (Measure.prod_eq fun S T hS hT => ?_).symm
  have h1 := key (y ⁻¹' S ∩ M) ((hy hS).inter hM) inter_subset_right
  have h2 := congrArg (fun μ => μ T) h1
  simp only [Measure.map_apply hX hT, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hX hT)] at h2
  rw [Measure.map_apply (hy'.prodMk hX) (hS.prod hT), Measure.map_apply hy' hS,
    Measure.restrict_apply ((hy'.prodMk hX) (hS.prod hT)), Measure.restrict_apply (hy' hS), ← h2]
  congr 1
  ext ω
  simp only [mem_inter_iff, mem_preimage, mem_prod]
  tauto

variable {κ : ℝ} {b : ℝ → ℝ} {jumps : Finset ℝ} {x₁ x₂ θ₁ θ₂ : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistOn upperHalfPlaneOpens} {η₁ η₂ : Ω → ℝ≥0 → ℂ}
  {ζ₁ ζ₂ : Ω → ℝ≥0∞}

/-- **The characters of the field at the first contact, given the past, are constant.** -/
theorem contact_char (hκ : 0 < κ) (hκ4 : κ < 4) (hb : IsPiecewiseConstantBoundaryData b jumps) (hx : x₂ < x₁)
    (hθ : θ₁ < θ₂ + Real.pi) (hl : ∀ y < x₂, b y = -sleLambda κ - θ₂ * QuantumZipper.chiC κ)
    (hr : ∀ y > x₁, b y = sleLambda κ - θ₁ * QuantumZipper.chiC κ) (hh : IsGFFWithBoundaryData P h b jumps)
    (hη₁ : IsFlowLine κ b jumps x₁ θ₁ P h η₁ ζ₁) (hη₂ : IsFlowLine κ b jumps x₂ θ₂ P h η₂ ζ₂)
    {d : PairData Ω} (hd : d.IsMeasGood) (hζ₁ : d.ζ₁ = ζ₁) (hζ₂ : d.ζ₂ = ζ₂)
    (hae : ∀ᵐ ω ∂P, ω ∈ d.G ∧ (∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ ω → d.η₁ ω s = η₁ ω s) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ₂ ω → d.η₂ ω t = η₂ ω t) :
    ∃ c₀ : BoundaryWord, ∀ φ : TestOn upperHalfPlaneOpens, ∀ᵐ ω ∂P, ω ∈ meetSet d →
      P[fun ω' => Complex.exp (Complex.I * (hd.chartField κ h ω' φ : ℂ)) | retSigma d P] ω = gaussCF c₀ φ := by
  classical
  obtain ⟨γ₁, γ₂, U₁, U₂, m₁, m₂, mU₁, mU₂, -, -, hcanon, -⟩ :=
    exists_canonClock Theorem15.aux25Statement lemma77 hκ hκ4 hb hx hθ hh hη₁ hη₂ hd hζ₁ hζ₂ hae
  obtain ⟨u₀, hu₀, -⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hb
  obtain ⟨β, E, mE, Y, K, hβ, hsort, hmean, -, -, -, -⟩ :=
    wordKernel κ hκ hκ4 b jumps hb x₁ x₂ θ₁ θ₂ hx hθ P h hh η₁ η₂ ζ₁ ζ₂ hη₁ hη₂ d hd hζ₁ hζ₂ hae _ rfl
      γ₁ γ₂ U₁ U₂ m₁ m₂ mU₁ mU₂ hcanon u₀ hu₀
  have hfn := ae_fn_twoSided hκ hκ4 hb hx hθ hh hη₁ hη₂ hl hr hd hζ₁ hζ₂ hae hu₀ hsort hmean
  obtain ⟨c₀, hc₀, hJ, hf⟩ := BoundaryWord.exists_fn_eq_strictMonoOn
    (twoSided_valid (-sleLambda κ - θ₂ * QuantumZipper.chiC κ) (sleLambda κ - θ₁ * QuantumZipper.chiC κ))
  have hs₀ : c₀.IsSorted := fun i j hij hj => by
    rcases hij.eq_or_lt with h1 | h1
    · rw [h1]
    · exact (hc₀ (show i ∈ Iio c₀.1 from h1.trans hj) hj h1).le
  refine ⟨c₀, fun φ => ?_⟩
  filter_upwards [hfn, hsort, ae_condExp_cexp_chartField_eq_gaussCF_meetSet lemma75 lemma77 aux56 hκ hκ4 hb hx hθ hh
    hη₁ hη₂ hd hζ₁ hζ₂ hae hu₀ hβ hmean φ] with ω h1 h2 h3 h4
  obtain ⟨F, hF⟩ := h1 h4
  rw [h3 h4]
  refine gauss_of_fn (h2 h4) hs₀ (E := F ∪ {0}) (fun y hy => ?_) φ
  have h5 : y ∉ F ∧ y ∉ ({0} : Finset ℝ) := by
    constructor <;> intro h6 <;> exact hy (by simp_all)
  rw [hF y h5.1, hf y h5.2]

/-- **The field at the first contact is independent of the past.** -/
theorem contact_indep (hκ : 0 < κ) (hκ4 : κ < 4) (hb : IsPiecewiseConstantBoundaryData b jumps) (hx : x₂ < x₁)
    (hθ : θ₁ < θ₂ + Real.pi) (hl : ∀ y < x₂, b y = -sleLambda κ - θ₂ * QuantumZipper.chiC κ)
    (hr : ∀ y > x₁, b y = sleLambda κ - θ₁ * QuantumZipper.chiC κ) (hh : IsGFFWithBoundaryData P h b jumps)
    (hη₁ : IsFlowLine κ b jumps x₁ θ₁ P h η₁ ζ₁) (hη₂ : IsFlowLine κ b jumps x₂ θ₂ P h η₂ ζ₂)
    {d : PairData Ω} (hd : d.IsMeasGood) (hζ₁ : d.ζ₁ = ζ₁) (hζ₂ : d.ζ₂ = ζ₂)
    (hae : ∀ᵐ ω ∂P, ω ∈ d.G ∧ (∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ ω → d.η₁ ω s = η₁ ω s) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ₂ ω → d.η₂ ω t = η₂ ω t) :
    ∃ ν : Measure HField, IsProbabilityMeasure ν ∧ ∀ (Y : Type) [MeasurableSpace Y] (y : Ω → Y),
      Measurable[retSigma d P] y → (P.restrict (meetSet d)).map (fun ω => (y ω, hd.chartField κ h ω)) =
        ((P.restrict (meetSet d)).map y).prod ν := by
  obtain ⟨c₀, hc⟩ := contact_char hκ hκ4 hb hx hθ hl hr hh hη₁ hη₂ hd hζ₁ hζ₂ hae
  exact ⟨c₀.gffLaw, inferInstance, fun Y _ y hy =>
    prod_of_char (retSigma_le P) (hd.measurableSet_meetSet P) (hd.measurable_chartField κ hh.1) hc hy⟩

end IGBlueprint.Lib.N28_2P2
