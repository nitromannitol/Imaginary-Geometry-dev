import IGBlueprint.Lib.PrintedP8eChart
import IGBlueprint.Lib.PrintedP8eMean
import IGBlueprint.Lib.N29_8FinOdd
import IGBlueprint.Lib.N22_1FinIdx

/-!
# The difference of the means at two stops is odd across the earlier line

Given the line stopped at `σ₁ ≤ σ`, the field less its mean is a free field off the line up to
`σ₁`, and given the line stopped at `σ` it is one off the line up to `σ`. The difference of the two
means is harmonic off the longer line, so it vanishes at the bank of a chart which is known from the
shorter line (node 29.8).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N42_1Announced
  IGBlueprint.Lib.N42_1ClosedRead IGBlueprint.Lib.N2_2Integrand InteractingSLE QuantumZipper

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Type} [MeasurableSpace S] {h : Ω → HField}

/-- The field less a mean known from `V` has the centred conditional law. -/
theorem centred_green {V : Ω → S} (hh : Measurable h) {M : Ω → HField} (hM : Measurable M)
    (hK : ∀ C : Set HField, MeasurableSet C → Known P (readSigma P V) (M ⁻¹' C))
    {D : Ω → Set ℂ} {A : Ω → Set ℂ} (hAD : ∀ᵐ ω ∂P, D ω = A ω)
    (hχ : ∀ φ : HTest, P[fun ω => cis (h ω φ) | readSigma P V] =ᵐ[P] fun ω =>
      charGaussian (M ω φ) (greenCov (D ω) φ φ)) :
    GreenGiven P (readSigma P V) (fun ω => h ω - M ω) (fun _ => 0) A := by
  have hle : readSigma P V ≤ mΩ := MeasurableSpace.generateFrom_le fun _ hA => hA.1
  refine ⟨aemeasurable_const, fun C _ => ?_, fun φ => ?_⟩
  · by_cases h0 : (0 : HField) ∈ C
    · exact ⟨univ, @MeasurableSet.univ Ω (readSigma P V), Eventually.of_forall fun _ => by
        simp [h0]⟩
    · exact ⟨∅, @MeasurableSet.empty Ω (readSigma P V), Eventually.of_forall fun _ => by
        simp [h0]⟩
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hm : Measurable fun g : HField => g φ := LQGMetric.measurable_distOn_apply φ
  have h1 : AEStronglyMeasurable[readSigma P V] (fun ω => M ω φ) P :=
    Lib.N22_1Fin.aesm_of_known (hm.comp hM).aemeasurable fun B hB => hK _ (hm hB)
  have h2 : AEStronglyMeasurable[readSigma P V] (fun ω => cis (-(M ω φ))) P :=
    hcis.comp_aestronglyMeasurable h1.neg
  have hi : ∀ g : Ω → ℝ, AEStronglyMeasurable g P → Integrable (fun ω => cis (g ω)) P :=
    fun g hg => Integrable.of_bound (C := 1) (hcis.comp_aestronglyMeasurable hg)
      (Eventually.of_forall fun ω => by simp [cis, Complex.norm_exp_ofReal_mul_I])
  have e : (fun ω => cis ((h ω - M ω) φ)) =
      (fun ω => cis (-(M ω φ))) * fun ω => cis (h ω φ) := by
    funext ω
    show cis (h ω φ - M ω φ) = cis (-(M ω φ)) * cis (h ω φ)
    rw [cis_sub, mul_comm]
  have h3 : Integrable (fun ω => cis (h ω φ)) P := hi _ (hm.comp hh).aestronglyMeasurable
  have h4 : Integrable ((fun ω => cis (-(M ω φ))) * fun ω => cis (h ω φ)) P := by
    rw [← e]
    exact hi _ ((hm.comp hh).sub (hm.comp hM)).aestronglyMeasurable
  have h5 := condExp_bilin_of_aestronglyMeasurable_left (μ := P) (m := readSigma P V)
    (ContinuousLinearMap.mul ℝ ℂ) h2 h4 h3
  show P[fun ω => cis ((h ω - M ω) φ) | readSigma P V] =ᵐ[P] _
  rw [e]
  refine h5.trans ?_
  filter_upwards [hχ φ, hAD] with ω h6 h7
  show cis (-(M ω φ)) * P[fun ω => cis (h ω φ) | readSigma P V] ω = charGaussian 0 _
  rw [h6, ← h7, mul_comm, ← charGaussian_sub, sub_self]

/-- Harmonic representatives of two means give one of the difference of the two fields. -/
theorem diff_rep (g₀ M M₁ : HField) {A A₁ : Set ℂ} (hA : IsOpen A) (hAA : A ⊆ A₁) {v v₁ : ℂ → ℝ}
    (hv : Harmonic A v) (hr : Represents M A v) (hv₁ : Harmonic A₁ v₁) (hr₁ : Represents M₁ A₁ v₁) :
    Harmonic A (fun z => v z - v₁ z) ∧
      Represents ((g₀ - M₁) - (g₀ - M)) A (fun z => v z - v₁ z) := by
  refine ⟨fun z hz => (hv z hz).sub (hv₁ z (hAA hz)), fun φ hφ => ?_⟩
  have hint : ∀ u : ℂ → ℝ, (∀ z ∈ A, InnerProductSpace.HarmonicAt u z) →
      Integrable fun z => u z * φ z := by
    intro u hu
    have hc : ContinuousOn u A := fun z hz => (hu z hz).1.continuousAt.continuousWithinAt
    have h3 : Continuous fun z => u z * φ z :=
      ContinuousOn.continuous_of_tsupport_subset (s := A)
        (hc.mul φ.contDiff.continuous.continuousOn) hA ((tsupport_mul_subset_right).trans hφ)
    exact h3.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have e : (fun z => (v z - v₁ z) * φ z) = fun z => v z * φ z - v₁ z * φ z :=
    funext fun z => by ring
  show (g₀ φ - M₁ φ) - (g₀ φ - M φ) = ∫ z, (v z - v₁ z) * φ z
  rw [e, integral_sub (hint v hv) (hint v₁ fun z hz => hv₁ z (hAA hz)), ← hr φ hφ,
    ← hr₁ φ (hφ.trans hAA)]
  ring

/-- **The difference of the means is odd at the bank of the line.** -/
theorem stopped_odd {S₁ : Type} [MeasurableSpace S₁] {w : Word} {X : Ω → Stage} {V : Ω → S}
    {V₁ : Ω → S₁} (hh : Measurable h)
    (hreg : ∀ᵐ ω ∂P, Reg w (X ω) ∧ 0 < (X ω).life)
    (hL : readSigma P V₁ ≤ readSigma P V)
    {σ σ₁ : Ω → ℝ≥0∞} {T : ℝ≥0} (h1T : ∀ ω, σ₁ ω ≤ T) (h1σ : ∀ ω, σ₁ ω ≤ σ ω)
    (hσ : ∀ ω, σ ω ≤ (X ω).life) (h1l : ∀ ω, σ₁ ω ≤ (X ω).life)
    {M M₁ : Ω → HField} (hM : Measurable M) (hM₁ : Measurable M₁)
    (hK : ∀ C : Set HField, MeasurableSet C → Known P (readSigma P V) (M ⁻¹' C))
    (hK₁ : ∀ C : Set HField, MeasurableSet C → Known P (readSigma P V₁) (M₁ ⁻¹' C))
    (hχ : ∀ φ : HTest, P[fun ω => cis (h ω φ) | readSigma P V] =ᵐ[P] fun ω =>
      charGaussian (M ω φ) (greenCov (stoppedDomain (X ω) (σ ω)) φ φ))
    (hχ₁ : ∀ φ : HTest, P[fun ω => cis (h ω φ) | readSigma P V₁] =ᵐ[P] fun ω =>
      charGaussian (M₁ ω φ) (greenCov (stoppedDomain (X ω) (σ₁ ω)) φ φ))
    (hH : ∀ᵐ ω ∂P, IsHarmonicDistOn (M ω) (stoppedDomain (X ω) (σ ω)))
    (hH₁ : ∀ᵐ ω ∂P, IsHarmonicDistOn (M₁ ω) (stoppedDomain (X ω) (σ₁ ω)))
    {Z : Ω → Stage} (hZ : Measurable Z) (hZo : observed Z ≤ readSigma P V₁)
    (hZc : ∀ ω, Continuous (Z ω).W)
    (hZa : ∀ᵐ ω ∂P, (Z ω).life = σ₁ ω ∧
      ∀ t : ℝ≥0, (Z ω).W t = (X ω).W (min (t : ℝ≥0∞) (σ₁ ω)).toNNReal)
    (p : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ ω ∂P, ∀ v v₁ : ℂ → ℝ, Harmonic (offLine (X ω) (σ ω)) v →
      Represents (M ω) (offLine (X ω) (σ ω)) v → Harmonic (offLine (X ω) (σ₁ ω)) v₁ →
      Represents (M₁ ω) (offLine (X ω) (σ₁ ω)) v₁ →
      ∀ f : ℂ → ℂ, (∀ z, 0 < z.im →
          f z = fwdMapInv (X ω).toDrive.realDriver (σ₁ ω).toNNReal (p + ρ * z)) →
        MapsTo f (halfDisk 1) (offLine (X ω) (σ ω)) →
        ∀ u ∈ Ioo (0 : ℝ) 1, oddAcross u ((fun z => v z - v₁ z) ∘ f) := by
  have hle : readSigma P V ≤ mΩ := MeasurableSpace.generateFrom_le fun _ hA => hA.1
  let A : Ω → Window := fun ω => ⟨offLine (X ω) (σ₁ ω), isOpen_offLine _ _⟩
  let B : Ω → Window := fun ω => ⟨offLine (X ω) (σ ω), isOpen_offLine _ _⟩
  let g : Ω → ℂ → ℂ := fun ω => lineChart (startRecord (Z ω)) p ρ
  have hgen : ∀ᵐ ω ∂P, (X ω).generated := hreg.mono fun ω h => h.1.gen
  have hD : ∀ᵐ ω ∂P, stoppedDomain (X ω) (σ ω) = offLine (X ω) (σ ω) :=
    hgen.mono fun ω h => stoppedDomain_eq_offLine h (hσ ω)
  have hD₁ : ∀ᵐ ω ∂P, stoppedDomain (X ω) (σ₁ ω) = offLine (X ω) (σ₁ ω) :=
    hgen.mono fun ω h => stoppedDomain_eq_offLine h (h1l ω)
  have hg : Measurable g := measurable_lineChart hZ hZc p hρ
  have hgL : Measurable[readSigma P V₁] g := by
    have h1 : Measurable[observed Z] g :=
      @measurable_lineChart Ω (observed Z) Z (comap_measurable Z) hZc p ρ hρ
    exact h1.mono hZo le_rfl
  have hge : ∀ᵐ ω ∂P, ∀ z : ℂ, 0 < z.im →
      g ω z = fwdMapInv (X ω).toDrive.realDriver (σ₁ ω).toNNReal (p + ρ * z) := by
    filter_upwards [hreg, hZa] with ω hr hz z hzim
    have htop : σ₁ ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (h1T ω)
    have e : ((σ₁ ω).toNNReal : ℝ≥0∞) = σ₁ ω := ENNReal.coe_toNNReal htop
    exact lineChart_eq (hZc ω) hr.1.fr.1 hr.1.zero (hz.1.trans e.symm)
      (fun s => by rw [hz.2 s, e]) p hρ hzim
  have H : Lib.N29_8Fin.Odd (readSigma P V₁) (readSigma P V) mΩ P (U := hWin)
      (fun ω => h ω - M₁ ω) (fun ω => h ω - M ω) A B g 1 := by
    refine ⟨hL, hle, ?_, centred_green hh hM₁ hK₁ hD₁ hχ₁, centred_green hh hM hK hD hχ, ?_,
      ⟨hg.aemeasurable, fun C hC => ⟨g ⁻¹' C, hgL hC, Eventually.of_forall fun _ => Iff.rfl⟩⟩, ?_⟩
    · refine Eventually.of_forall fun ω => ⟨?_, ?_⟩
      · exact offLine_anti (X ω) (h1σ ω) (ne_top_of_le_ne_top ENNReal.coe_ne_top (h1T ω))
      · exact sdiff_subset
    · filter_upwards [hH, hH₁, hD, hD₁] with ω h1 h2 e e₁
      rw [e] at h1
      rw [e₁] at h2
      obtain ⟨v, hv, hvr⟩ := h1
      obtain ⟨v₁, hv₁, hv₁r⟩ := h2
      have h3 := diff_rep (h ω) (M ω) (M₁ ω) (isOpen_offLine (X ω) (σ ω))
        (offLine_anti (X ω) (h1σ ω) (ne_top_of_le_ne_top ENNReal.coe_ne_top (h1T ω))) hv hvr
        hv₁ hv₁r
      exact ⟨_, h3.1, h3.2⟩
    · filter_upwards [hreg, hge] with ω hr he
      have htop : σ₁ ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (h1T ω)
      have e : ((σ₁ ω).toNNReal : ℝ≥0∞) = σ₁ ω := ENNReal.coe_toNNReal htop
      have h1 := bank_chart_line hr.1 hr.2 (t := (σ₁ ω).toNNReal) (e.le.trans (h1l ω)) hρ he
      rw [← offLine_coe hr.1, e] at h1
      exact h1
  filter_upwards [Lib.N29_8Fin.odd_of H, hge] with ω hodd he v v₁ hv hvr hv₁ hv₁r f hf hfm u hu
  have hfg : EqOn f (g ω) (halfDisk 1) := fun z hz => (hf z hz.1).trans (he z hz.1).symm
  have h2 := hodd (hfm.congr hfg) u hu
  have hsub : offLine (X ω) (σ ω) ⊆ offLine (X ω) (σ₁ ω) :=
    offLine_anti (X ω) (h1σ ω) (ne_top_of_le_ne_top ENNReal.coe_ne_top (h1T ω))
  have h3 := diff_rep (h ω) (M ω) (M₁ ω) (isOpen_offLine (X ω) (σ ω)) hsub hv hvr hv₁ hv₁r
  obtain ⟨o, o1, o2, o3⟩ := h2
  refine ⟨o, o1, fun z hz => (o2 hz).trans ?_, o3⟩
  have hz1 : z ∈ halfDisk 1 := ⟨hz.1, ball_subset_ball hu.2.le hz.2⟩
  show hvalue ((h ω - M₁ ω) - (h ω - M ω)) (g ω z) = v (f z) - v₁ (f z)
  rw [← hfg hz1]
  exact Lib.N26_2.hvalue_eq (U := hWin) (isOpen_offLine (X ω) (σ ω)) sdiff_subset h3.1 h3.2
    (hfm hz1)

end IGBlueprint.PrintedIV.Segment
