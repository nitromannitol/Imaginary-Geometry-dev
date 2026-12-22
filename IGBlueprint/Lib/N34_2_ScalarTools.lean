import IGBlueprint.Lib.N34_2_SelectedProjection
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.Lib.N21_1DiskLog
import IGBlueprint.Lib.RadialLog

/-! Helpers for card 16 of node 34.2: conditional expectations through a kernel
rectangle identity, the characteristic function of the disk field, and the
logarithms of the forward radial map in terms of those of its inverse. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric QuantumZipper LQGMetric
  SupercriticalConformalCovariance
open scoped NNReal ENNReal Topology

namespace IGBlueprint.Lib.N34_2

theorem rect_law {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) [IsFiniteMeasure μ] (ν : Measure α) [IsFiniteMeasure ν]
    (κ : Kernel α β) [IsMarkovKernel κ]
    (h : ∀ s t, MeasurableSet s → MeasurableSet t → μ (s ×ˢ t) = ∫⁻ x in s, κ x t ∂ν) :
    μ = ν ⊗ₘ κ :=
  Measure.ext_prod fun hs ht => by rw [h _ _ hs ht, Measure.compProd_apply_prod hs ht]

theorem rect_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) [IsFiniteMeasure ν] (κ : Kernel α β) [IsMarkovKernel κ]
    (F : α × β → ℂ) (hF : StronglyMeasurable F) (hF1 : ∀ z, ‖F z‖ ≤ 1)
    (s : Set α) (hs : MeasurableSet s) :
    ∫ x in s, (∫ b, F (x, b) ∂κ x) ∂ν = ∫ z in s ×ˢ univ, F z ∂(ν ⊗ₘ κ) := by
  have hi : Integrable F (ν ⊗ₘ κ) :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (Eventually.of_forall hF1)
  rw [Measure.setIntegral_compProd hs MeasurableSet.univ hi.integrableOn]
  simp

theorem rect_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (F : α × β → ℂ) (hF : StronglyMeasurable F) :
    StronglyMeasurable fun x => ∫ b, F (x, b) ∂κ x :=
  hF.integral_kernel_prod_right'

theorem rect_finite {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → β) : IsFiniteMeasure (μ.map f) := inferInstance

theorem rect_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (f : α → β) (hf : Measurable f) (F : β → ℂ) (hF : StronglyMeasurable F) (s : Set β)
    (hs : MeasurableSet s) : ∫ y in s, F y ∂μ.map f = ∫ x in f ⁻¹' s, F (f x) ∂μ :=
  setIntegral_map hs hF.aestronglyMeasurable hf.aemeasurable

theorem condExp_of_rect {Ω β : Type*} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [mβ : MeasurableSpace β] (hG : G ≤ mΩ) (Q : Measure Ω) [IsFiniteMeasure Q]
    (X : Ω → β) (hX : Measurable X) (κ : @Kernel Ω β G mβ) [IsMarkovKernel κ]
    (h : ∀ S, MeasurableSet[G] S → ∀ B, MeasurableSet B →
      Q (S ∩ X ⁻¹' B) = ∫⁻ x in S, κ x B ∂Q)
    (F : Ω × β → ℂ) (hF : StronglyMeasurable[G.prod mβ] F) (hF1 : ∀ z, ‖F z‖ ≤ 1) :
    Q[fun x => F (x, X x) | G] =ᵐ[Q] fun x => ∫ b, F (x, b) ∂κ x := by
  have hφ : @Measurable Ω (Ω × β) mΩ (G.prod mβ) fun x => (x, X x) := by
    have h1 : @Measurable Ω Ω mΩ G fun x => x := measurable_id'' hG
    exact h1.prodMk hX
  set ν : @Measure Ω G := Q.trim hG with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_trim hG
  have : IsFiniteMeasure (@Measure.map Ω (Ω × β) mΩ (G.prod mβ) (fun x => (x, X x)) Q) :=
    @rect_finite Ω (Ω × β) mΩ (G.prod mβ) Q _ _
  have hlaw : @Measure.map Ω (Ω × β) mΩ (G.prod mβ) (fun x => (x, X x)) Q
      = @Measure.compProd Ω β G mβ ν κ := by
    refine @rect_law Ω β G mβ _ this ν _ κ _ fun s t hs ht => ?_
    rw [@Measure.map_apply Ω (Ω × β) mΩ (G.prod mβ) Q _ hφ _
        (@MeasurableSet.prod Ω β G mβ s t hs ht)]
    have e : (fun x => (x, X x)) ⁻¹' (s ×ˢ t) = s ∩ X ⁻¹' t := rfl
    rw [e, h s hs t ht, hν, restrict_trim hG Q hs]
    exact (lintegral_trim hG (κ.measurable_coe ht)).symm
  have hFm : StronglyMeasurable fun x => F (x, X x) := hF.comp_measurable hφ
  have hFi : Integrable (fun x => F (x, X x)) Q :=
    Integrable.of_bound hFm.aestronglyMeasurable 1 (Eventually.of_forall fun x => hF1 _)
  have hrm : StronglyMeasurable[G] fun x => ∫ b, F (x, b) ∂κ x :=
    @rect_measurable Ω β G mβ κ _ F hF
  have hri : Integrable (fun x => ∫ b, F (x, b) ∂κ x) Q := by
    refine Integrable.of_bound (hrm.mono hG).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    have := norm_integral_le_of_norm_le_const (μ := κ x) (f := fun b => F (x, b)) (C := 1)
      (Eventually.of_forall fun b => hF1 _)
    simpa using this
  refine (ae_eq_condExp_of_forall_setIntegral_eq hG hFi (fun s _ _ => hri.integrableOn)
    (fun s hs _ => ?_) hrm.aestronglyMeasurable).symm
  have h1 : ∫ x in s, (∫ b, F (x, b) ∂κ x) ∂Q = ∫ x in s, (∫ b, F (x, b) ∂κ x) ∂ν :=
    setIntegral_trim hG hrm hs
  have hsu : MeasurableSet[G.prod mβ] (s ×ˢ (univ : Set β)) :=
    @MeasurableSet.prod Ω β G mβ s univ hs MeasurableSet.univ
  have h2 := @rect_integral Ω β G mβ ν _ κ _ F hF hF1 s hs
  rw [h1, h2, ← hlaw]
  rw [@rect_map Ω (Ω × β) mΩ (G.prod mβ) Q _ hφ F hF _ hsu]
  have e : (fun x => (x, X x)) ⁻¹' (s ×ˢ (univ : Set β)) = s := by
    ext x
    simp
  rw [e]

/-- The characteristic function of one pairing of the disk field. -/
theorem integral_cis_gffLaw {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points dWin))
    (χ : DiskTest) :
    ∫ h, cis (h χ) ∂gffLaw dWin m = charGaussian (∫ z, m z * χ z) (greenCov D χ χ) := by
  obtain ⟨hP, -, hX⟩ := IGBlueprint.Lib.N25_2.gff_gffLaw IGBlueprint.Lib.N21_1Pair.diskWin_admissible hm
  set P := gffLaw dWin m with hPdef
  set c := ∫ z, m z * χ z with hc0
  have hG : HasGaussianLaw (fun h : Fld dWin => h χ - c) P := hX.gaussian.hasGaussianLaw_eval χ
  have hmeas : AEMeasurable (fun h : Fld dWin => h χ - c) P := (hX.measurable χ).aemeasurable
  have hmap := hG.map_eq_gaussianReal
  have hc : ∫ h, (h χ - c) ∂P = 0 := hX.centered χ
  have hvar : Var[fun h => h χ - c; P] = greenCov D χ χ := by
    rw [← covariance_self hmeas]
    have h := hX.covariance_eq χ χ
    have e : (((dWin : TopologicalSpace.Opens ℂ)) : Set ℂ) = D := points_dWin
    rw [e] at h
    exact h
  have e1 : ∫ h, cis (h χ - c) ∂P = charFun (P.map fun h => h χ - c) 1 := by
    rw [charFun_apply_real, integral_map hmeas (by fun_prop)]
    simp [cis]
  have e2 : ∀ h : Fld dWin, cis (h χ) = cis (h χ - c) * cis c := by
    intro h
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [e2]
  rw [integral_mul_const, e1, hmap, charFun_gaussianReal, hc,
    Real.coe_toNNReal _ (variance_nonneg _ _)]
  simp only [hvar]
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The logarithms of the forward radial map are minus those of its inverse. -/
theorem forward_logs {W : Angle} {u : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (u:ℝ))) :
    ∀ z ∈ radialDomain W u,
      logRatio (radialDomain W u) (radialMap W u) u z
        = -logRatio D (radialInv W u) (-(u:ℝ)) (radialMap W u z) ∧
      logDeriv (radialDomain W u) (radialMap W u) u z
        = -logDeriv D (radialInv W u) (-(u:ℝ)) (radialMap W u z) := by
  set R := radialInv W u with hR
  set g := radialMap W u with hg
  set A := radialDomain W u with hA
  have hR0 : R 0 = 0 := radialInv_zero hW
  have hg0 : g 0 = 0 := RadGen.radialMap_zero hW
  have hbij : BijOn R D A := RadGen.bijOn_radialInv hW
  have hinv : InvOn g R D A := RadGen.invOn_radial hW
  have hDo : IsOpen D := RadGen.isOpen_D
  have h0D : (0:ℂ) ∈ D := mem_ball_self one_pos
  have hRd : DifferentiableOn ℂ R D := radialInv_differentiableOn hW
  have hdR : deriv R 0 = (Real.exp (-(u:ℝ)) : ℂ) := by
    rw [(radialInv_hasDerivAt_zero hW).deriv, Complex.ofReal_exp]
    push_cast
    ring_nf
  have hL := diskLogs hRd hbij.injOn hR0 hdR
  have hgm : MapsTo g A D := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := hbij.surjOn hz
    rwa [hinv.1 hy]
  have hgD : ∀ z ∈ A, HasDerivAt g (deriv R (g z))⁻¹ z := fun z hz =>
    IGBlueprint.Lib.N21_1Pair.radialMap_deriv_inverse hW hz
  have hgd : DifferentiableOn ℂ g A := fun z hz =>
    (hgD z hz).differentiableAt.differentiableWithinAt
  have hAo : IsOpen A := RadGen.isOpen_radialDomain hW
  -- uniqueness on the domain of a holomorphic logarithm
  have huniq : ∀ l k : ℂ → ℂ, DifferentiableOn ℂ l A → DifferentiableOn ℂ k A →
      (∀ z ∈ A, Complex.exp (l z) = Complex.exp (k z)) → l 0 = k 0 → ∀ z ∈ A, l z = k z := by
    intro l k hl hk he h0 z hz
    have h := eqOn_of_exp_eq (l1 := l ∘ R) (l2 := k ∘ R) (hl.comp hRd hbij.mapsTo)
      (hk.comp hRd hbij.mapsTo) (fun y hy => he _ (hbij.mapsTo hy))
      (by simp only [Function.comp_apply, hR0, h0])
    have := h (hgm hz)
    simpa only [Function.comp_apply, hinv.2 hz] using this
  have logAt_eq : ∀ (f k : ℂ → ℂ), DifferentiableOn ℂ k A → k 0 = (u:ℂ) →
      (∀ z ∈ A, Complex.exp (k z) = f z) → ∀ z ∈ A, logAt A f 0 u z = k z := by
    intro f k hk hk0 hke
    have hs : DifferentiableOn ℂ (logAt A f 0 u) A ∧ logAt A f 0 u 0 = (u:ℂ) ∧
        ∀ z ∈ A, Complex.exp (logAt A f 0 u z) = f z :=
      Classical.epsilon_spec (p := fun l : ℂ → ℂ => DifferentiableOn ℂ l A ∧ l 0 = (u:ℂ) ∧
        ∀ x ∈ A, Complex.exp (l x) = f x) ⟨k, hk, hk0, hke⟩
    exact huniq _ _ hs.1 hk (fun z hz => by rw [hs.2.2 z hz, hke z hz]) (by rw [hs.2.1, hk0])
  intro z hz
  constructor
  · refine logAt_eq _ (fun y => -logRatio D R (-(u:ℝ)) (g y))
      ((hL.ratio_diff.comp hgd hgm).neg) ?_ ?_ z hz
    · simp only [hg0, hL.ratio_zero]
      push_cast
      ring
    · intro y hy
      rw [Complex.exp_neg, hL.ratio_exp _ (hgm hy)]
      by_cases h0 : y = 0
      · subst h0
        rw [if_pos hg0, if_pos rfl, hg, RadGen.deriv_radialMap_zero hW, hdR,
          ← Complex.ofReal_inv, ← Real.exp_neg, neg_neg]
      · have hgy : g y ≠ 0 := fun h => h0 (by
          have := hinv.2 hy
          rw [h, hR0] at this
          exact this.symm)
        rw [if_neg hgy, if_neg h0, hinv.2 hy, inv_div]
  · refine logAt_eq _ (fun y => -logDeriv D R (-(u:ℝ)) (g y))
      ((hL.deriv_diff.comp hgd hgm).neg) ?_ ?_ z hz
    · simp only [hg0, hL.deriv_zero]
      push_cast
      ring
    · intro y hy
      rw [Complex.exp_neg, hL.deriv_exp _ (hgm hy)]
      exact (hgD y hy).deriv.symm

end IGBlueprint.Lib.N34_2
