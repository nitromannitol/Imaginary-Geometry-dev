import IGBlueprint.Lib.N22_1FinPost
import IGBlueprint.Lib.N22_1FinRsQ

/-!
# Node 27.1: the local kernel of an exit ray is the plane kernel

In the glued law `glue ν P s₁ s₂` (first coordinate from `ν`, second from `P`, equal readings) the
conditional law of any reading `f` of the first coordinate given the WHOLE second coordinate is the
`ν`-conditional law of `f` given `s₁`, evaluated at `s₂` (`glue_given`). For the pasted law of node
22.1 this says: given the whole proper field, the plane ray of the pasted pair is drawn from the
plane kernel at the local reading of that field (`paste_given`). The kernel does not depend on the
proper domain or on its mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin

section Abstract

variable {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace W]

/-- Integration of a function of the reading against an event of `f`. -/
theorem integral_reading [StandardBorelSpace W] [Nonempty W] {ν : Measure X}
    [IsProbabilityMeasure ν] {s₁ : X → Y} (hs₁ : Measurable s₁) {f : X → W} (hf : Measurable f)
    {B : Set W} (hB : MeasurableSet B) {g : Y → ℂ} (hg : Integrable g (ν.map s₁)) :
    ∫ x, g (s₁ x) * (f ⁻¹' B).indicator (fun _ => (1 : ℂ)) x ∂ν =
      ∫ x, g (s₁ x) * ((condDistrib f s₁ ν (s₁ x)).real B : ℂ) ∂ν := by
  have := prob_map (P := ν) hs₁
  set κ := condDistrib f s₁ ν with hκ
  have hj : (ν.map s₁) ⊗ₘ κ = ν.map fun x => (s₁ x, f x) :=
    compProd_map_condDistrib hs₁.aemeasurable hf.aemeasurable
  let G : Y × W → ℂ := fun z => g z.1 * B.indicator (fun _ => (1 : ℂ)) z.2
  have hBm : Measurable fun z : Y × W => B.indicator (fun _ => (1 : ℂ)) z.2 :=
    (measurable_const.indicator hB).comp measurable_snd
  have hgs : AEStronglyMeasurable (fun z : Y × W => g z.1) ((ν.map s₁) ⊗ₘ κ) := by
    have : Measure.map Prod.fst ((ν.map s₁) ⊗ₘ κ) = ν.map s₁ := Measure.fst_compProd _ _
    exact (this ▸ hg.aestronglyMeasurable).comp_measurable measurable_fst
  have hG : Integrable G ((ν.map s₁) ⊗ₘ κ) := by
    have h1 : Integrable (fun z : Y × W => g z.1) ((ν.map s₁) ⊗ₘ κ) := by
      have : Measure.map Prod.fst ((ν.map s₁) ⊗ₘ κ) = ν.map s₁ := Measure.fst_compProd _ _
      exact (this ▸ hg).comp_measurable measurable_fst
    refine h1.mono (hgs.mul hBm.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    by_cases h : z.2 ∈ B
    · rw [indicator_of_mem h, norm_one]
    · rw [indicator_of_notMem h, norm_zero]; exact zero_le_one
  have h1 : ∫ x, G (s₁ x, f x) ∂ν = ∫ z, G z ∂((ν.map s₁) ⊗ₘ κ) := by
    rw [hj, integral_map (hs₁.prodMk hf).aemeasurable (hj ▸ hG.aestronglyMeasurable)]
  have h2 : ∫ z, G z ∂((ν.map s₁) ⊗ₘ κ) = ∫ y, g y * ((κ y).real B : ℂ) ∂ν.map s₁ := by
    rw [Measure.integral_compProd hG]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show ∫ w, g y * B.indicator (fun _ => (1 : ℂ)) w ∂κ y = _
    rw [integral_const_mul, integral_indicator hB, integral_const, measureReal_restrict_apply_univ,
      Complex.real_smul, mul_one]
  have hκB : Measurable fun y => ((κ y).real B : ℂ) :=
    Complex.measurable_ofReal.comp (κ.measurable_coe hB).ennreal_toReal
  have h3 : ∫ y, g y * ((κ y).real B : ℂ) ∂ν.map s₁ = ∫ x, g (s₁ x) * ((κ (s₁ x)).real B : ℂ) ∂ν :=
    integral_map hs₁.aemeasurable (hg.aestronglyMeasurable.mul hκB.aestronglyMeasurable)
  exact (h1.trans h2).trans h3

/-- **The glued law keeps the kernel.** Given the whole second coordinate, a reading of the first
one has the conditional law it has under `ν` given the common reading. -/
theorem glue_given [StandardBorelSpace Z] [Nonempty Z] [StandardBorelSpace W] [Nonempty W]
    {ν : Measure X} {P : Measure Z} [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    {s₁ : X → Y} {s₂ : Z → Y} (hs₁ : Measurable s₁) (hs₂ : Measurable s₂)
    (hac : P.map s₂ ≪ ν.map s₁) {f : X → W} (hf : Measurable f) :
    Given (glue ν P s₁ s₂ hs₁) Prod.snd (f ∘ Prod.fst)
      (fun z => condDistrib f s₁ ν (s₂ z)) := by
  have := isProb_glue hs₁ hs₂ hac
  set κ := condDistrib f s₁ ν with hκ
  have hsnd := glue_snd hs₁ hs₂ hac
  refine ⟨measurable_snd.aemeasurable, (hf.comp measurable_fst).aemeasurable,
    (κ.measurable.comp hs₂).aemeasurable, .of_forall fun z => inferInstance, fun A B hA hB => ?_⟩
  -- the identity for bounded functions
  have key := glue_integral hs₁ hs₂ hac
    (f := (f ⁻¹' B).indicator (fun _ => (1 : ℂ))) (measurable_const.indicator (hf hB)) (C := 1)
    (fun x => by
      by_cases h : x ∈ f ⁻¹' B
      · rw [indicator_of_mem h, norm_one]
      · rw [indicator_of_notMem h, norm_zero]; exact zero_le_one)
    (β := fun y => ((κ y).real B : ℂ))
    (Complex.measurable_ofReal.comp (κ.measurable_coe hB).ennreal_toReal) (B := 1)
    (fun y => by
      rw [Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    (fun g hg => integral_reading hs₁ hf hB hg)
    (F := A.indicator (fun _ => (1 : ℂ))) (measurable_const.indicator hA) (D := 1)
    (fun z => by
      by_cases h : z ∈ A
      · rw [indicator_of_mem h, norm_one]
      · rw [indicator_of_notMem h, norm_zero]; exact zero_le_one)
  have hS : MeasurableSet {x : X × Z | x.2 ∈ A ∧ f x.1 ∈ B} :=
    (measurable_snd hA).inter ((hf.comp measurable_fst) hB)
  have hL : ∫ x, A.indicator (fun _ => (1 : ℂ)) x.2 *
      (f ⁻¹' B).indicator (fun _ => (1 : ℂ)) x.1 ∂glue ν P s₁ s₂ hs₁ =
        ((glue ν P s₁ s₂ hs₁).real {x : X × Z | x.2 ∈ A ∧ f x.1 ∈ B} : ℂ) := by
    have e : (fun x : X × Z => A.indicator (fun _ => (1 : ℂ)) x.2 *
        (f ⁻¹' B).indicator (fun _ => (1 : ℂ)) x.1) =
          {x : X × Z | x.2 ∈ A ∧ f x.1 ∈ B}.indicator fun _ => (1 : ℂ) := by
      funext x
      by_cases h1 : x.2 ∈ A <;> by_cases h2 : f x.1 ∈ B <;> simp [indicator, h1, h2]
    rw [e, integral_indicator hS, integral_const, measureReal_restrict_apply_univ,
      Complex.real_smul, mul_one]
  have hκm : Measurable fun z => κ (s₂ z) B := (κ.measurable_coe hB).comp hs₂
  have hR : ∫ z, A.indicator (fun _ => (1 : ℂ)) z * ((κ (s₂ z)).real B : ℂ) ∂P =
      ((∫⁻ z in A, κ (s₂ z) B ∂P).toReal : ℂ) := by
    have e : (fun z => A.indicator (fun _ => (1 : ℂ)) z * ((κ (s₂ z)).real B : ℂ)) =
        A.indicator fun z => ((κ (s₂ z)).real B : ℂ) := by
      funext z
      by_cases h : z ∈ A <;> simp [indicator, h]
    rw [e, integral_indicator hA, integral_complex_ofReal]
    congr 1
    exact integral_toReal hκm.aemeasurable (Eventually.of_forall fun z => measure_lt_top _ _)
  rw [hL, hR, Complex.ofReal_inj] at key
  have hfin : ∫⁻ z in A, κ (s₂ z) B ∂P ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun z => prob_le_one) ?_)
    rw [lintegral_one]; exact measure_lt_top _ _
  have h1 : glue ν P s₁ s₂ hs₁ {x | x.2 ∈ A ∧ f x.1 ∈ B} = ∫⁻ z in A, κ (s₂ z) B ∂P :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hfin).1 key
  show glue ν P s₁ s₂ hs₁ {x | x.2 ∈ A ∧ f x.1 ∈ B} = _
  rw [h1]
  calc ∫⁻ z in A, κ (s₂ z) B ∂P
      = ∫⁻ z in A, κ (s₂ z) B ∂(glue ν P s₁ s₂ hs₁).map Prod.snd :=
        congrArg (fun μ : Measure Z => ∫⁻ z in A, κ (s₂ z) B ∂μ) hsnd.symm
    _ = _ := setLIntegral_map hA hκm measurable_snd

end Abstract

section Paste

variable {U O : Window} {m : ℂ → ℝ} {p : Seed} {ν : Measure (PlanePair p)}

/-- **The plane kernel in a proper domain.** In the pasted law the plane pair is drawn, given the
whole field of the proper domain, from the plane conditional law given the reading in `O`. The
kernel on the right does not depend on `U` or `m`. -/
theorem paste_given [IsFiniteMeasure ν] {W : Type} [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (hp : p.good) (hJ : PlanePrescription p ν) (hsnd : ν.map Prod.snd = wpField p.r)
    (hU : properData U m) (hOU : insideCompactly O U) (hO : (points O).Nonempty)
    {f : PlanePair p → W} (hf : Measurable f) :
    Given (paste ν hp hU O) Prod.snd (f ∘ Prod.fst)
      (fun h => condDistrib f (pr O) ν (rd p.r O h)) := by
  have := hJ.1
  have := N25_2.isProbabilityMeasure_gffLaw hU.1.2 (locallyIntegrableOn_of_proper hU)
  exact glue_given (measurable_pr hp) (measurable_rd (subset_closure.trans hOU.2))
    (paste_equiv hp hsnd hU hOU hO).1 hf

end Paste

end IGBlueprint.Lib.N27_1Fin
