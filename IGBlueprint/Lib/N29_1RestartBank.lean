import IGBlueprint.Lib.N29_1GivenBank

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint LQGMetric InteractingSLE.GFF

/-- A history-measurable mass-zero test in an exterior chart may be evaluated
using the full disk restart's Gaussian marginal. The quotient loses no
information about such a test. -/
theorem given_gff_mass_zero_cos {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Window} (hVU : V ≤ U)
    (hV : (points V).Nonempty) {r : ℝ} (hr : 0 < r)
    {F : Ω → X} {H : Ω → ModField V r}
    {K : X → Measure (ModField V r)} (hG : Given P F H K)
    (m : X → ℂ → ℝ)
    (hK : ∀ᵐ x ∂P.map F,
      GFF (gffLaw U (m x)) id (m x) ∧
      K x = (gffLaw U (m x)).map (reduceField r ∘ restrictField V))
    (φ : X → Test V) (hφ : ∀ z, Measurable fun x => φ x z)
    (hzero : ∀ x, mass (φ x) = 0)
    (M : X → ℝ) (hMm : Measurable M)
    (hM : ∀ᵐ x ∂P.map F, M x = ∫ z, m x z * φ x z)
    (a : ℝ) :
    AEMeasurable (fun ω => Real.exp (-a^2*greenCov (points U) (φ (F ω)) (φ (F ω))/2)) P ∧
      (∫ ω, Real.cos (a*((H ω).rep (φ (F ω))-M (F ω))) ∂P) =
      ∫ ω, Real.exp (-a^2*greenCov (points U) (φ (F ω)) (φ (F ω))/2) ∂P := by
  let f := fun z : X × ModField V r => Real.cos (a*(z.2.rep (φ z.1)-M z.1))
  have hEval : Measurable fun z : X × ModField V r => z.2.rep (φ z.1) :=
    (N29_2.measurable_pairing_of_testEval φ hφ).comp
      (((measurable_rep_window hV hr).comp measurable_snd).prodMk measurable_fst)
  have hf : Measurable f := Real.continuous_cos.measurable.comp
    ((hEval.sub (hMm.comp measurable_fst)).const_mul a)
  have hb (z : X × ModField V r) : ‖f z‖ ≤ 1 := Real.abs_cos_le_one _
  let v := fun x => Real.exp (-a^2*greenCov (points U) (φ x) (φ x)/2)
  have hv : ∀ᵐ x ∂P.map F, (∫ y, f (x,y) ∂K x) = v x := by
    filter_upwards [hK,hM] with x ⟨hLaw,hKx⟩ hMx
    have hmap : Measurable (reduceField r ∘ (restrictField (U := U) V)) :=
      (show Measurable (reduceField (U := V) r) from fun _ h => h).comp (N25_2.measurable_restrictField hVU)
    have hfun : Measurable fun y : ModField V r => f (x,y) :=
      hf.comp (show Measurable (fun y : ModField V r => (x,y)) from measurable_const.prodMk measurable_id)
    rw [hKx,integral_map hmap.aemeasurable hfun.aestronglyMeasurable]
    let ψ := testIncl V U (φ x)
    have hval (g : Fld U) : (reduceField r (restrictField V g)).rep (φ x) = g ψ := by
      rw [rep_reduce_apply_mass_zero hV hr _ (hzero x),N25_2.restrictField_eq hVU]
      rfl
    have hψ : (ψ : ℂ → ℝ) = φ x := coe_testIncl hVU _
    simpa only [f,Function.comp_apply,hval,hMx,v,hψ] using
      gff_integral_centered_cos hLaw ψ a
  exact integral_given_bounded hG hf hb hv

end IGBlueprint.Lib.N29_1
