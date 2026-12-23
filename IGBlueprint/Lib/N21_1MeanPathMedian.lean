import IGBlueprint.Lib.N21_1DiskGaussGivenAll
import IGBlueprint.Lib.N21_1DiskMeanVersion
import IGBlueprint.Lib.N21_1DiskMedianUnion
import IGBlueprint.Lib.N21_1MeanPathPolar

/-!
# Node 21.1, Fact 2: the conditional median step

Given the past of a stop, the terminal field is symmetric around the mean at the stop. So if the
mean is outside a set closed under midpoints, then the terminal field is outside this set with
conditional probability at least one half (`le_two_mul_of_mean`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1MeanPath

open LQGMetric
open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- Reversal of the auxiliary Gaussian noise. -/
def rev (p : Ω × (ℕ → ℝ)) : Ω × (ℕ → ℝ) := (p.1, -p.2)

theorem measurable_rev : Measurable (rev (Ω := Ω)) := measurable_fst.prodMk measurable_snd.neg

theorem map_rev [IsProbabilityMeasure P] : (P.prod gam).map rev = P.prod gam := by
  change (P.prod gam).map (Prod.map id (fun ξ : ℕ → ℝ => -ξ)) = _
  rw [← Measure.map_prod_map P gam measurable_id measurable_neg, Measure.map_id, disk_gam_map_neg]

/-- The mean is the midpoint of the field and of the field with reversed noise. -/
theorem ae_mean_eq_midpoint [IsProbabilityMeasure P] {τ : Ω → ℝ≥0∞} (N : ℕ)
    {J : DiskTest → Ω → ℝ}
    (hEval : ∀ᵐ p ∂(P.prod gam), ∀ n, diskGaussField N X τ J p (diskGen n) =
      diskGaussValues N X τ J p n) :
    ∀ᵐ p ∂(P.prod gam), diskMeanFromTests J p.1 =
      (1/2 : ℝ) • (diskGaussField N X τ J p + diskGaussField N X τ J (rev p)) := by
  have hR : (P.prod gam).map rev = P.prod gam := map_rev
  have hEval' := ae_of_ae_map measurable_rev.aemeasurable (hR.symm ▸ hEval)
  filter_upwards [hEval, hEval'] with p h1 h2
  let H : DiskField := (1/2 : ℝ) • (diskGaussField N X τ J p + diskGaussField N X τ J (rev p))
  have he (n : ℕ) : H (diskGen n) = -J (diskGen n) p.1 := by
    change (1/2 : ℝ) * (diskGaussField N X τ J p (diskGen n) +
      diskGaussField N X τ J (rev p) (diskGen n)) = _
    rw [h1 n, h2 n]
    unfold diskGaussValues rev
    rw [disk_zfield_neg]
    ring
  have hH : diskGenValues H = fun n => -J (diskGen n) p.1 := funext he
  change _ = H
  unfold diskMeanFromTests
  rw [← hH, diskGenLift_eval, pairJInv_pairJ]

/-- Given the past of the stop `τ`, the field rebuilt at `τ` has the law of the field rebuilt at the
later stop `τ'`. -/
theorem measure_field_eq (hq : 0 < q) (ha : a.ordered)
    (hs : RadialSDE q μ a P F X B) (hLaw : P.map X = radial q μ a)
    (hc : ∀ ω, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i))
    (hBc : ∀ ω, Continuous (B · ω)) {τ τ' : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (hτ' : IsStoppingTime (filt F P) τ') (hle : τ ≤ τ')
    {J J' : DiskTest → Ω → ℝ} (hJm : ∀ φ, Measurable (J φ)) (hJ'm : ∀ φ, Measurable (J' φ))
    (hJ : ∀ φ, TendstoInMeasure P (predSum (stoppedProcess B τ)
      (diskIntegrand a.data.length X φ)) atTop (J φ))
    (hJ' : ∀ φ, TendstoInMeasure P (predSum (stoppedProcess B τ')
      (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hEval : ∀ᵐ p ∂(P.prod gam), ∀ n, diskGaussField a.data.length X τ J p (diskGen n) =
      diskGaussValues a.data.length X τ J p n)
    (hEval' : ∀ᵐ p ∂(P.prod gam), ∀ n, diskGaussField a.data.length X τ' J' p (diskGen n) =
      diskGaussValues a.data.length X τ' J' p n)
    {E : Set Ω} (hE : MeasurableSet[hτ.measurableSpace] E) {C : Set DiskField}
    (hC : MeasurableSet C) :
    (P.prod gam) (E ×ˢ univ ∩ {p | diskGaussField a.data.length X τ J p ∈ C}) =
      (P.prod gam) (E ×ˢ univ ∩ {p | diskGaussField a.data.length X τ' J' p ∈ C}) := by
  have : IsProbabilityMeasure P := hs.1
  have hm := measurable_diskGaussField hs.2.1 hτ.measurable' a.data.length hJm
  have hm' := measurable_diskGaussField hs.2.1 hτ'.measurable' a.data.length hJ'm
  have key : ((P.prod gam).restrict (E ×ˢ univ)).map (diskGaussField a.data.length X τ J) =
      ((P.prod gam).restrict (E ×ˢ univ)).map (diskGaussField a.data.length X τ' J') := by
    apply InteractingSLE.Coupling.ext_of_integral_cexp
    intro ψ
    have hψ : Measurable fun g : DiskField => Complex.exp (Complex.I * (g ψ : ℂ)) :=
      Complex.measurable_exp.comp (measurable_const.mul
        (Complex.measurable_ofReal.comp (measurable_distOn_apply ψ)))
    rw [integral_map hm.aemeasurable hψ.aestronglyMeasurable,
      integral_map hm'.aemeasurable hψ.aestronglyMeasurable]
    exact (setIntegral_diskGauss_at hq ha hs hLaw hc hBc hτ hτ le_rfl hJm hJm hJ hJ hEval hE ψ).trans
      (setIntegral_diskGauss_at hq ha hs hLaw hc hBc hτ hτ' hle hJm hJ'm hJ hJ' hEval' hE ψ).symm
  have e := congrArg (fun m : Measure DiskField => m C) key
  simp only [Measure.map_apply hm hC, Measure.map_apply hm' hC, Measure.restrict_apply (hm hC),
    Measure.restrict_apply (hm' hC)] at e
  rw [inter_comm, inter_comm (E ×ˢ univ)]
  exact e

/-- If the mean at the stop is outside a set closed under midpoints, the terminal field is outside
this set with conditional probability at least one half. -/
theorem le_two_mul_of_mean (hq : 0 < q) (ha : a.ordered)
    (hs : RadialSDE q μ a P F X B) (hLaw : P.map X = radial q μ a)
    (hc : ∀ ω, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i))
    (hBc : ∀ ω, Continuous (B · ω)) {τ τ' : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (hτ' : IsStoppingTime (filt F P) τ') (hle : τ ≤ τ')
    {J J' : DiskTest → Ω → ℝ} (hJm : ∀ φ, Measurable (J φ)) (hJ'm : ∀ φ, Measurable (J' φ))
    (hJ : ∀ φ, TendstoInMeasure P (predSum (stoppedProcess B τ)
      (diskIntegrand a.data.length X φ)) atTop (J φ))
    (hJ' : ∀ φ, TendstoInMeasure P (predSum (stoppedProcess B τ')
      (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hEval' : ∀ᵐ p ∂(P.prod gam), ∀ n, diskGaussField a.data.length X τ' J' p (diskGen n) =
      diskGaussValues a.data.length X τ' J' p n)
    {E : Set Ω} (hE : MeasurableSet[hτ.measurableSpace] E) {C : Set DiskField}
    (hC : MeasurableSet C) (hmid : ∀ g ∈ C, ∀ h ∈ C, (1/2 : ℝ) • (g + h) ∈ C)
    (hEC : E ⊆ {ω | diskMeanFromTests J ω ∉ C}) :
    (P.prod gam) (E ×ˢ univ) ≤
      2 * (P.prod gam) (E ×ˢ univ ∩ {p | diskGaussField a.data.length X τ' J' p ∉ C}) := by
  have : IsProbabilityMeasure P := hs.1
  have hEval := ae_diskGaussField_eval hs.2.1 hτ.measurable' a.data.length hJm
    (map_diskGaussValues_eq hq ha hs hLaw hc hBc hτ hJm hJ)
  have hm := measurable_diskGaussField hs.2.1 hτ.measurable' a.data.length hJm
  have hEm : MeasurableSet E := (iSup_le fun t => (filt F P).le t) E ((hτ.measurableSet E).1 hE).1
  let S : Set (Ω × (ℕ → ℝ)) := E ×ˢ univ ∩ {p | diskGaussField a.data.length X τ J p ∉ C}
  have hS : MeasurableSet S := (hEm.prod .univ).inter (hm hC.compl)
  have e1 : (P.prod gam) S =
      (P.prod gam) (E ×ˢ univ ∩ {p | diskGaussField a.data.length X τ' J' p ∉ C}) :=
    measure_field_eq hq ha hs hLaw hc hBc hτ hτ' hle hJm hJ'm hJ hJ' hEval hEval' hE hC.compl
  have e2 : (P.prod gam) (rev ⁻¹' S) = (P.prod gam) S := by
    rw [← Measure.map_apply measurable_rev hS, map_rev]
  have h3 : (P.prod gam) (E ×ˢ univ) ≤ (P.prod gam) (S ∪ rev ⁻¹' S) := by
    refine measure_mono_ae ?_
    filter_upwards [ae_mean_eq_midpoint a.data.length hEval] with p hp hpE
    have hpE' : p.1 ∈ E := hpE.1
    by_contra hcon
    have h1 : diskGaussField a.data.length X τ J p ∈ C := by
      by_contra h
      exact hcon (Or.inl ⟨hpE, h⟩)
    have h2 : diskGaussField a.data.length X τ J (rev p) ∈ C := by
      by_contra h
      exact hcon (Or.inr ⟨⟨hpE', trivial⟩, h⟩)
    exact hEC hpE' (hp ▸ hmid _ h1 _ h2)
  calc _ ≤ _ := h3
    _ ≤ _ := measure_union_le _ _
    _ = _ := by rw [e2, e1, two_mul]

end IGBlueprint.Lib.N21_1MeanPath
