import IGBlueprint.Lib.N22_1SeamRatio
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- The seam reweighting formula at the level of measures. The four
conditional-interface identities are exactly the four one-sided
Radon--Nikodym derivatives. Equivalence to a product makes the ratio
constant, including for a sigma-finite unpinned plane measure. -/
theorem seam_weight_eq {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W P WK PK : Measure (X×Y)} [SigmaFinite W]
    (hRef : Equivalent W (μ.prod ν)) (δ δk : Y→ℝ) (α β : X→ℝ)
    (hδ : Measurable δ) (hδk : Measurable δk) (hα : Measurable α) (hβ : Measurable β)
    (hpos : ∀ᵐ z∂μ.prod ν,0<δ z.2 ∧ 0<δk z.2 ∧ 0<α z.1 ∧ 0<β z.1)
    (hP : P=W.withDensity (fun z=>ENNReal.ofReal (δ z.2)))
    (hWK : WK=W.withDensity (fun z=>ENNReal.ofReal (α z.1)))
    (hPK : PK=WK.withDensity (fun z=>ENNReal.ofReal (δk z.2)))
    (hPK' : PK=P.withDensity (fun z=>ENNReal.ofReal (β z.1))) :
    ∃ c : ℝ,0<c ∧ WK.withDensity (fun z=>ENNReal.ofReal (δ z.2))=ENNReal.ofReal c • PK := by
  let d (z : X×Y) := ENNReal.ofReal (δ z.2)
  let dk (z : X×Y) := ENNReal.ofReal (δk z.2)
  let a (z : X×Y) := ENNReal.ofReal (α z.1)
  let b (z : X×Y) := ENNReal.ofReal (β z.1)
  have hdm : Measurable d := hδ.ennreal_ofReal.comp measurable_snd
  have hdkm : Measurable dk := hδk.ennreal_ofReal.comp measurable_snd
  have ham : Measurable a := hα.ennreal_ofReal.comp measurable_fst
  have hbm : Measurable b := hβ.ennreal_ofReal.comp measurable_fst
  change P=W.withDensity d at hP
  change WK=W.withDensity a at hWK
  change PK=WK.withDensity dk at hPK
  change PK=P.withDensity b at hPK'
  have h1 : PK=W.withDensity (a*dk) := by rw [hPK,hWK,withDensity_mul W ham hdkm]
  have h2 : PK=W.withDensity (d*b) := by rw [hPK',hP,withDensity_mul W hdm hbm]
  have ha : a*dk=ᵐ[W] d*b := (withDensity_eq_iff_of_sigmaFinite (ham.mul hdkm).aemeasurable (hdm.mul hbm).aemeasurable).1 (h1.symm.trans h2)
  have he : ∀ᵐ z∂μ.prod ν,α z.1*δk z.2=δ z.2*β z.1 := by
    filter_upwards [hpos,hRef.2.ae_le ha] with z hz hEq
    change ENNReal.ofReal (α z.1)*ENNReal.ofReal (δk z.2)=ENNReal.ofReal (δ z.2)*ENNReal.ofReal (β z.1) at hEq
    rw [←ENNReal.ofReal_mul hz.2.2.1.le,←ENNReal.ofReal_mul hz.1.le] at hEq
    exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hz.2.2.1.le hz.2.1.le) (mul_nonneg hz.1.le hz.2.2.2.le)).1 hEq
  have hs : ∀ᵐ z∂μ.prod ν,0<(1:ℝ) ∧ 0<δ z.2 ∧ 0<δk z.2 ∧ 0<α z.1 ∧ 0<β z.1 ∧
      δ z.2=δ z.2*1 ∧ δk z.2*α z.1=δk z.2*α z.1 ∧ α z.1=α z.1*1 ∧ δk z.2*α z.1=β z.1*δ z.2 := by
    filter_upwards [hpos,he] with z hz hh
    exact ⟨one_pos,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,(mul_one _).symm,rfl,(mul_one _).symm,by linarith [mul_comm (δk z.2) (α z.1),mul_comm (β z.1) (δ z.2)]⟩
  obtain ⟨c,hc,hce⟩ := seam_ratio_constant (fun _=>1) (fun z=>δ z.2) (fun z=>α z.1) (fun z=>δk z.2*α z.1) δ δk α β hδ hδk hs
  refine ⟨c,hc,?_⟩
  change WK.withDensity d=ENNReal.ofReal c • PK
  rw [hWK,h1,←withDensity_mul W ham hdm,←withDensity_smul _ (ham.mul hdkm)]
  apply withDensity_congr_ae
  filter_upwards [hRef.1.ae_le hce,hRef.1.ae_le hpos] with z hz hp
  change ENNReal.ofReal (α z.1)*ENNReal.ofReal (δ z.2)=ENNReal.ofReal c*(ENNReal.ofReal (α z.1)*ENNReal.ofReal (δk z.2))
  rw [←ENNReal.ofReal_mul hp.2.2.1.le,←ENNReal.ofReal_mul hp.2.2.1.le,←ENNReal.ofReal_mul hc.le]
  congr 1
  linarith [mul_comm (α z.1) (δ z.2),mul_comm (α z.1) (δk z.2)]

end IGBlueprint.Lib.N22_1
