import IGBlueprint.Lib.N21_3PullMean
import IGBlueprint.Lib.N21_3TwistedMean

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3

/-- Twisted conditional first moments of two fields on a common
stopped history law differ only by the change in their conditional
means. The center characteristic and mixed covariance cancel. -/
theorem twisted_difference_tower {Ω Y H : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace H] {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {R : Ω→Y} (hR : Measurable R) (hLaw : P.map R=Q.map R)
    {F G : Y→H} (hF : Measurable F) (hG : Measurable G) (hle : observed F≤observed G)
    {X : Ω→ℂ} (hXP : Integrable X P) (hXQ : Integrable X Q)
    {m₀ m₁ n₀ n₁ c₀ c₁ : H→ℝ} {z₀ z₁ : H→ℂ}
    (hm₀ : Measurable m₀) (hm₁ : Measurable m₁)
    (hn₀ : Measurable n₀) (hn₁ : Measurable n₁)
    (hc₀ : Measurable c₀) (hc₁ : Measurable c₁)
    (hz₀ : Measurable z₀) (hz₁ : Measurable z₁)
    (hP₀ : P[X|readSigma P (F∘R)]=ᵐ[P]
      fun x=>z₀ (F (R x))*(I*(m₀ (F (R x)):ℂ)-(c₀ (F (R x)):ℂ)))
    (hP₁ : P[X|readSigma P (G∘R)]=ᵐ[P]
      fun x=>z₁ (G (R x))*(I*(m₁ (G (R x)):ℂ)-(c₁ (G (R x)):ℂ)))
    (hQ₀ : Q[X|readSigma Q (F∘R)]=ᵐ[Q]
      fun x=>z₀ (F (R x))*(I*(n₀ (F (R x)):ℂ)-(c₀ (F (R x)):ℂ)))
    (hQ₁ : Q[X|readSigma Q (G∘R)]=ᵐ[Q]
      fun x=>z₁ (G (R x))*(I*(n₁ (G (R x)):ℂ)-(c₁ (G (R x)):ℂ))) :
    P[fun x=>z₁ (G (R x))*I*((m₁ (G (R x))-n₁ (G (R x)):ℝ):ℂ)|readSigma P (F∘R)]=ᵐ[P]
      fun x=>z₀ (F (R x))*I*((m₀ (F (R x))-n₀ (F (R x)):ℝ):ℂ) := by
  let a (m c : H→ℝ) (z : H→ℂ) (v : H) := z v*(I*(m v:ℂ)-(c v:ℂ))
  have ham {m c : H→ℝ} {z : H→ℂ} (hm : Measurable m) (hc : Measurable c) (hz : Measurable z) :
      Measurable (a m c z) :=
    hz.mul ((measurable_const.mul (Complex.measurable_ofReal.comp hm)).sub (Complex.measurable_ofReal.comp hc))
  have hp := transfer_mean_tower (P:=P) (Q:=P) hR rfl hF hG hle hXP
      (ham hm₀ hc₀ hz₀) (ham hm₁ hc₁ hz₁)
      (show P[X|readSigma P (F∘R)]=ᵐ[P] a m₀ c₀ z₀ ∘ F ∘ R from hP₀)
      (show P[X|readSigma P (G∘R)]=ᵐ[P] a m₁ c₁ z₁ ∘ G ∘ R from hP₁)
  have hq := transfer_mean_tower (P:=P) (Q:=Q) hR hLaw hF hG hle hXQ
      (ham hn₀ hc₀ hz₀) (ham hn₁ hc₁ hz₁)
      (show Q[X|readSigma Q (F∘R)]=ᵐ[Q] a n₀ c₀ z₀ ∘ F ∘ R from hQ₀)
      (show Q[X|readSigma Q (G∘R)]=ᵐ[Q] a n₁ c₁ z₁ ∘ G ∘ R from hQ₁)
  have hiP : Integrable (a m₁ c₁ z₁ ∘ G ∘ R) P := integrable_condExp.congr hP₁
  have hiQ : Integrable (a n₁ c₁ z₁ ∘ G ∘ R) Q := integrable_condExp.congr hQ₁
  have hi := (integrable_map_measure ((ham hn₁ hc₁ hz₁).comp hG).aestronglyMeasurable hR.aemeasurable).2 hiQ
  rw [←hLaw] at hi
  have hiQ' : Integrable (a n₁ c₁ z₁ ∘ G ∘ R) P :=
    (integrable_map_measure ((ham hn₁ hc₁ hz₁).comp hG).aestronglyMeasurable hR.aemeasurable).1 hi
  have hId (m n c : H→ℝ) (z : H→ℂ) (L : Y→H) :
      (a m c z ∘ L ∘ R)-(a n c z ∘ L ∘ R)=
        fun x=>z (L (R x))*I*((m (L (R x))-n (L (R x)):ℝ):ℂ) := by
    funext x
    simp [a,Function.comp_apply,Complex.ofReal_sub]
    ring
  rw [←hId m₁ n₁ c₁ z₁ G,←hId m₀ n₀ c₀ z₀ F]
  refine (condExp_sub hiP hiQ' _).trans ?_
  filter_upwards [hp,hq] with x hx hy
  simp only [Pi.sub_apply]
  rw [hx,hy]
  rfl

end IGBlueprint.Lib.N22_1
