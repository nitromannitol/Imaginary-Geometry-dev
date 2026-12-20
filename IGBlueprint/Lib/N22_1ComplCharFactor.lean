import IGBlueprint.Lib.N21_3BrownianTrig
import InteractingSLE.Spec.Coupling.WholeField5Ext

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint InteractingSLE

/-- The normalized characteristic exponential of the independent
Brownian continuation, starting at a fixed clock value. -/
def complChar {Ω : Type} (B : ℝ≥0→Ω→ℝ) (a : ℝ) (r x : ℝ≥0) (w : Ω) : ℂ :=
  Complex.exp ((a:ℂ)*(B r w-B (min r x) w:ℝ)*I+
    (a^2*((r:ℝ)-((min r x:ℝ≥0):ℝ))/2:ℝ))

theorem complChar_min {Ω : Type} (B : ℝ≥0→Ω→ℝ) (a : ℝ) (r x : ℝ≥0) (w : Ω) :
    complChar B a r (min r x) w=complChar B a r x w := by
  simp [complChar,←min_assoc]

/-- Fixed-clock complement factors have unit normalized characteristic
expectation even when tested against the past of the auxiliary Brownian motion. -/
theorem integral_mul_complChar {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0→Ω→ℝ}
    (hB : IsFilteredPreBrownian B F P) (a : ℝ) {s t : ℝ≥0} (hst : s≤t) (x : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[F s] A) :
    ∫ w in A,complChar B a t x w ∂P=∫ w in A,complChar B a s x w ∂P := by
  let p := max s (min t x)
  have hsp : s≤p := le_max_left _ _
  have hpt : p≤t := max_le hst (min_le_left _ _)
  have hBad (r : ℝ≥0) : Measurable[F r] (B r) := (hB.stronglyAdapted r).measurable
  have hBm (r : ℝ≥0) : Measurable (B r) := (hBad r).mono (F.le r) le_rfl
  let C : Ω→ℂ := A.indicator (complChar B a s x)
  let g (z : ℝ) := Complex.exp ((a:ℂ)*(z:ℂ)*I+(a^2*((t:ℝ)-(p:ℝ))/2:ℝ))
  let Z := B t-B p
  have hCm : Measurable[F p] C := by
    apply Measurable.indicator _ (F.mono hsp A hA)
    unfold complChar
    have h1 := (hBad s).mono (F.mono hsp) le_rfl
    have h2 := (hBad (min s x)).mono (F.mono ((min_le_left _ _).trans hsp)) le_rfl
    exact Complex.measurable_exp.comp (((measurable_const.mul (Complex.measurable_ofReal.comp (h1.sub h2))).mul_const I).add_const _)
  have hgm : Measurable g := by fun_prop
  have hZm : Measurable Z := (hBm t).sub (hBm p)
  have hD : Measurable[MeasurableSpace.comap Z inferInstance] (g∘Z) :=
    hgm.comp (Measurable.of_comap_le le_rfl)
  have hInd : IndepFun C (g∘Z) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left (hB.indep p t hpt).symm hCm.comap_le) hD.comap_le
  have hfac (w : Ω) : complChar B a t x w=complChar B a s x w*g (Z w) := by
    unfold complChar g Z
    rw [←Complex.exp_add]
    congr 1
    dsimp [p]
    rcases le_total x s with hxs|hsx
    · simp only [min_eq_right hxs,min_eq_right (hxs.trans hst),max_eq_left hxs,Pi.sub_apply]
      push_cast
      ring
    · rcases le_total x t with hxt|htx
      · simp only [min_eq_left hsx,min_eq_right hxt,max_eq_right hsx,Pi.sub_apply,sub_self]
        push_cast
        ring
      · simp only [min_eq_left htx,min_eq_left (hst.trans htx),max_eq_right hst,Pi.sub_apply,sub_self]
        push_cast
        ring
  have hZlaw := MathFin.hasLaw_increment hB.toIsPreBrownianReal hpt
  have hInt : ∫ w,g (Z w) ∂P=1 := by
    change (∫ w,g (B t w-B p w)∂P)=1
    rw [←integral_map hZlaw.aemeasurable hgm.aestronglyMeasurable,hZlaw.map_eq]
    unfold g
    simp_rw [Complex.exp_add]
    rw [integral_mul_const,←charFun_apply_real,charFun_gaussianReal,NNReal.coe_sub hpt,←Complex.exp_add]
    have hzero : ((a:ℂ)*((0:ℝ):ℂ)*I-(((t:ℝ)-(p:ℝ)):ℂ)*(a:ℂ)^2/2+
      ((a^2*((t:ℝ)-(p:ℝ))/2:ℝ):ℂ))=0 := by
      push_cast
      ring
    rw [Complex.ofReal_sub,hzero,Complex.exp_zero]
  have hmul := IndepFun.integral_fun_mul_eq_mul_integral hInd
    (hCm.mono (F.le p) le_rfl).aestronglyMeasurable
    (hgm.comp hZm).aestronglyMeasurable
  change (∫ w,C w*g (Z w)∂P)=(∫ w,C w∂P)*(∫ w,g (Z w)∂P) at hmul
  rw [hInt,mul_one] at hmul
  rw [←integral_indicator (F.le s A hA),←integral_indicator (F.le s A hA)]
  convert hmul using 1
  apply integral_congr_ae
  exact ae_of_all _ fun w=>by
    change A.indicator (complChar B a t x) w=C w*g (Z w)
    by_cases hw : w∈A <;> simp [C,hw,hfac]

end IGBlueprint.Lib.N22_1
