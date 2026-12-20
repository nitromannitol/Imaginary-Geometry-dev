import IGBlueprint.Laws
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1

/-- The two interface changes commute: if changing the outer law depends
only on the outer interface and inserting the obstacle only on the inner
interface, their ratios differ by a single positive constant. -/
theorem seam_ratio_constant {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (w p wk pk : X×Y→ℝ) (δ δk : Y→ℝ) (α β : X→ℝ)
    (hδ : Measurable δ) (hδk : Measurable δk)
    (h : ∀ᵐ z∂μ.prod ν,0<w z ∧ 0<δ z.2 ∧ 0<δk z.2 ∧ 0<α z.1 ∧ 0<β z.1 ∧
      p z=δ z.2*w z ∧ pk z=δk z.2*wk z ∧ wk z=α z.1*w z ∧ pk z=β z.1*p z) :
    ∃ c : ℝ,0<c ∧ ∀ᵐ z∂μ.prod ν,δ z.2*wk z=c*pk z := by
  have hEq : ∀ᵐ z∂μ.prod ν,δ z.2/δk z.2=α z.1/β z.1 ∧ 0<α z.1/β z.1 := by
    filter_upwards [h] with z hz
    obtain ⟨hw,hδp,hδkp,hα,hβ,hp,hpk,hwk,hpk'⟩ := hz
    refine ⟨?_ ,div_pos hα hβ⟩
    have hh : δk z.2*(α z.1*w z)=β z.1*(δ z.2*w z) := by rw [←hwk,←hp,←hpk,←hpk']
    have hh' : δk z.2*α z.1=β z.1*δ z.2 := by
      apply mul_right_cancel₀ hw.ne'
      simpa [mul_assoc] using hh
    apply (div_eq_div_iff hδkp.ne' hβ.ne').2
    linarith [show δ z.2*β z.1=β z.1*δ z.2 from mul_comm _ _,show α z.1*δk z.2=δk z.2*α z.1 from mul_comm _ _]
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod hEq).exists
  let c := α x/β x
  have hc : 0<c := by
    obtain ⟨y,hy⟩ := hx.exists
    exact hy.2
  have hY : ∀ᵐ y∂ν,δ y/δk y=c := hx.mono fun _ h=>h.1
  have hZ : ∀ᵐ z∂μ.prod ν,δ z.2/δk z.2=c := by
    apply (Measure.ae_prod_iff_ae_ae ?_).2 (ae_of_all _ fun _=>hY)
    exact measurableSet_eq_fun ((hδ.div hδk).comp measurable_snd) measurable_const
  refine ⟨c,hc,?_⟩
  filter_upwards [h,hZ] with z hz he
  obtain ⟨hw,hδp,hδkp,hα,hβ,hp,hpk,hwk,hpk'⟩ := hz
  rw [hpk,←mul_assoc,←(div_eq_iff hδkp.ne').1 he]

end IGBlueprint.Lib.N22_1
