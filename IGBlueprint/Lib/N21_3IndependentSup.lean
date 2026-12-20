import IGBlueprint.Lib.N21_3IntegralPi

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3

theorem condExp_sup_indep {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G H K : MeasurableSpace Ω}
    (hGH : G≤H) (hH : H ≤ mΩ) (hK : K ≤ mΩ) (hind : Indep K H P)
    {v w : Ω→ℝ} (hv : Integrable v P) (hw : Integrable w P)
    (hvm : StronglyMeasurable[H] v) (hwm : StronglyMeasurable[G] w)
    (he : P[v|G]=ᵐ[P] w) : P[v|G⊔K]=ᵐ[P] w := by
  have hG := hGH.trans hH
  apply @condExp_eq_of_intersections Ω mΩ P _ G K hG hK v w hv hw hwm
  intro A B hA hB
  let W := A.indicator (fun x=>v x-w x)
  let Y := B.indicator (fun _ : Ω=>(1:ℝ))
  have hWm : StronglyMeasurable[H] W := (hvm.sub (hwm.mono hGH)).indicator (hGH _ hA)
  have hWi : Integrable W P := (hv.sub hw).indicator (hG _ hA)
  have hYm : StronglyMeasurable[K] Y := stronglyMeasurable_const.indicator hB
  have hYi : Integrable Y P := (integrable_const _).indicator (hK _ hB)
  have hYb : ∀ᵐ x∂P,‖Y x‖≤1 := ae_of_all _ fun x=>by by_cases hx : x∈B <;> simp [Y,hx]
  have hi := condExp_indep_eq hK hH hYm hind
  have hWI : Integrable (W*Y) P := hWi.mul_bdd (hYm.mono hK).aestronglyMeasurable hYb
  have hCE := condExp_mul_of_aestronglyMeasurable_left (m:=H) hWm.aestronglyMeasurable hWI hYi
  have hZ : ∫ x,W x ∂P=0 := by
    rw [show W=A.indicator (fun x=>v x-w x) from rfl,integral_indicator (hG _ hA),
      integral_sub hv.integrableOn hw.integrableOn,← setIntegral_condExp hG hv hA,
      integral_congr_ae (ae_restrict_of_ae he),sub_self]
  have hmul : (∫ x,(W*Y) x ∂P)=0 := by
    rw [← integral_condExp (μ:=P) (f:=W*Y) hH]
    calc
      _ = ∫ x,W x*(∫ y,Y y ∂P) ∂P := integral_congr_ae (hCE.trans (hi.mono fun x hx=>by simp only [Pi.mul_apply,hx]))
      _ = 0 := by rw [integral_mul_const,hZ,zero_mul]
  have hfun : W*Y=(A∩B).indicator (fun x=>v x-w x) := by
    funext x
    by_cases ha : x∈A <;> by_cases hb : x∈B <;> simp [W,Y,ha,hb]
  rwa [hfun,integral_indicator ((hG _ hA).inter (hK _ hB))] at hmul

end IGBlueprint.Lib.N21_3
