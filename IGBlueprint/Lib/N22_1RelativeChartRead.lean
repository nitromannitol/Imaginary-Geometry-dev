import IGBlueprint.Lib.N21_2
import IGBlueprint.Lib.N21_3AppendChart
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3

/-- Read the stopped Loewner coefficient from the initial coefficient
and the observed driver path, using a fixed integration interval. -/
theorem relative_chart_read {Ω : Type} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {S : Set Ω} (hS : MeasurableSet[ℱ 0] S)
    (e : Ω→PlaneRay) (base : ℝ) {τ : Ω→ℝ≥0}
    (hgeo : ∀ x∈S,(e x).geometricTo (base+τ x))
    (hUc₀ : ∀ x∈S,Continuous (e x).U)
    (U : ℝ≥0→Ω→ℝ) (hU : StronglyAdapted ℱ U) (hUc : ∀ x,Continuous (U · x))
    (hUeq : ∀ x∈S,∀ t : ℝ≥0,t≤τ x→U t x=(e x).U (base+t))
    (hτ : ∀ t,Measurable[ℱ t] (fun x=>min t (τ x)))
    {k₀ : Ω→ℂ} (h₀ : StronglyMeasurable[ℱ 0] k₀) (h₀eq : ∀ x∈S,k₀ x=kCoef (e x) base)
    (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (S.indicator (fun x=>kCoef (e x) (base+min t (τ x)))) := by
  let f (x : Ω) (u : ℝ) : ℂ := if u∈Icc 0 ((min t (τ x):ℝ≥0):ℝ)
    then 2*(Real.exp (base+u):ℂ)*cis (U (min u.toNNReal t) x) else 0
  have hFm : @Measurable (Ω×ℝ) ℂ (@Prod.instMeasurableSpace Ω ℝ (ℱ t) inferInstance) _ (Function.uncurry f) := by
    have hUm : @Measurable (Ω×ℝ) ℝ (@Prod.instMeasurableSpace Ω ℝ (ℱ t) inferInstance) _
        (fun z=>U (min z.2.toNNReal t) z.1) := by
      exact (measurable_uncurry_of_continuous_of_measurable
        (fun x=>(hUc x).comp (continuous_real_toNNReal.min continuous_const))
        (fun u=>((hU (min u.toNNReal t)).measurable.mono (ℱ.mono (min_le_right _ _)) le_rfl))).comp measurable_swap
    have hτm : @Measurable (Ω×ℝ) ℝ (@Prod.instMeasurableSpace Ω ℝ (ℱ t) inferInstance) _
        (fun z=>((min t (τ z.1):ℝ≥0):ℝ)) := (NNReal.continuous_coe.measurable.comp (hτ t)).comp (@measurable_fst Ω ℝ (ℱ t) _)
    have hEm : @Measurable (Ω×ℝ) ℂ (@Prod.instMeasurableSpace Ω ℝ (ℱ t) inferInstance) _
        (fun z=>2*(Real.exp (base+z.2):ℂ)*cis (U (min z.2.toNNReal t) z.1)) :=
      (measurable_const.mul (Complex.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.add measurable_snd)))).mul
        (N21_2.continuous_cis.measurable.comp hUm)
    exact Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd hτm)) hEm measurable_const
  have hFint : Measurable[ℱ t] (fun x=>∫ u in (0:ℝ)..t,f x u) := by
    have he : (fun x=>∫ u in (0:ℝ)..(t:ℝ),f x u)=(fun x=>∫ u in Ioc 0 (t:ℝ),f x u) := by
      funext x
      exact intervalIntegral.integral_of_le (f:=f x) t.2
    rw [he]
    letI : MeasurableSpace Ω := ℱ t
    exact (hFm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 (t:ℝ)))).measurable
  have he (x : Ω) (hx : x∈S) : k₀ x+∫ u in (0:ℝ)..t,f x u=kCoef (e x) (base+min t (τ x)) := by
    let z : ℝ≥0 := min t (τ x)
    let g (u : ℝ) := 2*(Real.exp (base+u):ℂ)*cis ((e x).U (base+u))
    have hg (a b : ℝ) : IntervalIntegrable g volume a b := by
      have hc : Continuous g := by
        have h := hUc₀ x hx
        unfold g cis
        fun_prop
      exact hc.intervalIntegrable a b
    have hEq : f x=(Icc 0 (z:ℝ)).indicator g := by
      funext u
      by_cases hu:u∈Icc 0 (z:ℝ)
      · have h₁ : u.toNNReal≤τ x := Real.toNNReal_le_iff_le_coe.2 (hu.2.trans (NNReal.coe_le_coe.2 (min_le_right _ _)))
        have h₂ : u.toNNReal≤t := Real.toNNReal_le_iff_le_coe.2 (hu.2.trans (NNReal.coe_le_coe.2 (min_le_left _ _)))
        change (if u∈Icc 0 (z:ℝ) then _ else 0)=_
        rw [if_pos hu,indicator_of_mem hu,min_eq_left h₂,hUeq x hx _ h₁,Real.coe_toNNReal _ hu.1]
      · change (if u∈Icc 0 (z:ℝ) then _ else 0)=_
        rw [if_neg hu,indicator_of_notMem hu]
    have hzt : (z:ℝ)≤t := NNReal.coe_le_coe.2 (min_le_left _ _)
    have hInt : (∫ u in (0:ℝ)..t,(Icc 0 (z:ℝ)).indicator g u)=∫ u in (0:ℝ)..z,g u := by
      rw [intervalIntegral.integral_of_le (show (0:ℝ)≤t from t.2),
        intervalIntegral.integral_of_le (show (0:ℝ)≤z from z.2),
        integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
      have he : Icc (0:ℝ) (z:ℝ) ∩ Ioc 0 (t:ℝ)=Ioc 0 (z:ℝ) := by
        ext u
        simp only [mem_inter_iff,mem_Ioc,mem_Icc]
        constructor
        · rintro ⟨⟨_,h₁⟩,h₂,_⟩
          exact ⟨h₂,h₁⟩
        · rintro ⟨h₁,h₂⟩
          exact ⟨⟨h₁.le,h₂⟩,h₁,h₂.trans hzt⟩
      rw [he]
    rw [hEq,hInt,h₀eq x hx]
    have hk := kCoef_sub_eq_integral (hgeo x hx) (s:=base) (t:=base+z) (le_add_of_nonneg_right z.2) (by linarith [show (z:ℝ)≤τ x from NNReal.coe_le_coe.2 (min_le_right _ _)])
    rw [hk]
    congr 1
    simpa [g,kVel,add_comm] using intervalIntegral.integral_comp_add_right (kVel (e x)) base (a:=0) (b:=(z:ℝ))
  have hEq : S.indicator (fun x=>kCoef (e x) (base+min t (τ x)))=
      S.indicator (fun x=>k₀ x+∫ u in (0:ℝ)..t,f x u) := by
    funext x
    by_cases hx:x∈S <;> simp [hx,he]
  rw [hEq]
  exact (((h₀.mono (ℱ.mono bot_le)).measurable.add hFint).stronglyMeasurable).indicator (ℱ.mono bot_le _ hS)

end IGBlueprint.Lib.N22_1
