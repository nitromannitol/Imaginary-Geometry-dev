import IGBlueprint.Lib.N22_1RelativeSlope
import IGBlueprint.Lib.N22_1RelativeChartRead

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib Semimart

/-- The mixed stopped bracket is an adapted integral of the observed
absolute driver and the stopped clock. -/
theorem stopped_bracket_read {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {T : Ω→ℝ≥0}
    (hℓ : ∀ t,Measurable[F t] (fun x=>min t (T x)))
    {U : ℝ≥0→Ω→ℝ} (hU : StronglyAdapted F U) (hUc : ∀ x,Continuous (U · x))
    {E : Set Ω} (hE : MeasurableSet[F 0] E) (s C : ℝ) :
    let d (u : ℝ) (x : Ω) : Fin 3→ℝ :=
      ![1,Real.exp (s+u)*Real.cos (U u.toNNReal x)*C,
        -Real.exp (s+u)*Real.sin (U u.toNNReal x)*C]
    let a (i j : Fin 3) (u : ℝ) (x : Ω) :=
      if x∈E ∧ u∈Icc 0 (T x:ℝ) then d u x i*d u x j else 0
    ∀ i j,StronglyAdapted F (fun t x=>Semimart.Ab a i j t x) := by
  intro d a i j t
  let f (x : Ω) (u : ℝ) :=
    if x∈E ∧ u∈Icc 0 ((min t (T x):ℝ≥0):ℝ) then
      let v : Fin 3→ℝ := ![1,Real.exp (s+u)*Real.cos (U (min u.toNNReal t) x)*C,
        -Real.exp (s+u)*Real.sin (U (min u.toNNReal t) x)*C]
      v i*v j else 0
  have hUm : @Measurable (Ω×ℝ) ℝ (@Prod.instMeasurableSpace Ω ℝ (F t) inferInstance) _
      (fun z=>U (min z.2.toNNReal t) z.1) := by
    exact (measurable_uncurry_of_continuous_of_measurable
      (fun x=>(hUc x).comp (continuous_real_toNNReal.min continuous_const))
      (fun u=>((hU (min u.toNNReal t)).measurable.mono (F.mono (min_le_right _ _)) le_rfl))).comp measurable_swap
  letI : MeasurableSpace Ω := F t
  have hv (k : Fin 3) : Measurable (fun z : Ω×ℝ=>
      (![1,Real.exp (s+z.2)*Real.cos (U (min z.2.toNNReal t) z.1)*C,
        -Real.exp (s+z.2)*Real.sin (U (min z.2.toNNReal t) z.1)*C] : Fin 3→ℝ) k) := by
    fin_cases k
    · exact measurable_const
    · exact ((Real.measurable_exp.comp (measurable_const.add measurable_snd)).mul
        (Real.continuous_cos.measurable.comp hUm)).mul_const _
    · exact ((Real.measurable_exp.comp (measurable_const.add measurable_snd)).neg.mul
        (Real.continuous_sin.measurable.comp hUm)).mul_const _
  have hCond : MeasurableSet {z : Ω×ℝ| z.1∈E ∧ z.2∈Icc 0 ((min t (T z.1):ℝ≥0):ℝ)} := by
    refine (measurable_fst (F.mono bot_le _ hE)).inter ?_
    exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd ((NNReal.continuous_coe.measurable.comp (hℓ t)).comp measurable_fst))
  have hFm : Measurable (Function.uncurry f) := Measurable.ite hCond ((hv i).mul (hv j)) measurable_const
  have hIntegral : Measurable (fun x=>∫ u in (0:ℝ)..(t:ℝ),f x u) := by
    have he : (fun x=>∫ u in (0:ℝ)..(t:ℝ),f x u)=(fun x=>∫ u in Ioc 0 (t:ℝ),f x u) := by
      funext x
      exact intervalIntegral.integral_of_le t.2
    rw [he]
    exact (hFm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 (t:ℝ)))).measurable
  have hEq : (fun x=>Semimart.Ab a i j t x)=fun x=>∫ u in (0:ℝ)..t,f x u := by
    funext x
    unfold Semimart.Ab
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u∈Icc (0:ℝ) (t:ℝ) := (uIcc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)) ▸ hu

    have hu₁ : u.toNNReal≤t := Real.toNNReal_le_iff_le_coe.2 hu'.2
    have he : u∈Icc 0 ((min t (T x):ℝ≥0):ℝ) ↔ u∈Icc 0 (T x:ℝ) := by
      rw [NNReal.coe_min,mem_Icc,le_min_iff,mem_Icc]
      exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,hu'.2,h.2⟩⟩
    simp only [a,d,f,he,min_eq_left hu₁]
  change StronglyMeasurable (fun x=>Semimart.Ab a i j t x)
  rw [hEq]
  exact hIntegral.stronglyMeasurable

end IGBlueprint.Lib.N22_1
