import InteractingSLE.Spec.Zhan.TargetChangeProcessBrownianMart
import IGBlueprint.Lib.N4_1PassiveRead

/-! The passive Möbius coefficients at a fixed time are observations
of the original driver and surviving passive read up to that time.
The joint-time measurability is taken on the protected event. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
open InteractingSLE Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem measurable_past_indicator {Ω : Type} [MeasurableSpace Ω] {G : Set Ω} {Y : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} (hm : ∀ t ≤ T, Measurable (G.indicator (Y t)))
    (hc : ∀ ω ∈ G, ContinuousOn (fun t => Y t ω) (Iic T)) {t : ℝ≥0} (ht : t ≤ T) :
    StronglyMeasurable (fun p : Iic t × Ω => G.indicator (Y p.1) p.2) := by
  classical
  have he : Continuous fun p : Iic t => (p.1 : ℝ≥0) := continuous_subtype_val
  have htime : ∀ ω, Continuous (fun p : Iic t => G.indicator (Y p) ω) := by
    intro ω
    by_cases hω : ω ∈ G
    · simpa only [indicator_of_mem hω,Function.comp_def] using (hc ω hω).comp_continuous he (fun p => (p.2.trans ht))
    · simp only [indicator_of_notMem hω]; exact continuous_const
  exact (measurable_uncurry_of_continuous_of_measurable htime (fun p => hm p (p.2.trans ht))).stronglyMeasurable

theorem measurable_passive_coefficients {Ω : Type} [MeasurableSpace Ω] {G : Set Ω} (hG : MeasurableSet G)
    {W V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hW : ∀ t ≤ T, Measurable (G.indicator (W t)))
    (hV : ∀ t ≤ T, Measurable (G.indicator (V t)))
    (hsep : ∀ ω ∈ G, IsSep (W · ω) (V · ω) (T : ℝ)) (a : ℝ) :
    (∀ t ≤ T, Measurable (G.indicator fun ω => alpha a (W · ω) (V · ω) t)) ∧
    (∀ t ≤ T, Measurable (G.indicator fun ω => beta a (W · ω) (V · ω) t)) := by
  classical
  have hWc : ∀ ω ∈ G, ContinuousOn (W · ω) (Iic T) := by
    intro ω hω
    have h := (hsep ω hω).cont_w.comp NNReal.continuous_coe.continuousOn
      (fun t ht => ⟨t.coe_nonneg,by exact_mod_cast ht⟩)
    exact h.congr fun t ht => by simp
  have hVc : ∀ ω ∈ G, ContinuousOn (V · ω) (Iic T) := by
    intro ω hω
    have h := (hsep ω hω).cont_vk.comp NNReal.continuous_coe.continuousOn
      (fun t ht => ⟨t.coe_nonneg,by exact_mod_cast ht⟩)
    exact h.congr fun t ht => by simp
  let W' := fun t => G.indicator (W t)
  let V' := fun t => G.indicator (V t)
  have hα : ∀ t ≤ T, Measurable (G.indicator fun ω => alpha a (W · ω) (V · ω) t) := by
    intro t ht
    have h := stronglyMeasurable_integral_comp₂_aux t (f₁ := W') (f₂ := V') (measurable_past_indicator hW hWc ht)
      (measurable_past_indicator hV hVc ht) (g := fun p : ℝ × ℝ => ((p.2-p.1)^2)⁻¹) (by fun_prop)
    have hm : Measurable (fun ω => a * Real.exp (-2 * ∫ u in (0 : ℝ)..t, ((V' u.toNNReal ω - W' u.toNNReal ω)^2)⁻¹)) :=
      measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul h.measurable))
    convert hm.indicator hG using 1
    funext ω
    by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω,alpha,W',V',gap]
    · simp only [indicator_of_notMem hω]
  have hαc : ∀ ω ∈ G, ContinuousOn (fun t : ℝ≥0 => alpha a (W · ω) (V · ω) t) (Iic T) := by
    intro ω hω
    exact (hsep ω hω).continuousOn_alpha.comp NNReal.continuous_coe.continuousOn
      (fun t ht => ⟨t.coe_nonneg,by exact_mod_cast ht⟩)
  refine ⟨hα,?_⟩
  intro t ht
  let D := fun s ω => V s ω - W s ω
  have hDm : ∀ s ≤ T, Measurable (G.indicator (D s)) := by
    intro s hs
    convert (hV s hs).sub (hW s hs) using 1
    funext ω
    by_cases hω : ω ∈ G <;> simp [D,hω,Pi.sub_apply]
  have hDc : ∀ ω ∈ G, ContinuousOn (D · ω) (Iic T) := fun ω hω => (hVc ω hω).sub (hWc ω hω)
  have h := stronglyMeasurable_integral_comp₂_aux t (f₁ := fun s => G.indicator (fun ω => alpha a (W · ω) (V · ω) s)) (f₂ := fun s => G.indicator (D s)) (measurable_past_indicator hα hαc ht)
    (measurable_past_indicator hDm hDc ht) (g := fun p : ℝ × ℝ => p.1 / p.2^3) (by fun_prop)
  have hm : Measurable (fun ω => -1 - 2 * ∫ u in (0 : ℝ)..t,
      G.indicator (fun ω => alpha a (W · ω) (V · ω) u.toNNReal) ω / G.indicator (D u.toNNReal) ω ^ 3) :=
    measurable_const.sub (measurable_const.mul h.measurable)
  convert hm.indicator hG using 1
  funext ω
  by_cases hω : ω ∈ G
  · simp only [indicator_of_mem hω,beta,D,gap]
    refine congrArg (fun r : ℝ => -1 - 2*r) ?_
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le t.coe_nonneg] at hu
    rw [Real.coe_toNNReal _ hu.1]
  · simp only [indicator_of_notMem hω]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.measurable_past_indicator
#print axioms IGBlueprint.Lib.N4_1.measurable_passive_coefficients
