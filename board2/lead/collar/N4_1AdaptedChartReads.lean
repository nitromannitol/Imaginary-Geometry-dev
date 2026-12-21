import IGBlueprint.Lib.N4_1PassiveAdapted
import IGBlueprint.Lib.N4_1ReflectedMapOutMeas
import IGBlueprint.Lib.N4_1CompositeDerivatives

/-! At a protected original real position, the complete chart value,
slope and curvature are measurable at the original capacity time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory ProbabilityTheory
open scoped NNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 400000 in
theorem adapted_composite_reads {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W) (hWc : ∀ ω, Continuous (W · ω))
    {t : ℝ≥0} {G : Set Ω} (hG : MeasurableSet[𝓕 t] G) (a : ℝ)
    (hsep : ∀ ω ∈ G, IsSep (W · ω) (passiveRead a (W · ω)) t)
    {E : Ω → Set ℂ} (hE : ∀ ω ∈ G, IsHPHull (E ω))
    (hdom : ∀ z : ℂ, MeasurableSet[𝓕 t] {ω | ω ∈ G ∧ z ∈ H \ E ω})
    (hder : ∀ (k : ℕ) (z : ℂ), Measurable[𝓕 t] ({ω | ω ∈ G ∧ z ∈ H \ E ω}.indicator fun ω => deriv^[k] (mapOut (E ω)) z))
    {q : Ω → ℝ} (hq : Measurable[𝓕 t] (G.indicator fun ω => (q ω : ℂ)))
    (hqne : ∀ ω ∈ G, q ω ≠ passiveRead a (W · ω) t)
    (hclear : ∀ ω ∈ G, ∃ δ > 0, Disjoint (ball (mobC a (W · ω) (passiveRead a (W · ω)) t (q ω : ℂ)) δ) (E ω)) :
    let F := fun ω => reflectMapOut (mapOut (E ω)) ∘ mobC a (W · ω) (passiveRead a (W · ω)) t
    Measurable[𝓕 t] (G.indicator fun ω => F ω (q ω : ℂ)) ∧
    Measurable[𝓕 t] (G.indicator fun ω => deriv (F ω) (q ω : ℂ)) ∧
    Measurable[𝓕 t] (G.indicator fun ω => deriv (deriv (F ω)) (q ω : ℂ)) := by
  intro F
  classical
  let V := fun s ω => passiveRead a (W · ω) s
  let M := fun ω => mobC a (W · ω) (V · ω) t
  let R := fun ω => reflectMapOut (mapOut (E ω))
  let x := fun ω => (M ω (q ω : ℂ)).re
  have hx : ∀ ω, (x ω : ℂ) = M ω (q ω : ℂ) := by intro ω; simp [x,M,mobC_ofReal]
  letI : MeasurableSpace Ω := 𝓕 t
  have hxm : Measurable (G.indicator fun ω => (x ω : ℂ)) := by
    simpa only [hx,V,M] using adapted_passive_mobC_eval hW hWc hG a hsep hq
  have hxd : ∀ ω ∈ G, ∃ δ > 0, Disjoint (ball (x ω : ℂ) δ) (E ω) := by
    simpa only [hx,V,M] using hclear
  have hR0 : Measurable (G.indicator fun ω => R ω (x ω : ℂ)) :=
    measurable_reflected_mapOut hG hE hdom hder hxm hxd 0
  have hR1 : Measurable (G.indicator fun ω => deriv (R ω) (x ω : ℂ)) :=
    measurable_reflected_mapOut hG hE hdom hder hxm hxd 1
  have hR2 : Measurable (G.indicator fun ω => deriv (deriv (R ω)) (x ω : ℂ)) :=
    measurable_reflected_mapOut hG hE hdom hder hxm hxd 2
  have hV := passiveRead_adapted hW hWc a
  have hWm : ∀ s ≤ t, Measurable (G.indicator (W s)) := fun s hs => ((hW s).mono (𝓕.mono hs) le_rfl).indicator hG
  have hVm : ∀ s ≤ t, Measurable (G.indicator (V s)) := fun s hs => ((hV s).mono (𝓕.mono hs) le_rfl).indicator hG
  obtain ⟨hα,-⟩ := measurable_passive_coefficients hG hWm hVm hsep a
  let α := G.indicator fun ω => alpha a (W · ω) (V · ω) t
  let v := G.indicator (V t)
  let q' := G.indicator fun ω => (q ω : ℂ)
  let b := fun ω => (α ω : ℂ)/((v ω : ℂ)-q' ω)^2
  let c := fun ω => 2*(α ω : ℂ)/((v ω : ℂ)-q' ω)^3
  have hden : Measurable (fun ω => (v ω : ℂ)-q' ω) := (measurable_ofReal.comp (hVm t le_rfl)).sub hq
  have hα' : Measurable (fun ω => (α ω : ℂ)) := measurable_ofReal.comp (hα t le_rfl)
  have hb : Measurable b := hα'.div (hden.pow_const 2)
  have hc : Measurable c := (measurable_const.mul hα').div (hden.pow_const 3)
  have hf : ∀ ω ∈ G, deriv (F ω) (q ω : ℂ) = deriv (R ω) (x ω : ℂ)*b ω ∧
      deriv (deriv (F ω)) (q ω : ℂ) = deriv (deriv (R ω)) (x ω : ℂ)*b ω^2 + deriv (R ω) (x ω : ℂ)*c ω := by
    intro ω hω
    obtain ⟨δ,hδ,hd⟩ := hxd ω hω
    have hR := (reflectMapOut_protected (hE ω hω) (ConformalImage.isMapOut_mapOut (hE ω hω)) hδ hd).1
    have hqne' : (q ω : ℂ) ≠ (V t ω : ℂ) := fun e => hqne ω hω (Complex.ofReal_injective e)
    have hqne'' : (q ω : ℂ) ≠ (V (t : ℝ).toNNReal ω : ℂ) := by simpa only [Real.toNNReal_coe] using hqne'
    have h := composite_spatial_derivatives (a := a) (w := (W · ω)) (vk := (V · ω)) (t := t) hqne'' isOpen_ball hR
      (show M ω (q ω : ℂ) ∈ ball (x ω : ℂ) (δ/2) by rw [← hx]; exact mem_ball_self (by positivity))
    have hb' : b ω = (alpha a (W · ω) (V · ω) t : ℂ) / ((V t ω : ℂ) - (q ω : ℂ))^2 := by
      simp only [b,α,v,q',indicator_of_mem hω]
    have hc' : c ω = 2 * (alpha a (W · ω) (V · ω) t : ℂ) / ((V t ω : ℂ) - (q ω : ℂ))^3 := by
      simp only [c,α,v,q',indicator_of_mem hω]
    rw [hb',hc',hx]
    simpa only [Real.toNNReal_coe] using h
  refine ⟨?_,?_,?_⟩
  · convert hR0 using 1
    funext ω
    by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω,hx]
      rfl
    · simp only [indicator_of_notMem hω]
  · convert hR1.mul hb using 1
    funext ω
    by_cases hω : ω ∈ G
    · simpa only [indicator_of_mem hω,Pi.mul_apply] using (hf ω hω).1
    · simp only [indicator_of_notMem hω,Pi.mul_apply,zero_mul]
  · convert (hR2.mul (hb.pow_const 2)).add (hR1.mul hc) using 1
    funext ω
    by_cases hω : ω ∈ G
    · simpa only [indicator_of_mem hω,Pi.mul_apply,Pi.add_apply,Pi.pow_apply] using (hf ω hω).2
    · simp only [indicator_of_notMem hω,Pi.mul_apply,Pi.add_apply,zero_mul,add_zero]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.adapted_composite_reads
