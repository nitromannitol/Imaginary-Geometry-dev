import IGBlueprint.Lib.N4_1PassiveCoeffMeas
import IGBlueprint.Lib.N4_1ImageMapOutMeas
import IGBlueprint.Lib.N4_1CanonicalReflection
import InteractingSLE.Spec.ZhanGT4.FrozenMeas
import IGBlueprint.Lib.N4_1PassiveChart
import InteractingSLE.Spec.ZhanGT4.TwoTime2Flow

/-! The passive rechart, and the images of fixed points of the remote
hull under that rechart, are observations in the original filtration. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory ProbabilityTheory
open scoped NNReal
open InteractingSLE QuantumZipper Zhan.Retarget ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem adapted_passive_mobC_eval {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W) (hWc : ∀ ω, Continuous (W · ω))
    {t : ℝ≥0} {G : Set Ω} (hG : MeasurableSet[𝓕 t] G) (a : ℝ)
    (hsep : ∀ ω ∈ G, IsSep (W · ω) (passiveRead a (W · ω)) t)
    {q : Ω → ℂ} (hq : Measurable[𝓕 t] (G.indicator q)) :
    Measurable[𝓕 t] (G.indicator fun ω => mobC a (W · ω) (passiveRead a (W · ω)) t (q ω)) := by
  classical
  let V := fun s ω => passiveRead a (W · ω) s
  have hV := passiveRead_adapted hW hWc a
  letI : MeasurableSpace Ω := 𝓕 t
  have hWm : ∀ s ≤ t, Measurable (G.indicator (W s)) := fun s hs => ((hW s).mono (𝓕.mono hs) le_rfl).indicator hG
  have hVm : ∀ s ≤ t, Measurable (G.indicator (V s)) := fun s hs => ((hV s).mono (𝓕.mono hs) le_rfl).indicator hG
  obtain ⟨hα,hβ⟩ := measurable_passive_coefficients hG hWm hVm hsep a
  let α := G.indicator fun ω => alpha a (W · ω) (V · ω) t
  let β := G.indicator fun ω => beta a (W · ω) (V · ω) t
  let v := G.indicator (V t)
  let z := G.indicator q
  have hm : Measurable (fun ω => (β ω : ℂ) + (α ω : ℂ) / ((v ω : ℂ) - z ω)) :=
    (measurable_ofReal.comp (hβ t le_rfl)).add ((measurable_ofReal.comp (hα t le_rfl)).div
      ((measurable_ofReal.comp (hVm t le_rfl)).sub hq))
  convert hm.indicator hG using 1
  funext ω
  by_cases hω : ω ∈ G
  · simp only [indicator_of_mem hω,α,β,v,z,V,mobC,Real.toNNReal_coe]
  · simp only [indicator_of_notMem hω]

theorem adapted_passive_obstacle_point {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W) (hWc : ∀ ω, Continuous (W · ω))
    {t : ℝ≥0} {G : Set Ω} (hG : MeasurableSet[𝓕 t] G) {a : ℝ} (ha : 0 < a)
    (hsep : ∀ ω ∈ G, IsSep (W · ω) (passiveRead a (W · ω)) t) {z : ℂ} (hz : z ∈ H) :
    Measurable[𝓕 t] (G.indicator fun ω => mobC a (W · ω) (passiveRead a (W · ω)) t
      (gmap (fun s : ℝ => W s.toNNReal ω) t (Sec7.targetChangeInv a z))) := by
  apply adapted_passive_mobC_eval hW hWc hG a hsep
  have hz' := Sec7.targetChangeInv_mem_H ha hz
  have hm := ((ZhanGT4.measurable_fwdMap_of_adapted hW hWc t hz').add
    (Complex.measurable_ofReal.comp (hW t))).indicator hG
  convert hm using 1
  funext ω
  by_cases hω : ω ∈ G <;> simp [gmap,hω,Pi.add_apply,Function.comp_apply]

end IGBlueprint.Lib.N4_1


/-! At an adapted protected real point, every reflected map-out
derivative is measurable by the forward limit of the measurable
interior derivatives. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem measurable_reflected_mapOut {Ω : Type} [MeasurableSpace Ω] {G : Set Ω} (hG : MeasurableSet G)
    {E : Ω → Set ℂ} (hE : ∀ ω ∈ G, IsHPHull (E ω))
    (hdom : ∀ z : ℂ, MeasurableSet {ω | ω ∈ G ∧ z ∈ H \ E ω})
    (hder : ∀ (k : ℕ) (z : ℂ), Measurable ({ω | ω ∈ G ∧ z ∈ H \ E ω}.indicator fun ω => deriv^[k] (mapOut (E ω)) z))
    {q : Ω → ℝ} (hq : Measurable (G.indicator fun ω => (q ω : ℂ)))
    (hd : ∀ ω ∈ G, ∃ δ > 0, Disjoint (ball (q ω : ℂ) δ) (E ω)) (k : ℕ) :
    Measurable (G.indicator fun ω => deriv^[k] (reflectMapOut (mapOut (E ω))) (q ω : ℂ)) := by
  apply ZhanGT4.measurable_indicator_of_tendsto' hG (D := fun ω => H \ E ω)
    (f := fun ω => deriv^[k] (mapOut (E ω))) (q := fun ω => (q ω : ℂ))
    (fun ω hω => (hE ω hω).2.2.1) hdom (hder k) hq
  · intro ω hω
    obtain ⟨δ,hδ,hdisj⟩ := hd ω hω
    exact closure_mono (ball_half_inter_H_subset hdisj)
      (subset_closure_ball_inter_H (q ω : ℂ) (δ/2) ⟨mem_ball_self (by positivity),by simp [Hbar]⟩)
  · intro ω hω
    obtain ⟨δ,hδ,hdisj⟩ := hd ω hω
    let R := mapOut (E ω)
    let F := reflectMapOut R
    let B := ball (q ω : ℂ) (δ/2)
    have hR : IsMapOut (E ω) R := ConformalImage.isMapOut_mapOut (hE ω hω)
    have hF : DifferentiableOn ℂ F B := (reflectMapOut_protected (hE ω hω) hR hδ hdisj).1
    have hBc : (q ω : ℂ) ∈ B := mem_ball_self (by positivity)
    have hFc := (ZhanGT4.differentiableOn_iterate_deriv hF isOpen_ball k).continuousOn.continuousAt (isOpen_ball.mem_nhds hBc)
    have ht : Tendsto (deriv^[k] F) (𝓝[H \ E ω] (q ω : ℂ)) (𝓝 (deriv^[k] F (q ω : ℂ))) :=
      hFc.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hBc),self_mem_nhdsWithin] with z hz hzD
    have hzB : z ∈ B ∩ H := ⟨hz,hzD.1⟩
    have he : F =ᶠ[𝓝 z] R := by
      filter_upwards [(isOpen_ball.inter QuantumZipper.isOpen_H).mem_nhds hzB] with w hw
      exact reflectMapOut_of_pos R hw.2
    exact ZhanGT4.eventuallyEq_iterate_deriv he k |>.eq_of_nhds

end IGBlueprint.Lib.N4_1


/-! The first two derivatives of the complete chart are explicit
functions of the passive Möbius coefficients and the first two
reflected map-out derivatives. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal
open InteractingSLE Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem mobC_deriv_hasDerivAt {a t : ℝ} {w vk : ℝ≥0 → ℝ} {z : ℂ}
    (hz : z ≠ (vk t.toNNReal : ℂ)) :
    HasDerivAt (deriv (mobC a w vk t)) (2 * (alpha a w vk t : ℂ) / ((vk t.toNNReal : ℂ)-z)^3) z := by
  have h := ZhanGT4.hasDerivAt_const_div_pow (alpha a w vk t : ℂ) 1
    ((hasDerivAt_const z (vk t.toNNReal : ℂ)).sub (hasDerivAt_id' z)) (sub_ne_zero.2 hz.symm)
  have he : deriv (mobC a w vk t) =ᶠ[𝓝 z] (fun q => (alpha a w vk t : ℂ) / ((vk t.toNNReal : ℂ)-q)^2) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ ({(vk t.toNNReal : ℂ)}ᶜ) from hz)] with q hq
    exact (mobC_hasDerivAt hq).deriv
  apply (h.congr_of_eventuallyEq he).congr_deriv
  simp only [Pi.sub_apply,zero_sub,mul_neg,neg_neg,Nat.cast_one]
  ring

theorem composite_spatial_derivatives {a t : ℝ} {w vk : ℝ≥0 → ℝ} {z : ℂ}
    (hz : z ≠ (vk t.toNNReal : ℂ)) {D : Set ℂ} (hD : IsOpen D) {R : ℂ → ℂ}
    (hR : DifferentiableOn ℂ R D) (hm : mobC a w vk t z ∈ D) :
    let M := mobC a w vk t
    let F := R ∘ M
    let b := (alpha a w vk t : ℂ)/((vk t.toNNReal : ℂ)-z)^2
    let c := 2*(alpha a w vk t : ℂ)/((vk t.toNNReal : ℂ)-z)^3
    deriv F z = deriv R (M z)*b ∧
    deriv (deriv F) z = deriv (deriv R) (M z)*b^2+deriv R (M z)*c := by
  intro M F b c
  have hM : HasDerivAt M b z := mobC_hasDerivAt hz
  have hM' : HasDerivAt (deriv M) c z := mobC_deriv_hasDerivAt hz
  have hRd := (hR.differentiableAt (hD.mem_nhds hm)).hasDerivAt
  have hRdd := ((hR.deriv hD).differentiableAt (hD.mem_nhds hm)).hasDerivAt
  have heq : deriv F =ᶠ[𝓝 z] (fun q => deriv R (M q)*deriv M q) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ ({(vk t.toNNReal : ℂ)}ᶜ) from hz),
      hM.continuousAt.tendsto.eventually (hD.mem_nhds hm)] with q hq hMq
    exact ((hR.differentiableAt (hD.mem_nhds hMq)).hasDerivAt.comp q (mobC_hasDerivAt hq)).deriv.trans
      (congrArg (fun x => deriv R (M q)*x) (mobC_hasDerivAt hq).deriv.symm)
  refine ⟨(hRd.comp z hM).deriv,?_⟩
  have h := ((hRdd.comp z hM).mul hM').congr_of_eventuallyEq heq
  rw [h.deriv,hM.deriv]
  simp only [Function.comp_apply]
  change deriv (deriv R) (M z) * b * b + deriv R (M z) * c = _
  ring

end IGBlueprint.Lib.N4_1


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
