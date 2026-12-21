import IGBlueprint.Lib.N4_1ReflectionOrientation
import IGBlueprint.Lib.N4_1CompositeClock
import IGBlueprint.Lib.N4_1PassiveConjugation


/-! At a surviving driver the complete actual chart maps the driver
exactly, has a positive real derivative, and its derivative-squared
is the original-to-common capacity rate. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem reflected_driver_value {R : ℂ → ℂ} {x y : ℝ}
    (hlim : Tendsto R (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ))) : reflectMapOut R (x : ℂ) = (y : ℂ) := by
  have : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (closure_mono inter_subset_right (subset_closure_ball_inter_H (x : ℂ) 1 ⟨mem_ball_self one_pos,by simp [Hbar]⟩))
  rw [reflectMapOut_of_eq _ (ofReal_im x)]
  exact hlim.limUnder_eq

theorem composite_driver_derivative {a t T : ℝ} (ha : 0 < a) {w vk : ℝ≥0 → ℝ}
    (hsep : IsSep w vk T) (ht : t ∈ Icc 0 T) {E : Set ℂ} (hE : IsHPHull E) {R : ℂ → ℂ} (hR : IsMapOut E R)
    {x y ρ : ℝ} (hρ : 0 < ρ) (hd : Disjoint (ball (x : ℂ) ρ) E)
    (hx : mobC a w vk t (w t.toNNReal : ℂ) = (x : ℂ))
    (hlim : Tendsto R (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ))) :
    let F := reflectMapOut R ∘ mobC a w vk t
    F (w t.toNNReal : ℂ) = (y : ℂ) ∧
      0 < (deriv F (w t.toNNReal)).re ∧
      deriv F (w t.toNNReal) = ((deriv F (w t.toNNReal)).re : ℂ) := by
  intro F
  have hgap := hsep.pos t ht
  have hM := mobC_hasDerivAt_driver (a := a) hgap
  have hR' := (reflectMapOut_protected hE hR hρ hd).1.differentiableAt (ball_mem_nhds _ (by positivity : 0 < ρ/2))
  have hpos := reflectMapOut_deriv_pos hE hR hρ hd
  have hRd : HasDerivAt (reflectMapOut R) (deriv (reflectMapOut R) (x : ℂ)) (mobC a w vk t (w t.toNNReal : ℂ)) := by
    rw [hx]
    exact hR'.hasDerivAt
  have h := hRd.comp _ hM
  have he : deriv F (w t.toNNReal) = (((deriv (reflectMapOut R) (x : ℂ)).re * (alpha a w vk t / gap w vk t ^ 2) : ℝ) : ℂ) := by
    change deriv (reflectMapOut R ∘ mobC a w vk t) (w t.toNNReal) = _
    rw [h.deriv,hpos.2,ofReal_mul,ofReal_re]
  refine ⟨?_,?_,?_⟩
  · change reflectMapOut R (mobC a w vk t (w t.toNNReal : ℂ)) = _
    rw [hx]
    exact reflected_driver_value hlim
  · rw [he,ofReal_re]
    exact mul_pos hpos.1 (div_pos (alpha_pos ha _ _ _) (pow_pos hgap 2))
  · rw [he,ofReal_re]

theorem composite_driver_clock {a t T : ℝ} (ha : 0 < a) {w vk : ℝ≥0 → ℝ}
    (hsep : IsSep w vk T) (ht : t ∈ Ioo 0 T) {E : Set ℂ} (hE : IsHPHull E) {R : ℂ → ℂ} (hR : IsMapOut E R)
    {x ρ : ℝ} (hρ : 0 < ρ) (hd : Disjoint (ball (x : ℂ) ρ) E)
    (hx : mobC a w vk t (w t.toNNReal : ℂ) = (x : ℂ))
    {s : ℝ → ℝ} (hclock : HasDerivAt s ((deriv (reflectMapOut R) (x : ℂ)).re ^ 2) (clk (rate a w vk) t)) :
    HasDerivAt (s ∘ clk (rate a w vk)) ((deriv (reflectMapOut R ∘ mobC a w vk t) (w t.toNNReal)).re ^ 2) t := by
  have hpos := reflectMapOut_deriv_pos hE hR hρ hd
  have hRd := (reflectMapOut_protected hE hR hρ hd).1.differentiableAt (ball_mem_nhds _ (by positivity : 0 < ρ/2))
  have h : HasDerivAt (reflectMapOut R) ((deriv (reflectMapOut R) (x : ℂ)).re : ℂ) (mobC a w vk t (w t.toNNReal : ℂ)) := by
    rw [hx]
    exact hRd.hasDerivAt.congr_deriv hpos.2
  exact (composite_target_clock_rate ha hsep ht hpos.1 h hclock).2.2

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.reflected_driver_value
#print axioms IGBlueprint.Lib.N4_1.composite_driver_derivative
#print axioms IGBlueprint.Lib.N4_1.composite_driver_clock


/-! Actual driver correspondence and actual capacity speed, with the
canonical full chart on the whole stopped capacity interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 400000 in
theorem actual_composite_driver_data {W V U : ℝ → ℝ} {a : ℝ} {vk : ℝ≥0 → ℝ} {T S : ℝ≥0}
    (hTS : T < S) (hP : PullData (fun t => W t) vk a (S : ℝ≥0∞))
    (hVeq : ∀ t ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), V t = newDrv a (fun t => W t) vk t.toNNReal)
    (hhullT : fwdHull V (clk (rate a (fun t => W t) vk) T) = Sec7.targetChange a '' fwdHull W T)
    {K : Set ℂ} (hE : ∀ t ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), IsHPHull (obstacle V K t))
    {δ : ℝ} (hδ : 0 < δ) (hd : ∀ t ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), Disjoint (ball (V t : ℂ) δ) (obstacle V K t))
    {s : ℝ → ℝ} (hlim : ∀ t ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), Tendsto (mapOut (obstacle V K t))
      (𝓝[H] (V t : ℂ)) (𝓝 (U (s t) : ℂ)))
    (hrate : ∀ t ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), ∀ ρ > 0, ∀ Rext : ℂ → ℂ,
      DifferentiableOn ℂ Rext (ball (V t : ℂ) ρ) → EqOn Rext (mapOut (obstacle V K t)) (ball (V t : ℂ) ρ ∩ H) →
      HasDerivWithinAt s ((deriv Rext (V t)).re^2) (Icc 0 (clk (rate a (fun t => W t) vk) T)) t) :
    let C := clk (rate a (fun t => W t) vk)
    let F := fun t => reflectMapOut (mapOut (obstacle V K (C t))) ∘ mobC a (fun t => W t) vk t
    (∀ t ∈ Icc 0 (T : ℝ), F t (W t : ℂ) = (U (s (C t)) : ℂ) ∧
      0 < (deriv (F t) (W t)).re ∧ deriv (F t) (W t) = ((deriv (F t) (W t)).re : ℂ)) ∧
    ∀ t ∈ Ioo 0 (T : ℝ), HasDerivAt (s ∘ C) ((deriv (F t) (W t)).re^2) t := by
  intro C F
  have hTS' : (T : ℝ≥0∞) < (S : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hTS
  have hsep := hP.sep.isSep_of_lt hTS'
  have hR := hsep.isRate hP.pos
  have hCT : MapsTo C (Icc 0 (T : ℝ)) (Icc 0 (C T)) := fun t ht =>
    ⟨hR.clk_nonneg ht,(hR.clk_le_clk ht ⟨T.coe_nonneg,le_rfl⟩).2 ht.2⟩
  have hmap : ∀ t ∈ Icc 0 (T : ℝ), mobC a (fun t => W t) vk t (W t : ℂ) = (V (C t) : ℂ) := by
    intro t ht
    have h := (actual_passive_conjugation hTS hP hVeq hhullT (t := t.toNNReal) (Real.toNNReal_le_iff_le_coe.2 ht.2)).2.1
    simpa only [Real.coe_toNNReal _ ht.1] using h
  constructor
  · intro t ht
    have h := composite_driver_derivative hP.pos hsep ht (hE _ (hCT ht)) (isMapOut_mapOut (hE _ (hCT ht))) hδ
      (hd _ (hCT ht)) (by simpa only [Real.coe_toNNReal _ ht.1] using hmap t ht) (hlim _ (hCT ht))
    simpa only [Real.coe_toNNReal _ ht.1] using h
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hCt : C t ∈ Ioo 0 (C T) := by
      refine ⟨?_,hR.strictMonoOn_clk ht' ⟨T.coe_nonneg,le_rfl⟩ ht.2⟩
      have h := hR.strictMonoOn_clk ⟨le_rfl,T.coe_nonneg⟩ ht' ht.1
      simpa only [clk_zero] using h
    let R := mapOut (obstacle V K (C t))
    have hE' := hE _ (hCT ht')
    have hR' : IsMapOut (obstacle V K (C t)) R := isMapOut_mapOut hE'
    have hRp := reflectMapOut_protected hE' hR' hδ (hd _ (hCT ht'))
    have hReq : EqOn (reflectMapOut R) R (ball (V (C t) : ℂ) (δ/2) ∩ H) := fun z hz => reflectMapOut_of_pos R hz.2
    have hclock := (hrate _ (hCT ht') (δ/2) (by positivity) (reflectMapOut R) hRp.1 hReq).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds hCt.1 hCt.2) Ioo_subset_Icc_self)
    have h := composite_driver_clock hP.pos hsep ht hE' hR' hδ (hd _ (hCT ht'))
      (by simpa only [Real.coe_toNNReal _ ht.1.le] using hmap t ht') hclock
    simpa only [Real.coe_toNNReal _ ht.1.le] using h

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.actual_composite_driver_data
