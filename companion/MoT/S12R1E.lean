import Mathlib.Analysis.Complex.OpenMapping
import MoT.S12R1D

/-!
# 12-R1, part E: vertical lines by rotation, Morera in a disk, translation, injectivity
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex MeasureTheory Metric QuantumZipper.JS
open scoped ENNReal

namespace MoT.S12R1

variable {R : ℝ}

/-- A chart multiplied by `-i` is a chart. -/
lemma isShadowChart_rot {a b : ℝ} {N : Set ℂ} {F : ℂ → ℂ} (h : IsShadowChart a b N F) :
    IsShadowChart a b N (fun z => -I * F z) where
  lt := h.lt
  isOpen := h.isOpen
  base_subset := h.base_subset
  cont := continuousOn_const.mul h.cont
  holo := h.holo.const_mul _
  inj := fun z hz w hw hzw => h.inj hz hw (mul_left_cancel₀ (by simp) hzw)
  mapsTo := by
    rintro z hz ⟨x, hx, hxz⟩
    exact h.mapsTo hz ⟨x, hx, mul_left_cancel₀ (by simp : -I ≠ 0) hxz⟩
  decay := by
    have hiso : Isometry fun w : ℂ => -I * w :=
      Isometry.of_dist_eq fun z w => by
        rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]; simp
    have hdi : ∀ X : Set ℂ, diam ((fun z => -I * F z) '' X) = diam (F '' X) := fun X => by
      rw [← hiso.diam_image (F '' X), image_image]
    simpa only [hdi] using h.decay

lemma I_mul_neg_I (w : ℂ) : I * (-I * w) = w := by
  rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]

/-- **Almost every vertical line.** -/
theorem ae_line_vert {N U : Set ℂ} {F S : ℂ → ℂ} (h : IsShadowChart (-R) R N F) (hR : 0 < R)
    (hU : IsOpen U) (hS : ContinuousOn S U)
    (hd : DifferentiableOn ℂ S (U \ F '' base (-R) R)) (hi : InjOn S (U \ F '' base (-R) R))
    {z₀ : ℂ} {r : ℝ} (hr0 : 0 < r) (hr : closedBall z₀ (2 * r) ⊆ U) :
    ∀ᵐ x : ℝ, ∀ p q : ℝ, (∀ t ∈ uIcc p q, (x : ℂ) + t * I ∈ closedBall z₀ r) →
      S (x + q * I) - S (x + p * I) =
        I * ∫ t in p..q, (closedBall z₀ r \ F '' base (-R) R).indicator (deriv S) (x + t * I) := by
  set A := F '' base (-R) R with hA
  have hcI : Continuous fun w : ℂ => I * w := continuous_const.mul continuous_id
  have hA' : ∀ w, w ∈ (fun z => -I * F z) '' base (-R) R ↔ I * w ∈ A := by
    intro w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (I_mul_neg_I _).symm⟩
    · rintro ⟨x, hx, hxw⟩
      refine ⟨x, hx, ?_⟩
      dsimp only
      rw [hxw, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have hball : ∀ ρ w, w ∈ closedBall (-I * z₀) ρ ↔ I * w ∈ closedBall z₀ ρ := by
    intro ρ w
    rw [mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm,
      show I * w - z₀ = I * (w - -I * z₀) by rw [mul_sub, I_mul_neg_I], norm_mul, norm_I, one_mul]
  have hmaps : MapsTo (fun w : ℂ => I * w)
      ((fun w => I * w) ⁻¹' U \ (fun z => -I * F z) '' base (-R) R) (U \ A) :=
    fun w hw => ⟨hw.1, fun hwA => hw.2 ((hA' w).2 hwA)⟩
  have hrot := ae_line (isShadowChart_rot h) hR (U := (fun w => I * w) ⁻¹' U)
    (S := fun w => S (I * w)) (hU.preimage hcI) (hS.comp hcI.continuousOn fun _ hw => hw)
    (hd.comp ((differentiable_id.const_mul I).differentiableOn) hmaps)
    (hi.comp (fun w _ w' _ hww => mul_left_cancel₀ I_ne_zero hww) hmaps)
    (z₀ := -I * z₀) hr0 (fun w hw => hr ((hball _ w).1 hw))
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hrot
  filter_upwards [hneg] with x hx p q hpq
  have hpt : ∀ t : ℝ, I * ((t : ℂ) + ((-x : ℝ) : ℂ) * I) = (x : ℂ) + t * I := by
    intro t
    push_cast
    linear_combination (-(x : ℂ)) * I_mul_I
  have h1 := hx p q (fun t ht => (hball r _).2 (by rw [hpt]; exact hpq t ht))
  simp only [hpt] at h1
  rw [h1, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  by_cases hm : (x : ℂ) + t * I ∈ closedBall z₀ r \ A
  · have hm' : (t : ℂ) + ((-x : ℝ) : ℂ) * I ∈
        closedBall (-I * z₀) r \ (fun z => -I * F z) '' base (-R) R := by
      refine ⟨(hball r _).2 (by rw [hpt]; exact hm.1), fun hc => hm.2 ?_⟩
      rw [← hpt]; exact (hA' _).1 hc
    rw [indicator_of_mem hm, indicator_of_mem hm', deriv_comp_mul_left, hpt, smul_eq_mul]
  · have hm' : (t : ℂ) + ((-x : ℝ) : ℂ) * I ∉
        closedBall (-I * z₀) r \ (fun z => -I * F z) '' base (-R) R := fun hc => hm (by
      rw [← hpt]
      exact ⟨(hball r _).1 hc.1, fun hcA => hc.2 ((hA' _).2 hcA)⟩)
    rw [indicator_of_notMem hm, indicator_of_notMem hm', mul_zero]

/-- **Morera in a disk**: the line identities on almost every horizontal and vertical line give
holomorphy. -/
theorem differentiableOn_ball_of_lines {S G : ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hS : ContinuousOn S (closedBall z₀ r)) (hG : Integrable G)
    (hh : ∀ᵐ y : ℝ, ∀ p q : ℝ, (∀ t ∈ uIcc p q, (t : ℂ) + y * I ∈ closedBall z₀ r) →
      S (q + y * I) - S (p + y * I) = ∫ t in p..q, G (t + y * I))
    (hv : ∀ᵐ x : ℝ, ∀ p q : ℝ, (∀ t ∈ uIcc p q, (x : ℂ) + t * I ∈ closedBall z₀ r) →
      S (x + q * I) - S (x + p * I) = I * ∫ t in p..q, G (x + t * I)) :
    DifferentiableOn ℂ S (ball z₀ r) := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_ball).1
    ⟨fun z w hzw => ?_, hS.mono ball_subset_closedBall⟩
  rw [eq_neg_iff_add_eq_zero, wedgeIntegral_add_wedgeIntegral_eq]
  have hmem : ∀ x ∈ uIcc z.re w.re, ∀ y ∈ uIcc z.im w.im, (x : ℂ) + y * I ∈ closedBall z₀ r :=
    fun x hx y hy => ball_subset_closedBall (hzw (by
      rw [Rectangle, mem_reProdIm, re_ofReal_add_mul_I, im_ofReal_add_mul_I]; exact ⟨hx, hy⟩))
  have hcH : ∀ y ∈ uIcc z.im w.im,
      IntervalIntegrable (fun x : ℝ => S (x + y * I)) volume z.re w.re := fun y hy =>
    (hS.comp (by fun_prop) fun x hx => hmem x hx y hy).intervalIntegrable
  have hcV : ∀ x ∈ uIcc z.re w.re,
      IntervalIntegrable (fun y : ℝ => S (x + y * I)) volume z.im w.im := fun x hx =>
    (hS.comp (by fun_prop) fun y hy => hmem x hx y hy).intervalIntegrable
  have H1 : (∫ x : ℝ in z.re..w.re, S (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, S (x + w.im * I)) =
      -(I * ∫ x : ℝ in z.re..w.re, ∫ y : ℝ in z.im..w.im, G (x + y * I)) := by
    rw [← intervalIntegral.integral_sub (hcH _ left_mem_uIcc) (hcH _ right_mem_uIcc),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae (hv.mono fun x hx hxI => ?_)
    rw [← hx z.im w.im fun t ht => hmem x (uIoc_subset_uIcc hxI) t ht]
    ring
  have H2 : I • (∫ y : ℝ in z.im..w.im, S (w.re + y * I)) -
      I • (∫ y : ℝ in z.im..w.im, S (z.re + y * I)) =
      I * ∫ y : ℝ in z.im..w.im, ∫ x : ℝ in z.re..w.re, G (x + y * I) := by
    rw [smul_eq_mul, smul_eq_mul, ← mul_sub,
      ← intervalIntegral.integral_sub (hcV _ right_mem_uIcc) (hcV _ left_mem_uIcc)]
    congr 1
    exact intervalIntegral.integral_congr_ae (hh.mono fun y hy hyI =>
      hy z.re w.re fun t ht => hmem t ht y (uIoc_subset_uIcc hyI))
  rw [add_sub_assoc, H1, H2, intervalIntegral_intervalIntegral_swap
    (F := fun x y => G (x + y * I))
    (integrableOn_uIoc_prod_of_locallyIntegrable hG.locallyIntegrable _ _ _ _)]
  ring

/-- Holomorphy, for charts over `[-R, R]`. -/
theorem differentiableOn_of_centred {N U : Set ℂ} {F S : ℂ → ℂ} (h : IsShadowChart (-R) R N F)
    (hU : IsOpen U) (hS : ContinuousOn S U)
    (hd : DifferentiableOn ℂ S (U \ F '' base (-R) R)) (hi : InjOn S (U \ F '' base (-R) R)) :
    DifferentiableOn ℂ S U := by
  have hR : 0 < R := by have := h.lt; linarith
  have hAc : IsClosed (F '' base (-R) R) := ((isCompact_Icc.image
    continuous_ofReal).image_of_continuousOn (h.cont.mono subset_union_right)).isClosed
  intro z₀ hz₀
  obtain ⟨ρ, hρ, hρU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
  have hr0 : 0 < ρ / 2 := by linarith
  have hr : closedBall z₀ (2 * (ρ / 2)) ⊆ U := by rwa [show 2 * (ρ / 2) = ρ by ring]
  have hsub : closedBall z₀ (ρ / 2) ⊆ U := (closedBall_subset_closedBall (by linarith)).trans hr
  exact ((differentiableOn_ball_of_lines (hS.mono hsub) (integrable_density hAc hS hd hi hr0 hr)
    (ae_line h hR hU hS hd hi hr0 hr) (ae_line_vert h hR hU hS hd hi hr0 hr)).differentiableAt
      (ball_mem_nhds z₀ hr0)).differentiableWithinAt

lemma base_translate (a b : ℝ) : base a b =
    (fun z : ℂ => (((a + b) / 2 : ℝ) : ℂ) + z) '' base (-((b - a) / 2)) ((b - a) / 2) := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t - (a + b) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩, by push_cast; ring⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨(a + b) / 2 + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by push_cast; ring⟩

lemma seg_translate (a b : ℝ) (n j : ℕ) : seg a b n j =
    (fun z : ℂ => (((a + b) / 2 : ℝ) : ℂ) + z) '' seg (-((b - a) / 2)) ((b - a) / 2) n j := by
  have hc : ∀ n j, cen a b n j =
      (((a + b) / 2 : ℝ) : ℂ) + cen (-((b - a) / 2)) ((b - a) / 2) n j := by
    intro n j
    rw [cen, cen, ← add_assoc, ← ofReal_add]
    congr 2
    · ring
    · congr 1; ring
  rw [seg, seg, segment_translate_image, ← hc, ← hc]

/-- Every arc with summable shadows has a chart over a centred interval. -/
theorem exists_centred {A : Set ℂ} (hA : IsShadowArc A) :
    ∃ (R : ℝ) (N : Set ℂ) (F : ℂ → ℂ), IsShadowChart (-R) R N F ∧ A = F '' base (-R) R := by
  obtain ⟨a, b, N, F, h, rfl⟩ := hA
  set τ : ℂ → ℂ := fun z => (((a + b) / 2 : ℝ) : ℂ) + z with hτ
  have hτc : Continuous τ := continuous_const.add continuous_id
  have hτi : Function.Injective τ := add_right_injective _
  have him : ∀ z, (τ z).im = z.im := fun z => by rw [hτ]; simp
  have hb : F '' base a b = (F ∘ τ) '' base (-((b - a) / 2)) ((b - a) / 2) := by
    rw [base_translate a b, image_comp]
  have hm : MapsTo τ (τ ⁻¹' N ∩ {z | 0 < z.im}) (N ∩ {z | 0 < z.im}) := fun z hz =>
    ⟨hz.1, by rw [mem_ofPred_eq, him]; exact hz.2⟩
  have hbm : MapsTo τ (base (-((b - a) / 2)) ((b - a) / 2)) (base a b) := fun z hz => by
    rw [base_translate a b]; exact ⟨z, hz, rfl⟩
  refine ⟨(b - a) / 2, τ ⁻¹' N, F ∘ τ, ?_, hb⟩
  exact
    { lt := by linarith [h.lt]
      isOpen := h.isOpen.preimage hτc
      base_subset := fun z hz => h.base_subset (hbm hz)
      cont := h.cont.comp hτc.continuousOn (hm.union_union hbm)
      holo := h.holo.comp ((differentiable_id.const_add _).differentiableOn) hm
      inj := h.inj.comp hτi.injOn hm
      mapsTo := by rw [← hb]; exact h.mapsTo.comp hm
      decay := by simpa only [seg_translate a b, ← image_comp] using h.decay }

/-- An arc with summable shadows is compact. -/
theorem IsShadowArc.isCompact {A : Set ℂ} (hA : IsShadowArc A) : IsCompact A := by
  obtain ⟨a, b, N, F, h, rfl⟩ := hA
  exact (isCompact_Icc.image continuous_ofReal).image_of_continuousOn
    (h.cont.mono subset_union_right)

lemma volume_le_ediam_sq {X : Set ℂ} (hX : IsCompact X) :
    volume X ≤ NNReal.pi * ediam X ^ 2 := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hsub : X ⊆ closedBall x (diam X) := fun y hy => dist_le_diam_of_mem hX.isBounded hy hx
  refine (measure_mono hsub).trans (le_of_eq ?_)
  rw [Complex.volume_closedBall, mul_comm]
  congr 2
  exact ENNReal.ofReal_toReal hX.isBounded.ediam_ne_top

/-- An arc with summable shadows has area zero. -/
theorem volume_arc {A : Set ℂ} (hA : IsShadowArc A) : volume A = 0 := by
  obtain ⟨R, N, F, h, rfl⟩ := exists_centred hA
  have hR : 0 < R := by have := h.lt; linarith
  obtain ⟨k, hk⟩ := exists_tsum_pc h hR
  have ht := ENNReal.Tendsto.const_mul (a := (NNReal.pi : ℝ≥0∞))
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hk k le_rfl).ne) (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at ht
  refine le_antisymm (ge_of_tendsto' ht fun n => ?_) zero_le
  have hcov : F '' base (-R) R ⊆ ⋃ j ∈ Finset.range (2 ^ (k + n)), F '' pc R (k + n) j := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨j, hj, hxj⟩ := exists_dyI_of_mem_Icc hR.le hx (k + n)
    exact mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, _, ⟨x, hxj, rfl⟩, rfl⟩
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => volume_le_ediam_sq
    ((isCompact_pc R _ j).image_of_continuousOn (h.cont.mono
      ((pc_subset_base hR.le (Finset.mem_range.1 hj)).trans subset_union_right)))

/-- A map holomorphic on `U`, injective off a closed null set, is injective on `U`. -/
theorem injOn_of_null {A U : Set ℂ} (hA : IsClosed A) (hA0 : volume A = 0) (hU : IsOpen U)
    {S : ℂ → ℂ} (hd : DifferentiableOn ℂ S U) (hi : InjOn S (U \ A)) : InjOn S U := by
  have hne : ∀ O : Set ℂ, IsOpen O → O.Nonempty → ∀ T : Set ℂ, volume T = 0 → (O \ T).Nonempty := by
    intro O hO hOn T hT
    by_contra hc
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hc
    exact (hO.measure_pos volume hOn).ne' (measure_mono_null hc hT)
  -- the open mapping property at the points of `U`
  have hop : ∀ z ∈ U, ∀ O ∈ 𝓝 z, S '' O ∈ 𝓝 (S z) := by
    intro z hz O hO
    rcases AnalyticAt.eventually_constant_or_nhds_le_map_nhds
        (hd.analyticAt (hU.mem_nhds hz)) with hc | hc
    · exfalso
      obtain ⟨P, hP, hPo, hzP⟩ := _root_.eventually_nhds_iff.1 (hc.and (hU.mem_nhds hz))
      obtain ⟨p, hp⟩ := hne P hPo ⟨z, hzP⟩ A hA0
      obtain ⟨q, hq⟩ := hne P hPo ⟨z, hzP⟩ (A ∪ {p}) (measure_union_null hA0 (by simp))
      refine hq.2 (Or.inr (hi ⟨(hP q hq.1).2, fun h => hq.2 (Or.inl h)⟩ ⟨(hP p hp.1).2, hp.2⟩ ?_))
      rw [(hP q hq.1).1, (hP p hp.1).1]
    · exact hc (image_mem_map hO)
  intro z₁ hz₁ z₂ hz₂ heq
  by_contra hzz
  obtain ⟨O₁, O₂, hO₁, hO₂, hz1, hz2, hdis⟩ := t2_separation hzz
  have hO2 : S '' (O₂ ∩ U) ∈ 𝓝 (S z₁) := by
    rw [heq]; exact hop z₂ hz₂ _ (inter_mem (hO₂.mem_nhds hz2) (hU.mem_nhds hz₂))
  have hcz : ContinuousAt S z₁ := (hd.differentiableAt (hU.mem_nhds hz₁)).continuousAt
  obtain ⟨P, hP, hPo, hzP⟩ := _root_.mem_nhds_iff.1
    (inter_mem (inter_mem (hO₁.mem_nhds hz1) (hU.mem_nhds hz₁)) (hcz.preimage_mem_nhds hO2))
  obtain ⟨p, hpP, hpA⟩ := hne P hPo ⟨z₁, hzP⟩ A hA0
  obtain ⟨u, ⟨huO, huU⟩, hup⟩ := (hP hpP).2
  have h3 : S '' (P \ A) ∈ 𝓝 (S u) := by
    rw [hup]; exact hop p (hP hpP).1.2 _ ((hPo.sdiff hA).mem_nhds ⟨hpP, hpA⟩)
  have hcu : ContinuousAt S u := (hd.differentiableAt (hU.mem_nhds huU)).continuousAt
  obtain ⟨Q, hQ, hQo, huQ⟩ := _root_.mem_nhds_iff.1
    (inter_mem (inter_mem (hO₂.mem_nhds huO) (hU.mem_nhds huU)) (hcu.preimage_mem_nhds h3))
  obtain ⟨v, hvQ, hvA⟩ := hne Q hQo ⟨u, huQ⟩ A hA0
  obtain ⟨p', ⟨hp'P, hp'A⟩, hpv⟩ := (hQ hvQ).2
  have : p' = v := hi ⟨(hP hp'P).1.2, hp'A⟩ ⟨(hQ hvQ).1.2, hvA⟩ hpv
  exact disjoint_left.1 hdis (hP hp'P).1.1 (this ▸ (hQ hvQ).1.1)

end MoT.S12R1
