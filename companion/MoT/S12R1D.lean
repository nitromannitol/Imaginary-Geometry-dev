import MoT.S12R1B
import MoT.S12R1C

/-!
# 12-R1, part D: the line identity on almost every horizontal line, inside a disk in `U`
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex MeasureTheory Metric QuantumZipper.JS
open scoped ENNReal Classical

namespace MoT.S12R1

variable {R : ℝ}

/-- A chart is continuous along the centre points over a point of the base. -/
lemma tendsto_chart {N : Set ℂ} {F : ℂ → ℂ} (h : IsShadowChart (-R) R N F) (hR : 0 < R) {k₀ : ℕ}
    (hk : ∀ k j, k₀ ≤ k → j < 2 ^ k → bigBox R k j ⊆ N ∩ {z | 0 < z.im})
    {n j : ℕ} {x : ℝ} (hn : k₀ ≤ n) (hj : j < 2 ^ n) (hx : x ∈ dyI R n j) {J : ℕ → ℕ}
    (hJ : ∀ m, x ∈ dyI R (n + m) (J m)) (hJj : ∀ m, J m < 2 ^ (n + m)) :
    Tendsto (fun m => F (cen (-R) R (n + m) (J m))) atTop (𝓝 (F x)) := by
  have hxb : (x : ℂ) ∈ N ∩ {z | 0 < z.im} ∪ base (-R) R :=
    Or.inr ⟨x, dyI_subset_Icc hR.le hj hx, rfl⟩
  refine (h.cont _ hxb).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_cen hR hJ,
    Eventually.of_forall fun m => Or.inl (hk (n + m) (J m) (by omega) (hJj m)
      (topBox_subset_bigBox hR _ _ ?_))⟩)
  have hl := dyLen_pos hR (n + m)
  rw [cen_eq, topBox, mem_reProdIm, re_ofReal_add_mul_I, im_ofReal_add_mul_I]
  constructor <;> constructor <;> nlinarith

/-- The square sums of the image diameters of the pieces, from every deep level on. -/
theorem exists_tsum_pc {N : Set ℂ} {F : ℂ → ℂ} (h : IsShadowChart (-R) R N F) (hR : 0 < R) :
    ∃ k₁ : ℕ, ∀ k, k₁ ≤ k →
      ∑' n : ℕ, ∑ j ∈ Finset.range (2 ^ (k + n)), ediam (F '' pc R (k + n) j) ^ 2 < ⊤ := by
  obtain ⟨k₀, hk₀⟩ := exists_level h hR isCompact_empty isOpen_empty subset_rfl
  obtain ⟨C, δ, hδ, hdec⟩ := h.decay
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.1 hdec
  set q : ℝ := (2 : ℝ) ^ (-(δ / 2)) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine ⟨max (k₀ + 1) k₂, fun k hk => ?_⟩
  have hk1 : k₀ + 1 ≤ k := (le_max_left _ _).trans hk
  have hk2 : k₂ ≤ k := (le_max_right _ _).trans hk
  refine tsum_ediam_pc_lt_top hR (k₀ := k) (C := ENNReal.ofReal C) (r := ENNReal.ofReal q)
    ?_ ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 hq0).ne' (ENNReal.ofReal_lt_one.2 hq1) ?_
  · exact fun n j x hn hj hx J hJ hJ3 => tendsto_chart h hR (fun k j hk hj => (hk₀ k j hk hj).1)
      (by omega) hj hx hJ fun m => lt_two_pow_of_div (hJ3 m) hj
  · intro m hm
    have hbd : ∀ j ∈ Finset.range (2 ^ m), ediam (F '' seg (-R) R m j) =
        ENNReal.ofReal (diam (F '' seg (-R) R m j)) := by
      intro j hj
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hj' : j / 2 < 2 ^ m' := by
        have := Finset.mem_range.1 hj; rw [pow_succ] at this; omega
      have hsub : seg (-R) R (m' + 1) j ⊆ N ∩ {z | 0 < z.im} ∪ base (-R) R :=
        ((seg_subset_topBox hR _ _).trans (topBox_subset_bigBox hR _ _)).trans
          ((hk₀ m' _ (by omega) hj').1.trans subset_union_left)
      have hc : IsCompact (seg (-R) R (m' + 1) j) := by
        rw [seg, ← convexHull_pair]
        exact (Set.toFinite _).isCompact_convexHull ℝ
      exact (ENNReal.ofReal_toReal
        (hc.image_of_continuousOn (h.cont.mono hsub)).isBounded.ediam_ne_top).symm
    calc ∑ j ∈ Finset.range (2 ^ m), ediam (F '' seg (-R) R m j) ^ 2
        = ENNReal.ofReal (∑ j ∈ Finset.range (2 ^ m), diam (F '' seg (-R) R m j) ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hbd j hj, ENNReal.ofReal_pow diam_nonneg]
      _ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(δ * m))) := ENNReal.ofReal_le_ofReal (hk₂ m (by omega))
      _ = ENNReal.ofReal C * ENNReal.ofReal q ^ (2 * m) := by
          rw [ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_pow hq0.le, hq,
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 3
          push_cast; ring

/-- The derivative of `S` off `A` is integrable on a disk well inside `U`. -/
theorem integrable_density {U A : Set ℂ} {S : ℂ → ℂ} (hA : IsClosed A)
    (hS : ContinuousOn S U) (hd : DifferentiableOn ℂ S (U \ A)) (hi : InjOn S (U \ A))
    {z₀ : ℂ} {r : ℝ} (hr0 : 0 < r) (hr : closedBall z₀ (2 * r) ⊆ U) :
    Integrable ((closedBall z₀ r \ A).indicator (deriv S)) := by
  have hVo : IsOpen (ball z₀ (2 * r) \ A) := isOpen_ball.sdiff hA
  have hVU : ball z₀ (2 * r) \ A ⊆ U \ A := sdiff_subset_sdiff_left (ball_subset_closedBall.trans hr)
  have hsub : closedBall z₀ r \ A ⊆ ball z₀ (2 * r) \ A :=
    sdiff_subset_sdiff_left (closedBall_subset_ball (by linarith))
  rw [integrable_indicator_iff (isClosed_closedBall.measurableSet.diff hA.measurableSet)]
  refine ⟨(measurable_deriv S).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine (lintegral_mono_set hsub).trans_lt ?_
  calc ∫⁻ z in ball z₀ (2 * r) \ A, ‖deriv S z‖ₑ
      ≤ ∫⁻ z in ball z₀ (2 * r) \ A, (1 + ‖deriv S z‖ₑ ^ 2) :=
        lintegral_mono fun z => le_one_add_sq _
    _ = volume (ball z₀ (2 * r) \ A) + volume (S '' (ball z₀ (2 * r) \ A)) := by
        rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
          Measure.restrict_apply MeasurableSet.univ, univ_inter,
          volume_image_eq_lintegral_normSq_deriv hVo (hd.mono hVU) (hi.mono hVU)]
    _ < ⊤ := by
        refine ENNReal.add_lt_top.2 ⟨(measure_mono sdiff_subset).trans_lt measure_ball_lt_top, ?_⟩
        refine (measure_mono (image_mono (sdiff_subset.trans ball_subset_closedBall))).trans_lt ?_
        exact ((isCompact_closedBall z₀ (2 * r)).image_of_continuousOn (hS.mono hr)).measure_lt_top

lemma ae_slice {g : ℂ → ℂ} (hg : Integrable g) :
    ∀ᵐ y : ℝ, Integrable fun t : ℝ => g ((t : ℂ) + y * I) := by
  have h1 : Integrable (g ∘ measurableEquivRealProd.symm) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_equiv_real_prod.symm _).integrable_comp_of_integrable hg
  filter_upwards [h1.prod_left_ae] with y hy
  refine hy.congr (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]

/-- **Almost every horizontal line.** Inside a disk well inside `U`, the map `S` is on almost every
horizontal line the integral of its derivative off the arc. -/
theorem ae_line {N U : Set ℂ} {F S : ℂ → ℂ} (h : IsShadowChart (-R) R N F) (hR : 0 < R)
    (hU : IsOpen U) (hS : ContinuousOn S U)
    (hd : DifferentiableOn ℂ S (U \ F '' base (-R) R)) (hi : InjOn S (U \ F '' base (-R) R))
    {z₀ : ℂ} {r : ℝ} (hr0 : 0 < r) (hr : closedBall z₀ (2 * r) ⊆ U) :
    ∀ᵐ y : ℝ, ∀ p q : ℝ, (∀ t ∈ uIcc p q, (t : ℂ) + y * I ∈ closedBall z₀ r) →
      S (q + y * I) - S (p + y * I) =
        ∫ t in p..q, (closedBall z₀ r \ F '' base (-R) R).indicator (deriv S) (t + y * I) := by
  set A := F '' base (-R) R with hA
  set K := closedBall z₀ r with hK
  set V := ball z₀ (2 * r) with hV
  have hFb : ContinuousOn F (base (-R) R) := h.cont.mono subset_union_right
  have hAc : IsClosed A :=
    ((isCompact_Icc.image continuous_ofReal).image_of_continuousOn hFb).isClosed
  have hKV : K ⊆ V := closedBall_subset_ball (by linarith)
  have hVU : V ⊆ U := ball_subset_closedBall.trans hr
  have hKU : K ⊆ U := hKV.trans hVU
  have hHo : IsOpen (N ∩ {z : ℂ | 0 < z.im}) :=
    h.isOpen.inter (isOpen_lt continuous_const continuous_im)
  obtain ⟨k₀, hk₀⟩ := exists_level h hR (isCompact_closedBall z₀ r) isOpen_ball hKV
  obtain ⟨k₁, hk₁⟩ := exists_tsum_pc h hR
  set l := max k₀ k₁ with hl
  have hl0 : k₀ ≤ l := le_max_left _ _
  have hl1 : k₁ ≤ l := le_max_right _ _
  -- the part of the domain which is mapped into the disk `V`
  set W := (N ∩ {z : ℂ | 0 < z.im}) ∩ F ⁻¹' V with hW
  have hWo : IsOpen W := h.holo.continuousOn.isOpen_inter_preimage hHo isOpen_ball
  have hWU : MapsTo F W (U \ A) := fun z hz => ⟨hVU hz.2, h.mapsTo hz.1⟩
  set g := S ∘ F with hg
  have hgd : DifferentiableOn ℂ g W := hd.comp (h.holo.mono inter_subset_left) hWU
  have hgi : InjOn g W := hi.comp (h.inj.mono inter_subset_left) hWU
  have hgv : volume (g '' W) < ⊤ := by
    refine (measure_mono (t := S '' closedBall z₀ (2 * r)) ?_).trans_lt
      ((isCompact_closedBall z₀ (2 * r)).image_of_continuousOn (hS.mono hr)).measure_lt_top
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨F z, ball_subset_closedBall hz.2, rfl⟩
  -- weights
  set o : ℕ → ℕ → ℝ≥0∞ := fun k j =>
    if j < 2 ^ k ∧ (F '' pc R k j ∩ K).Nonempty then ediam (g '' seg (-R) R k j) else 0 with ho
  set Y : ℕ → ℕ → Set ℝ := fun k j => Complex.im '' (F '' pc R k j ∩ K) with hY
  have ho2 := tsum_seg_sq_lt_top hR hWo hgd hgi hgv o (k₀ := l) (fun k j hk => by
    by_cases hc : j < 2 ^ (k + 1) ∧ (F '' pc R (k + 1) j ∩ K).Nonempty
    · right
      have hj : j / 2 < 2 ^ k := by have := hc.1; rw [pow_succ] at this; omega
      obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hxK⟩ := hc.2
      have h1 := hk₀ k (j / 2) (hl0.trans hk) hj
      refine ⟨fun z hz => ⟨h1.1 hz, h1.2 x (dyI_child_subset hR.le k j hx) hxK hz⟩, ?_⟩
      rw [ho]; dsimp only; rw [ite_eq_left hc]
    · left; rw [ho]; dsimp only; rw [ite_eq_right hc])
  have hpcc : ∀ k j, j < 2 ^ k → IsCompact (F '' pc R k j) := fun k j hj =>
    (isCompact_pc R k j).image_of_continuousOn (hFb.mono (pc_subset_base hR.le hj))
  have hd2 := hk₁ (l + 1) (by omega)
  have hae := ae_tendsto_tail o (fun k j => ediam (F '' pc R k j)) Y (l + 1)
    (fun k j hj => (((hpcc k j hj).inter (isCompact_closedBall z₀ r)).image
      continuous_im).isClosed.measurableSet)
    (fun k j _ hj => by
      rcases (F '' pc R k j ∩ K).eq_empty_or_nonempty with he | hne
      · rw [hY]; dsimp only; rw [he]; simp
      · refine (volume_im_le_of_ediam_ne_top hne ?_).trans
          (mul_le_mul_right (ediam_mono inter_subset_left) _)
        exact ((hpcc k j hj).inter (isCompact_closedBall z₀ r)).isBounded.ediam_ne_top)
    ho2 hd2
  have hdiam : ∀ δ > 0, ∀ᶠ n in atTop, ∀ j < 2 ^ n, ediam (F '' pc R n j) ≤ ENNReal.ofReal δ := by
    intro δ hδ
    have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hd2.ne
    have hc : (0 : ℝ≥0∞) < ENNReal.ofReal δ ^ 2 := ENNReal.pow_pos (ENNReal.ofReal_pos.2 hδ) 2
    obtain ⟨M, hM⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hc))
    refine eventually_atTop.2 ⟨l + 1 + M, fun n hn j hj => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans hn)
    by_contra hcon
    refine absurd (hM m (by omega)) (not_lt.2 ((pow_le_pow_left₀ zero_le (not_le.1 hcon).le 2).trans
      (Finset.single_le_sum (f := fun j => ediam (F '' pc R (l + 1 + m) j) ^ 2)
        (fun _ _ => zero_le) (Finset.mem_range.2 hj))))
  filter_upwards [hae, ae_slice (integrable_density hAc hS hd hi hr0 hr)] with y hy1 hy2
  set w : ℕ → ℕ → ℝ≥0∞ := fun k j => o k j * (Y k j).indicator (1 : ℝ → ℝ≥0∞) y with hw
  -- oscillation
  have hosc : ∀ᶠ n in atTop, ∀ j < 2 ^ n, ∀ x ∈ dyI R n j, ∀ x' ∈ dyI R n j, F x ∈ K → F x' ∈ K →
      (F x).im = y → (F x').im = y → edist (S (F x)) (S (F x')) ≤ 2 * desc w n j := by
    refine eventually_atTop.2 ⟨l, fun n hn j hj x hx x' hx' hK1 hK2 hy1 hy2 => ?_⟩
    have hone : ∀ x ∈ dyI R n j, F x ∈ K → (F x).im = y →
        edist (g (cen (-R) R n j)) (g x) ≤ desc w n j := by
      intro x hx hxK hxy
      obtain ⟨J, hJ0, hJ1, hJ2, hJ3⟩ := exists_chain hR.le hx
      have hJj : ∀ m, J m < 2 ^ (n + m) := fun m => lt_two_pow_of_div (hJ3 m) hj
      have ht := tendsto_chart h hR (fun k j hk hj => (hk₀ k j hk hj).1) (hl0.trans hn) hj hx hJ2 hJj
      have ht' : Tendsto (fun m => g (cen (-R) R (n + m) (J m))) atTop (𝓝 (g x)) :=
        (hS.continuousAt (hU.mem_nhds (hKU hxK))).tendsto.comp ht
      have hc := edist_chain g hJ1 ht'
      rw [hJ0] at hc
      have hwJ : ∀ m, ediam (g '' seg (-R) R (n + m) (J m)) = w (n + m) (J m) := by
        intro m
        have hm : F x ∈ F '' pc R (n + m) (J m) ∩ K := ⟨⟨x, ⟨x, hJ2 m, rfl⟩, rfl⟩, hxK⟩
        have hmY : y ∈ Y (n + m) (J m) := ⟨F x, hm, hxy⟩
        rw [hw]; dsimp only
        rw [indicator_of_mem hmY, Pi.one_apply, mul_one, ho]
        dsimp only
        rw [ite_eq_left ⟨hJj m, ⟨_, hm⟩⟩]
      refine hc.trans ((ENNReal.tsum_comp_le_tsum_of_injective (f := fun m : ℕ => m + 1)
        (add_left_injective 1) (fun m => ediam (g '' seg (-R) R (n + m) (J m)))).trans ?_)
      refine ENNReal.tsum_le_tsum fun m => ?_
      rw [hwJ m]
      exact le_fiber (fun i => w (n + m) i) hj (hJ3 m)
    refine (edist_triangle_left _ _ (g (cen (-R) R n j))).trans ?_
    rw [two_mul]
    exact add_le_add (hone x hx hK1 hy1) (hone x' hx' hK2 hy2)
  have hD : Tendsto (fun n => ∑ j ∈ Finset.range (2 ^ n), desc w n j) atTop (𝓝 0) :=
    hy1.congr fun n => (sum_desc w n).symm
  have hdA : ∀ z ∈ K \ A, DifferentiableAt ℂ S z := fun z hz =>
    hd.differentiableAt ((hU.sdiff hAc).mem_nhds ⟨hKU hz.1, hz.2⟩)
  have hmain : ∀ p q : ℝ, p ≤ q → (∀ t ∈ Icc p q, (t : ℂ) + y * I ∈ K) →
      S (q + y * I) - S (p + y * I) = ∫ t in p..q, (K \ A).indicator (deriv S) (t + y * I) :=
    fun p q hpq hB => segment_identity hR hFb hA (hS.mono hKU) isClosed_closedBall.measurableSet
      hdA hpq hB hy2.integrableOn hdiam hD hosc
  intro p q hB
  rcases le_total p q with hpq | hqp
  · exact hmain p q hpq (by rwa [uIcc_of_le hpq] at hB)
  · have h := hmain q p hqp (by rwa [uIcc_of_ge hqp] at hB)
    rw [intervalIntegral.integral_symm, ← h]
    ring

end MoT.S12R1
