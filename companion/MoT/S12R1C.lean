import MoT.S12R1A

/-!
# 12-R1, part C: the line identity at a good height

Local form of `QuantumZipper.JS.norm_line_sub_le` and `line_identity_of_good`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex MeasureTheory Metric QuantumZipper.JS
open scoped ENNReal

namespace MoT.S12R1

variable {R : ℝ}

/-- **Chain estimate on one segment.** `S` is continuous on `B`, holomorphic at the points of
`B \ A`, `A = F([-R, R])`; the segment at height `y` over `[p, q]` lies in `B`; on the points of the
segment which are images of one piece of level `n` the oscillation of `S` is at most `2 D j`; the
images of the pieces have diameter at most `δ`. -/
theorem norm_segment_sub_le (hR : 0 < R) {F S : ℂ → ℂ} {A B : Set ℂ}
    (hFc : ContinuousOn F (base (-R) R)) (hA : A = F '' base (-R) R) (hSB : ContinuousOn S B)
    (hd : ∀ z ∈ B \ A, DifferentiableAt ℂ S z) {y p q : ℝ} (hpq : p ≤ q)
    (hB : ∀ t ∈ Icc p q, (t : ℂ) + y * I ∈ B)
    (hγ : IntegrableOn (fun t : ℝ => (B \ A).indicator (deriv S) ((t : ℂ) + y * I)) (Icc p q))
    {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hdiam : ∀ j < 2 ^ n, ediam (F '' pc R n j) ≤ ENNReal.ofReal δ)
    {D : ℕ → ℝ≥0∞} (hDfin : ∑ j ∈ Finset.range (2 ^ n), D j ≠ ⊤)
    (hosc : ∀ j < 2 ^ n, ∀ x ∈ dyI R n j, ∀ x' ∈ dyI R n j, F x ∈ B → F x' ∈ B →
      (F x).im = y → (F x').im = y → edist (S (F x)) (S (F x')) ≤ 2 * D j) :
    ‖S (q + y * I) - S (p + y * I) - ∫ t in p..q, (B \ A).indicator (deriv S) (t + y * I)‖ ≤
      2 * (∑ j ∈ Finset.range (2 ^ n), D j).toReal +
        ∫ t in Ioc p q ∩ {t : ℝ | (t : ℂ) + y * I ∈ cthickening δ A},
          ‖(B \ A).indicator (deriv S) ((t : ℂ) + y * I)‖ := by
  classical
  have hAc : IsClosed A := by
    rw [hA]
    exact ((isCompact_Icc.image continuous_ofReal).image_of_continuousOn hFc).isClosed
  set γ : ℝ → ℂ := fun t => (B \ A).indicator (deriv S) ((t : ℂ) + y * I) with hγdef
  set E : ℝ → ℂ := fun t => S ((t : ℂ) + y * I) with hEdef
  have hDj : ∀ j < 2 ^ n, D j ≠ ⊤ := fun j hj =>
    ne_top_of_le_ne_top hDfin (Finset.single_le_sum (f := D) (fun _ _ => zero_le)
      (Finset.mem_range.2 hj))
  have hline : Continuous fun t : ℝ => (t : ℂ) + y * I := by fun_prop
  have hE : ContinuousOn E (Icc p q) := hSB.comp hline.continuousOn hB
  set C : ℕ → Set ℝ := fun j => {t | (t : ℂ) + y * I ∈ F '' pc R n j} with hCdef
  set T : Set ℝ := Icc p q ∩ {t | (t : ℂ) + y * I ∈ A} with hTdef
  set s : Finset ℕ := (Finset.range (2 ^ n)).filter fun j => (C j ∩ T).Nonempty with hsdef
  set ω : ℕ → ℝ := fun j => 2 * (D j).toReal with hω
  have hmem : ∀ j ∈ s, j < 2 ^ n ∧ (C j ∩ T).Nonempty := fun j hj => by
    rw [hsdef, Finset.mem_filter, Finset.mem_range] at hj
    exact hj
  have hCmem : ∀ j, ∀ t ∈ C j, ∃ x ∈ dyI R n j, F x = (t : ℂ) + y * I := by
    rintro j t ⟨_, ⟨x, hx, rfl⟩, hxt⟩
    exact ⟨x, hx, hxt⟩
  have hC : ∀ j ∈ s, IsClosed (C j) := fun j hj =>
    ((isCompact_pc R n j).image_of_continuousOn
      (hFc.mono (pc_subset_base hR.le (hmem j hj).1))).isClosed.preimage hline
  have hTc : IsClosed T := isClosed_Icc.inter (hAc.preimage hline)
  have hloc : ∀ u v, p ≤ u → u ≤ v → v ≤ q → Ioo u v ∩ T = ∅ →
      E v - E u = ∫ t in u..v, γ t := by
    intro u v hu huv hv hempty
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      (hE.mono (Icc_subset_Icc hu hv)) (fun x hx => ?_)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le huv).2
        (hγ.mono_set (Icc_subset_Icc hu hv)))).symm
    have hxI : x ∈ Icc p q := ⟨hu.trans hx.1.le, hx.2.le.trans hv⟩
    have hxK : (x : ℂ) + y * I ∈ B \ A := ⟨hB x hxI, fun hxK =>
      (eq_empty_iff_forall_notMem.1 hempty) x ⟨hx, hxI, hxK⟩⟩
    have h1 : HasDerivAt (fun w : ℂ => S (w + y * I)) (deriv S ((x : ℂ) + y * I)) (x : ℂ) := by
      have := (hd _ hxK).hasDerivAt.comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).add_const (y * I))
      rw [mul_one] at this
      exact this
    have h2 := h1.comp_ofReal
    rw [hγdef]
    simp only [indicator_of_mem hxK]
    exact h2
  have hcovT : T ⊆ ⋃ j ∈ s, C j := by
    intro t ht
    have hti : (t : ℂ) + y * I ∈ A := ht.2
    rw [hA] at hti
    obtain ⟨_, ⟨x, hx, rfl⟩, hxt⟩ := hti
    obtain ⟨j, hj, hxj⟩ := exists_dyI_of_mem_Icc hR.le hx n
    have htC : t ∈ C j := ⟨_, ⟨x, hxj, rfl⟩, hxt⟩
    refine mem_iUnion₂.2 ⟨j, ?_, htC⟩
    rw [hsdef, Finset.mem_filter, Finset.mem_range]
    exact ⟨hj, t, htC, ht⟩
  have hωC : ∀ j ∈ s, ∀ t ∈ C j ∩ Icc p q, ∀ r ∈ C j ∩ Icc p q, ‖E t - E r‖ ≤ ω j := by
    intro j hj t ht r hr
    obtain ⟨x, hx, hxt⟩ := hCmem j t ht.1
    obtain ⟨x', hx', hxr⟩ := hCmem j r hr.1
    have hed := hosc j (hmem j hj).1 x hx x' hx' (hxt ▸ hB t ht.2) (hxr ▸ hB r hr.2)
      (by rw [hxt]; simp) (by rw [hxr]; simp)
    rw [hxt, hxr] at hed
    rw [← dist_eq_norm, dist_edist, hω]
    calc (edist (E t) (E r)).toReal ≤ (2 * D j).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (hDj j (hmem j hj).1)) hed
      _ = 2 * (D j).toReal := by rw [ENNReal.toReal_mul]; norm_num
  have hchain := chain1D s C hC ω (fun j _ => by positivity) hpq hγ hTc inter_subset_left hloc
    hcovT hωC
  have hsum : ∑ j ∈ s, ω j ≤ 2 * (∑ j ∈ Finset.range (2 ^ n), D j).toReal := by
    rw [ENNReal.toReal_sum fun j hj => hDj j (Finset.mem_range.1 hj), Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ => by positivity
  have hhull : Ioc p q ∩ ⋃ j ∈ s, convexHull ℝ (C j ∩ Icc p q) ⊆
      Ioc p q ∩ {t : ℝ | (t : ℂ) + y * I ∈ cthickening δ A} := by
    rintro t ⟨hta, ht⟩
    refine ⟨hta, ?_⟩
    obtain ⟨j, hj, htp⟩ := mem_iUnion₂.1 ht
    obtain ⟨t₀, ht₀C, ht₀S⟩ := (hmem j hj).2
    obtain ⟨x₀, hx₀, hx₀t⟩ := hCmem j t₀ ht₀C
    have hsub : C j ∩ Icc p q ⊆ Icc (t₀ - δ) (t₀ + δ) := by
      rintro r ⟨hrC, -⟩
      obtain ⟨x, hx, hxr⟩ := hCmem j r hrC
      have hd : edist (F x) (F x₀) ≤ ENNReal.ofReal δ :=
        (edist_le_ediam_of_mem (mem_image_of_mem F (show (x : ℂ) ∈ pc R n j from ⟨x, hx, rfl⟩))
          (mem_image_of_mem F (show (x₀ : ℂ) ∈ pc R n j from ⟨x₀, hx₀, rfl⟩))).trans (hdiam j (hmem j hj).1)
      rw [edist_le_ofReal hδ, hxr, hx₀t, dist_line] at hd
      exact ⟨by linarith [(abs_le.1 hd).1], by linarith [(abs_le.1 hd).2]⟩
    have ht' := convexHull_min hsub (convex_Icc _ _) htp
    refine mem_cthickening_of_dist_le _ _ δ A ht₀S.2 ?_
    rw [dist_line, abs_le]
    exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have hint : IntegrableOn (fun t => ‖γ t‖)
      (Ioc p q ∩ {t : ℝ | (t : ℂ) + y * I ∈ cthickening δ A}) :=
    (show IntegrableOn (fun t => ‖γ t‖) (Icc p q) volume from hγ.norm).mono_set
      (inter_subset_left.trans Ioc_subset_Icc_self)
  exact hchain.trans (add_le_add hsum (setIntegral_mono_set hint
    (Eventually.of_forall fun _ => norm_nonneg _) hhull.eventuallyLE))

/-- **The line identity at a good height.** If the oscillation bounds of
`norm_segment_sub_le` tend to zero with the level, then `S` is on the segment the integral of its
derivative off `A`. -/
theorem segment_identity (hR : 0 < R) {F S : ℂ → ℂ} {A B : Set ℂ}
    (hFc : ContinuousOn F (base (-R) R)) (hA : A = F '' base (-R) R) (hSB : ContinuousOn S B)
    (hBm : MeasurableSet B)
    (hd : ∀ z ∈ B \ A, DifferentiableAt ℂ S z) {y p q : ℝ} (hpq : p ≤ q)
    (hB : ∀ t ∈ Icc p q, (t : ℂ) + y * I ∈ B)
    (hγ : IntegrableOn (fun t : ℝ => (B \ A).indicator (deriv S) ((t : ℂ) + y * I)) (Icc p q))
    (hdiam : ∀ δ > 0, ∀ᶠ n in atTop, ∀ j < 2 ^ n, ediam (F '' pc R n j) ≤ ENNReal.ofReal δ)
    {D : ℕ → ℕ → ℝ≥0∞} (hD : Tendsto (fun n => ∑ j ∈ Finset.range (2 ^ n), D n j) atTop (𝓝 0))
    (hosc : ∀ᶠ n in atTop, ∀ j < 2 ^ n, ∀ x ∈ dyI R n j, ∀ x' ∈ dyI R n j, F x ∈ B → F x' ∈ B →
      (F x).im = y → (F x').im = y → edist (S (F x)) (S (F x')) ≤ 2 * D n j) :
    S (q + y * I) - S (p + y * I) = ∫ t in p..q, (B \ A).indicator (deriv S) (t + y * I) := by
  have hAc : IsClosed A := by
    rw [hA]
    exact ((isCompact_Icc.image continuous_ofReal).image_of_continuousOn hFc).isClosed
  set γ : ℝ → ℂ := fun t => (B \ A).indicator (deriv S) ((t : ℂ) + y * I) with hγdef
  have hline : Continuous fun t : ℝ => (t : ℂ) + y * I := by fun_prop
  have hmeas : Measurable γ :=
    ((measurable_deriv S).indicator (hBm.diff hAc.measurableSet)).comp hline.measurable
  set X := S (q + y * I) - S (p + y * I) - ∫ t in p..q, (B \ A).indicator (deriv S) (t + y * I)
    with hX
  suffices hkey : ∀ η > 0, ‖X‖ < η by
    by_contra hne
    exact lt_irrefl _ (hkey ‖X‖ (norm_pos_iff.2 (sub_ne_zero.2 hne)))
  intro η hη
  set N : ℝ → Set ℝ := fun δ => {t : ℝ | (t : ℂ) + y * I ∈ cthickening δ A} with hN
  have hNm : ∀ δ, MeasurableSet (N δ) := fun δ =>
    (isClosed_cthickening.preimage hline).measurableSet
  have hJ : Tendsto (fun δ => ∫ t in Ioc p q, (N δ).indicator (fun t => ‖γ t‖) t)
      (𝓝 (0 : ℝ)) (𝓝 (∫ t in Ioc p q, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖γ t‖)
      (Eventually.of_forall fun δ => (hmeas.norm.indicator (hNm δ)).aestronglyMeasurable)
      (Eventually.of_forall fun δ => Eventually.of_forall fun t => ?_)
      ((show IntegrableOn (fun t => ‖γ t‖) (Icc p q) volume from hγ.norm).mono_set
        Ioc_subset_Icc_self)
      (Eventually.of_forall fun t => ?_)
    · exact (norm_indicator_le_norm_self _ _).trans (norm_norm _).le
    · by_cases htK : (t : ℂ) + y * I ∈ A
      · have hγ0 : γ t = 0 :=
          indicator_of_notMem (show (t : ℂ) + y * I ∉ B \ A from fun h => h.2 htK) _
        refine tendsto_const_nhds.congr fun δ => ?_
        by_cases htA : t ∈ N δ
        · simp [indicator_of_mem htA, hγ0]
        · simp [indicator_of_notMem htA]
      · have hev := eventually_notMem_cthickening_of_infEDist_pos
          (E := A) (x := (t : ℂ) + y * I) (by rwa [hAc.closure_eq])
        refine tendsto_const_nhds.congr' (hev.mono fun δ hδ => ?_)
        exact (indicator_of_notMem (show t ∉ N δ from hδ) _).symm
  rw [integral_zero] at hJ
  obtain ⟨δ, hδJ, hδ⟩ := ((((hJ.eventually (gt_mem_nhds (half_pos hη))).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))).exists
  have hδJ' : ∫ t in Ioc p q ∩ {t : ℝ | (t : ℂ) + y * I ∈ cthickening δ A},
      ‖(B \ A).indicator (deriv S) ((t : ℂ) + y * I)‖ < η / 2 := by
    rw [integral_indicator (hNm δ), Measure.restrict_restrict (hNm δ), inter_comm] at hδJ
    exact hδJ
  have hD' : Tendsto (fun n => 2 * (∑ j ∈ Finset.range (2 ^ n), D n j).toReal) atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hD).const_mul 2
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := ((hD'.eventually (gt_mem_nhds (half_pos hη))).and
    ((hD.eventually (gt_mem_nhds zero_lt_one)).and ((hdiam δ hδ).and hosc))).exists
  calc ‖X‖ ≤ _ := norm_segment_sub_le hR hFc hA hSB hd hpq hB hγ (le_of_lt hδ) hn3
        (ne_top_of_lt hn2) hn4
    _ < η / 2 + η / 2 := add_lt_add hn1 hδJ'
    _ = η := add_halves η

end MoT.S12R1
