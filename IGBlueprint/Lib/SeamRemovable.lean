import QuantumZipper.Proofs.Complex.JSShadowRemovable
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Complex.Tietze

/-!
# Local removability of a set covered by charts with finite shadow sums

`differentiableOn_of_shadow`: the hypotheses on `K`, `F`, `R` are those of
`QuantumZipper.JS.removable_of_shadow`; a continuous injective function on an open set which is
holomorphic there off `K` is holomorphic on the whole set.

The proof follows the one of the global statement in the library. Sources of the adapted arguments,
all in `QuantumZipper/Proofs/Complex/`:
* `topBox_sq_le`: `ediam_image_topBox_sq_le`, `JSLayerShadow.lean`;
* `tsum_topBox_lt_top`, `ae_tendsto_shadow`: `JSShadowACL5.lean`;
* `norm_line_sub_le_local`: `norm_line_sub_le`, `JSShadowACL6.lean`;
* `line_identity_local`: `line_identity_of_good`, `JSShadowACL7.lean`;
* `differentiableOn_ball_of_lines`: `JSMorera.lean`;
* the passage to vertical lines: `JSShadowRemovable.lean`.
The difference: the function composed with a chart is only holomorphic near the point under
consideration, so the charts are first replaced by small dyadic subcharts.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Complex Metric Filter Topology
open scoped ENNReal

namespace IGBlueprint

open QuantumZipper QuantumZipper.JS

namespace SeamRemovable

/-- Diameter of the image of a top box, with holomorphy and injectivity only on the big box. -/
lemma topBox_sq_le {R : ℝ} (hR : 0 < R) {G : ℂ → ℂ} (m j : ℕ)
    (hd : DifferentiableOn ℂ G (bigBox R m j)) (hi : InjOn G (bigBox R m j)) :
    ediam (G '' topBox R m j) ^ 2 ≤
      ENNReal.ofReal (20 / Real.pi) * volume (G '' bigBox R m j) := by
  have hℓ := dyLen_pos hR m
  have hQ : Ioo (-R + j * dyLen R m - dyLen R m / 4)
      (-R + (j + 1) * dyLen R m + dyLen R m / 4) ×ℂ
      Ioo (dyLen R m / 2 - dyLen R m / 4) (dyLen R m + dyLen R m / 4) = bigBox R m j := by
    simp only [bigBox]
    ring_nf
  have hmain := ediam_image_rect_sq_le (a := -R + j * dyLen R m) (b := -R + (j + 1) * dyLen R m)
    (c := dyLen R m / 2) (d := dyLen R m) (ρ := dyLen R m / 4) (h := G) (by positivity)
    (hQ ▸ hd) (hQ ▸ hi)
  rw [hQ, show Icc (-R + j * dyLen R m) (-R + (j + 1) * dyLen R m) ×ℂ
      Icc (dyLen R m / 2) (dyLen R m) = topBox R m j from rfl,
    show (-R + (j + 1) * dyLen R m - (-R + j * dyLen R m)) ^ 2 +
      (dyLen R m - dyLen R m / 2) ^ 2 = 5 * (dyLen R m) ^ 2 / 4 by ring] at hmain
  have hposπ : 0 < Real.pi * (dyLen R m / 4) ^ 2 :=
    mul_pos Real.pi_pos (pow_pos (div_pos hℓ (by norm_num)) 2)
  have hπ : ENNReal.ofReal (Real.pi * (dyLen R m / 4) ^ 2) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; exact hposπ
  have hπtop : ENNReal.ofReal (Real.pi * (dyLen R m / 4) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ediam (G '' topBox R m j) ^ 2
      = (ENNReal.ofReal (Real.pi * (dyLen R m / 4) ^ 2))⁻¹ *
          (ENNReal.ofReal (Real.pi * (dyLen R m / 4) ^ 2) * ediam (G '' topBox R m j) ^ 2) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hπ hπtop, one_mul]
    _ ≤ (ENNReal.ofReal (Real.pi * (dyLen R m / 4) ^ 2))⁻¹ *
          (ENNReal.ofReal (5 * (dyLen R m) ^ 2 / 4) * volume (G '' bigBox R m j)) :=
        mul_le_mul_right hmain _
    _ = ENNReal.ofReal (20 / Real.pi) * volume (G '' bigBox R m j) := by
        rw [← mul_assoc]
        have hcoef : (ENNReal.ofReal (Real.pi * (dyLen R m / 4) ^ 2))⁻¹ *
            ENNReal.ofReal (5 * (dyLen R m) ^ 2 / 4) = ENNReal.ofReal (20 / Real.pi) := by
          rw [← ENNReal.ofReal_inv_of_pos hposπ,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hposπ.le)]
          congr 1
          have hπ0 : Real.pi ≠ 0 := Real.pi_ne_zero
          have hℓ0 : dyLen R m ≠ 0 := hℓ.ne'
          field_simp
          ring
        rw [hcoef]

/-- The top boxes of a map which is conformal on a layer only have summable squared diameters. -/
lemma tsum_topBox_lt_top {R : ℝ} (hR : 0 < R) {G : ℂ → ℂ}
    (hc : ContinuousOn G (Icc (-2 * R) (2 * R) ×ℂ Icc 0 (4 * R)))
    (hd : DifferentiableOn ℂ G (layerOpen R (5 * dyLen R 0 / 4)))
    (hi : InjOn G (layerOpen R (5 * dyLen R 0 / 4))) :
    ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k), ediam (G '' topBox R k j) ^ 2 < ⊤ := by
  set S := layerOpen R (5 * dyLen R 0 / 4) with hSdef
  have hsub : ∀ k, ∀ j ∈ Finset.range (2 ^ k), bigBox R k j ⊆ S := by
    intro k j hj z hz
    have h1 := bigBox_subset_layerOpen hR.le (Finset.mem_range.1 hj) hz
    have h2 := dyLen_le_of_le hR.le (Nat.zero_le k)
    exact ⟨h1.1, h1.2.1, by linarith [h1.2.2]⟩
  have hSB : S ⊆ Icc (-2 * R) (2 * R) ×ℂ Icc 0 (4 * R) := by
    intro z hz
    rw [hSdef, layerOpen, mem_reProdIm, dyLen_zero] at hz
    exact mem_reProdIm.2 ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      hz.2.1.le, by linarith [hz.2.2]⟩
  have hfin : volume (G '' S) < ⊤ :=
    (measure_mono (image_mono hSB)).trans_lt
      (((isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn hc).measure_lt_top)
  set f : ℂ → ℝ≥0∞ := fun z => ‖deriv G z‖ₑ ^ 2 with hfdef
  have hfmeas : Measurable f := by
    have h2 : Measurable fun z : ℂ => ‖deriv G z‖ₑ ^ 2 := by
      simpa only [Function.comp_apply, ofReal_norm] using
        (ENNReal.measurable_ofReal.comp (measurable_norm.comp (measurable_deriv G))).pow_const
          (2 : ℕ)
    rwa [hfdef]
  have h1 : ∀ k, ∀ j ∈ Finset.range (2 ^ k),
      volume (G '' bigBox R k j) = ∫⁻ z in S, (bigBox R k j).indicator f z := by
    intro k j hj
    rw [volume_image_eq_lintegral_normSq_deriv (isOpen_bigBox R k j) (hd.mono (hsub k j hj))
        (hi.mono (hsub k j hj)),
      ← hfdef, ← Measure.restrict_restrict_of_subset (hsub k j hj),
      lintegral_indicator (isOpen_bigBox R k j).measurableSet]
  have hmeasI : ∀ k j, Measurable ((bigBox R k j).indicator f) := fun k j =>
    hfmeas.indicator (isOpen_bigBox R k j).measurableSet
  have hvol : ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k), volume (G '' bigBox R k j) ≤
      6 * volume (G '' S) := by
    calc ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k), volume (G '' bigBox R k j)
        = ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k), ∫⁻ z in S, (bigBox R k j).indicator f z :=
          tsum_congr fun k => Finset.sum_congr rfl (h1 k)
      _ = ∫⁻ z in S, ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k), (bigBox R k j).indicator f z := by
          rw [lintegral_tsum fun k => (Finset.measurable_sum _ fun j _ => hmeasI k j).aemeasurable]
          refine tsum_congr fun k => ?_
          rw [lintegral_finsetSum' _ fun j _ => (hmeasI k j).aemeasurable]
      _ ≤ ∫⁻ z in S, 6 * f z := by
          refine lintegral_mono fun z => ?_
          have hpt : ∀ k j, (bigBox R k j).indicator f z =
              (bigBox R k j).indicator (1 : ℂ → ℝ≥0∞) z * f z := by
            intro k j
            by_cases hj : z ∈ bigBox R k j <;>
              simp [Set.indicator_of_mem, Set.indicator_of_notMem, hj]
          calc ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k), (bigBox R k j).indicator f z
              = (∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k),
                  (bigBox R k j).indicator (1 : ℂ → ℝ≥0∞) z) * f z := by
                rw [← ENNReal.tsum_mul_right]
                refine tsum_congr fun k => ?_
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun j _ => hpt k j
            _ ≤ 6 * f z := mul_le_mul_left (sum_indicator_bigBox_le_six hR z) _
      _ = 6 * volume (G '' S) := by
          rw [lintegral_const_mul' 6 f (by norm_num),
            volume_image_eq_lintegral_normSq_deriv (isOpen_layerOpen R _) hd hi]
  calc ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k), ediam (G '' topBox R k j) ^ 2
      ≤ ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k),
          ENNReal.ofReal (20 / Real.pi) * volume (G '' bigBox R k j) :=
        ENNReal.tsum_le_tsum fun k => Finset.sum_le_sum fun j hj =>
          topBox_sq_le hR k j (hd.mono (hsub k j hj)) (hi.mono (hsub k j hj))
    _ = ENNReal.ofReal (20 / Real.pi) *
          ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k), volume (G '' bigBox R k j) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun k => (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (20 / Real.pi) * (6 * volume (G '' S)) := by gcongr
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (by norm_num) hfin)

/-- The line shadow functions tend to `0` at almost every height. -/
lemma ae_tendsto_shadow {R : ℝ} (hR : 0 < R) {F g : ℂ → ℂ}
    (hF : ContinuousOn F (Icc (-2 * R) (2 * R) ×ℂ Icc 0 (4 * R)))
    (hSH : shadowSum R F < ⊤)
    (hAt : ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k), ediam (g '' topBox R k j) ^ 2 < ⊤) :
    ∀ᵐ y : ℝ, Tendsto (fun n => lineShadow R g F n y) atTop (𝓝 0) := by
  set A := ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k), ediam (g '' topBox R k j) ^ 2 with hA
  set T : ℕ → ℝ≥0∞ := fun n => ∑' m : ℕ, ShadowNull.shadowLevel R F (n + m) with hT
  have hTt : Tendsto T atTop (𝓝 0) :=
    (ENNReal.tendsto_sum_nat_add (ShadowNull.shadowLevel R F) hSH.ne).congr fun n =>
      tsum_congr fun m => by rw [Nat.add_comm]
  have hbound : ∀ n (t : ℝ≥0∞), ∫⁻ y, lineShadow R g F n y ≤ t * A + t⁻¹ * T n := by
    intro n t
    refine (lintegral_lineShadow_le hR hF n).trans ?_
    have hAn : ∑' m : ℕ, ∑ j ∈ Finset.range (2 ^ (n + m)),
        ediam (g '' topBox R (n + m) j) ^ 2 ≤ A :=
      ENNReal.tsum_comp_le_tsum_of_injective (f := fun m => n + m) (add_right_injective n)
        (fun k => ∑ j ∈ Finset.range (2 ^ k), ediam (g '' topBox R k j) ^ 2)
    calc ∑' m : ℕ, ∑ j ∈ Finset.range (2 ^ (n + m)),
          2 * (ediam (g '' topBox R (n + m) j) * ediam (F '' tent R (n + m) j))
        ≤ ∑' m : ℕ, ∑ j ∈ Finset.range (2 ^ (n + m)),
          (t * ediam (g '' topBox R (n + m) j) ^ 2 + t⁻¹ * ediam (F '' tent R (n + m) j) ^ 2) :=
          ENNReal.tsum_le_tsum fun m => Finset.sum_le_sum fun j _ =>
            two_mul_mul_le_mul_sq_add_inv_mul_sq _ _ _
      _ = t * ∑' m : ℕ, ∑ j ∈ Finset.range (2 ^ (n + m)), ediam (g '' topBox R (n + m) j) ^ 2 +
          t⁻¹ * T n := by
          rw [hT, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          refine tsum_congr fun m => ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rfl
      _ ≤ t * A + t⁻¹ * T n := by gcongr
  set Φ : ℝ → ℝ≥0∞ := fun y => ⨅ n, lineShadow R g F n y with hΦ
  have hΦm : Measurable Φ := Measurable.iInf fun n => measurable_lineShadow hR hF n
  have hΦle : ∀ n (t : ℝ≥0∞), ∫⁻ y, Φ y ≤ t * A + t⁻¹ * T n := fun n t =>
    (lintegral_mono fun y => iInf_le _ n).trans (hbound n t)
  have hΦt : ∀ t : ℝ≥0∞, t⁻¹ ≠ ⊤ → ∫⁻ y, Φ y ≤ t * A := by
    intro t ht
    have hlim : Tendsto (fun n => t * A + t⁻¹ * T n) atTop (𝓝 (t * A + t⁻¹ * 0)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hTt (Or.inr ht))
    rw [mul_zero, add_zero] at hlim
    exact ge_of_tendsto' hlim fun n => hΦle n t
  have hΦ0 : ∫⁻ y, Φ y = 0 := by
    have hlim : Tendsto (fun k : ℕ => (k : ℝ≥0∞)⁻¹ * A) atTop (𝓝 (0 * A)) :=
      ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hAt.ne)
    rw [zero_mul] at hlim
    exact le_antisymm (ge_of_tendsto' hlim fun k => hΦt _ (by simp)) zero_le
  have hae := (lintegral_eq_zero_iff hΦm).1 hΦ0
  filter_upwards [hae] with y hy
  have h := tendsto_atTop_iInf (antitone_lineShadow R g F y)
  rwa [show (⨅ n, lineShadow R g F n y) = 0 from hy] at h

/-- The line estimate: the charts need only cover the points of `K` on the segment, and the
derivative is asked for only at the points of the segment off `K`. -/
lemma norm_line_sub_le_local {K : Set ℂ} (hK : IsClosed K) {ι : Type*} [Fintype ι] {R : ℝ}
    (hR : 0 < R) {F : ι → ℂ → ℂ}
    (hF : ∀ i, ContinuousOn (F i) (Icc (-2 * R) (2 * R) ×ℂ Icc 0 (4 * R)))
    {E : ℂ → ℂ} (hE : Continuous E) {y a b : ℝ} (hab : a ≤ b) {γ : ℝ → ℂ}
    (hγ : IntegrableOn γ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, (t : ℂ) + y * I ∉ K →
      HasDerivAt (fun s : ℝ => E ((s : ℂ) + y * I)) (γ t) t)
    (hcov : ∀ t ∈ Icc a b, (t : ℂ) + y * I ∈ K →
      ∃ i, (t : ℂ) + y * I ∈ F i '' ((↑) '' Icc (-R) R))
    {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiam : ∀ i, ∀ j < 2 ^ n, ediam (F i '' tent R n j) ≤ ENNReal.ofReal δ)
    (hfin : ∀ i, lineShadow R (E ∘ F i) (F i) n y ≠ ⊤) :
    ‖E (b + y * I) - E (a + y * I) - ∫ t in a..b, γ t‖ ≤
      ∑ i, 3 * (lineShadow R (E ∘ F i) (F i) n y).toReal +
        ∫ t in Ioc a b ∩ {t : ℝ | (t : ℂ) + y * I ∈ cthickening δ K}, ‖γ t‖ := by
  classical
  set E₁ : ℝ → ℂ := fun t => E ((t : ℂ) + y * I) with hE₁
  set D : ι → ℕ → ℝ≥0∞ := fun i j => descShadow R (E ∘ F i) (F i) n j y with hD
  have hDle : ∀ i, ∀ j < 2 ^ n, D i j ≤ lineShadow R (E ∘ F i) (F i) n y := fun i j hj => by
    rw [← sum_descShadow_eq]
    exact Finset.single_le_sum (f := fun j => D i j) (fun _ _ => zero_le)
      (Finset.mem_range.2 hj)
  have hDfin : ∀ i, ∀ j < 2 ^ n, D i j ≠ ⊤ := fun i j hj =>
    ne_top_of_le_ne_top (hfin i) (hDle i j hj)
  have hline : Continuous fun t : ℝ => (t : ℂ) + y * I := by fun_prop
  set C : ι × ℕ → Set ℝ := fun p => {t | (t : ℂ) + y * I ∈ F p.1 '' ((↑) '' dyI R n p.2)}
    with hCdef
  set S : Set ℝ := Icc a b ∩ {t | (t : ℂ) + y * I ∈ K} with hSdef
  set s : Finset (ι × ℕ) :=
    (Finset.univ ×ˢ Finset.range (2 ^ n)).filter fun p => (C p ∩ S).Nonempty with hsdef
  set ω : ι × ℕ → ℝ := fun p => 3 * (D p.1 p.2).toReal with hω
  have hmem : ∀ p ∈ s, p.2 < 2 ^ n ∧ (C p ∩ S).Nonempty := fun p hp => by
    rw [hsdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact ⟨hp.1.2, hp.2⟩
  have hCmem : ∀ p : ι × ℕ, ∀ t ∈ C p, ∃ x ∈ dyI R n p.2, F p.1 x = (t : ℂ) + y * I := by
    rintro p t ⟨_, ⟨x, hx, rfl⟩, hxt⟩
    exact ⟨x, hx, hxt⟩
  have hC : ∀ p ∈ s, IsClosed (C p) := by
    intro p hp
    have hsub : ((↑) '' dyI R n p.2 : Set ℂ) ⊆ Icc (-2 * R) (2 * R) ×ℂ Icc 0 (4 * R) := by
      rintro _ ⟨x, hx, rfl⟩
      have := mem_chartBox_of_dyI hR (hmem p hp).1 hx le_rfl (by linarith : (0 : ℝ) ≤ 2 * R)
      rwa [show (x : ℂ) + ((0 : ℝ) : ℂ) * I = x by simp] at this
    have hcpt : IsCompact (F p.1 '' ((↑) '' dyI R n p.2)) :=
      ((isCompact_Icc.image continuous_ofReal).image_of_continuousOn ((hF p.1).mono hsub))
    exact hcpt.isClosed.preimage hline
  have hSc : IsClosed S := isClosed_Icc.inter (hK.preimage hline)
  have hloc : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Ioo u v ∩ S = ∅ →
      E₁ v - E₁ u = ∫ t in u..v, γ t := by
    intro u v hu huv hv hempty
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      ((hE.comp hline).continuousOn) (fun x hx => ?_)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le huv).2
        (hγ.mono_set (Icc_subset_Icc hu hv)))).symm
    refine hderiv x ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩ fun hxK => ?_
    exact (eq_empty_iff_forall_notMem.1 hempty) x
      ⟨hx, ⟨hu.trans hx.1.le, hx.2.le.trans hv⟩, hxK⟩
  have hcovS : S ⊆ ⋃ p ∈ s, C p := by
    intro t ht
    obtain ⟨i, hti⟩ := hcov t ht.1 ht.2
    obtain ⟨_, ⟨x, hx, rfl⟩, hxt⟩ := hti
    obtain ⟨j, hj, hxj⟩ := exists_dyI_of_mem_Icc hR.le hx n
    have htC : t ∈ C (i, j) := ⟨_, ⟨x, hxj, rfl⟩, hxt⟩
    refine mem_iUnion₂.2 ⟨(i, j), ?_, htC⟩
    rw [hsdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨Finset.mem_univ _, hj⟩, t, htC, ht⟩
  have hωC : ∀ p ∈ s, ∀ q ∈ C p ∩ Icc a b, ∀ r ∈ C p ∩ Icc a b, ‖E₁ q - E₁ r‖ ≤ ω p := by
    intro p hp q hq r hr
    obtain ⟨x, hx, hxq⟩ := hCmem p q hq.1
    obtain ⟨x', hx', hxr⟩ := hCmem p r hr.1
    have hyx : (F p.1 x).im = y := by rw [hxq]; simp
    have hyx' : (F p.1 x').im = y := by rw [hxr]; simp
    have hed := edist_le_three_descShadow (g := E ∘ F p.1) (F := F p.1) hR
      (hE.comp_continuousOn (hF p.1)) (hmem p hp).1 hx hx' hyx hyx'
    simp only [Function.comp_apply, hxq, hxr] at hed
    rw [← dist_eq_norm, dist_edist, hω]
    have hfin3 : 3 * D p.1 p.2 ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (hDfin _ _ (hmem p hp).1)
    calc (edist (E₁ q) (E₁ r)).toReal ≤ (3 * D p.1 p.2).toReal := ENNReal.toReal_mono hfin3 hed
      _ = 3 * (D p.1 p.2).toReal := by rw [ENNReal.toReal_mul]; norm_num
  have hchain := chain1D s C hC ω (fun p _ => by positivity) hab hγ hSc inter_subset_left hloc
    hcovS hωC
  have hsum : ∑ p ∈ s, ω p ≤ ∑ i, 3 * (lineShadow R (E ∘ F i) (F i) n y).toReal := by
    calc ∑ p ∈ s, ω p ≤ ∑ p ∈ Finset.univ ×ˢ Finset.range (2 ^ n), ω p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun p _ _ => by positivity
      _ = ∑ i, ∑ j ∈ Finset.range (2 ^ n), 3 * (D i j).toReal := Finset.sum_product _ _ _
      _ = ∑ i, 3 * (lineShadow R (E ∘ F i) (F i) n y).toReal := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, ← ENNReal.toReal_sum fun j hj =>
            hDfin i j (Finset.mem_range.1 hj), hD, sum_descShadow_eq]
  have hhull : Ioc a b ∩ ⋃ p ∈ s, convexHull ℝ (C p ∩ Icc a b) ⊆
      Ioc a b ∩ {t : ℝ | (t : ℂ) + y * I ∈ cthickening δ K} := by
    rintro t ⟨hta, ht⟩
    refine ⟨hta, ?_⟩
    obtain ⟨p, hp, htp⟩ := mem_iUnion₂.1 ht
    obtain ⟨t₀, ht₀C, ht₀S⟩ := (hmem p hp).2
    obtain ⟨x₀, hx₀, hx₀t⟩ := hCmem p t₀ ht₀C
    have hsub : C p ∩ Icc a b ⊆ Icc (t₀ - δ) (t₀ + δ) := by
      rintro r ⟨hrC, -⟩
      obtain ⟨x, hx, hxr⟩ := hCmem p r hrC
      have hd : edist (F p.1 x) (F p.1 x₀) ≤ ENNReal.ofReal δ :=
        (edist_le_ediam_of_mem (mem_image_of_mem _ (ofReal_mem_tent hR.le hx))
          (mem_image_of_mem _ (ofReal_mem_tent hR.le hx₀))).trans
          (hdiam p.1 p.2 (hmem p hp).1)
      rw [edist_le_ofReal hδ, hxr, hx₀t, dist_line] at hd
      exact ⟨by linarith [(abs_le.1 hd).1], by linarith [(abs_le.1 hd).2]⟩
    have ht' := convexHull_min hsub (convex_Icc _ _) htp
    refine mem_cthickening_of_dist_le _ _ δ K ht₀S.2 ?_
    rw [dist_line, abs_le]
    exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have hint : IntegrableOn (fun t => ‖γ t‖)
      (Ioc a b ∩ {t : ℝ | (t : ℂ) + y * I ∈ cthickening δ K}) :=
    (show IntegrableOn (fun t => ‖γ t‖) (Icc a b) volume from hγ.norm).mono_set
      (inter_subset_left.trans Ioc_subset_Icc_self)
  have hmono := setIntegral_mono_set hint
    (Eventually.of_forall fun _ => norm_nonneg _) hhull.eventuallyLE
  calc _ ≤ _ := hchain
    _ ≤ _ := add_le_add hsum hmono

/-- The line identity at a good height, for a segment in a disk. -/
lemma line_identity_local {K : Set ℂ} (hK : IsClosed K) {ι : Type*} [Fintype ι] {R : ℝ}
    (hR : 0 < R) {F : ι → ℂ → ℂ}
    (hF : ∀ i, ContinuousOn (F i) (Icc (-2 * R) (2 * R) ×ℂ Icc 0 (4 * R)))
    (hSH : ∀ i, shadowSum R (F i) < ⊤) {E : ℂ → ℂ} (hE : Continuous E) {h : ℂ → ℂ}
    (hm : Measurable h) (h0 : ∀ z ∈ K, h z = 0) {c : ℂ} {σ : ℝ}
    (hderiv : ∀ z ∈ ball c σ, z ∉ K → HasDerivAt E (h z) z)
    (hcov : K ∩ ball c σ ⊆ ⋃ i, F i '' ((↑) '' Icc (-R) R)) {y : ℝ}
    (hy1 : Integrable fun t : ℝ => h ((t : ℂ) + y * I))
    (hy2 : ∀ i, Tendsto (fun n => lineShadow R (E ∘ F i) (F i) n y) atTop (𝓝 0))
    {a b : ℝ} (hab : a ≤ b) (hseg : ∀ t ∈ Icc a b, (t : ℂ) + y * I ∈ ball c σ) :
    E (b + y * I) - E (a + y * I) = ∫ t in a..b, h (t + y * I) := by
  set γ : ℝ → ℂ := fun t => h ((t : ℂ) + y * I) with hγdef
  have hline : Continuous fun t : ℝ => (t : ℂ) + y * I := by fun_prop
  have hmeas : Measurable γ := hm.comp hline.measurable
  have hint : IntegrableOn γ (Icc a b) := hy1.integrableOn
  have hder : ∀ t ∈ Ioo a b, (t : ℂ) + y * I ∉ K →
      HasDerivAt (fun s : ℝ => E ((s : ℂ) + y * I)) (γ t) t := by
    intro t ht htK
    have h1 := hderiv _ (hseg t (Ioo_subset_Icc_self ht)) htK
    have h2 := h1.comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).add_const (y * I))
    rw [mul_one] at h2
    exact h2.comp_ofReal
  have hcov' : ∀ t ∈ Icc a b, (t : ℂ) + y * I ∈ K →
      ∃ i, (t : ℂ) + y * I ∈ F i '' ((↑) '' Icc (-R) R) :=
    fun t ht htK => mem_iUnion.1 (hcov ⟨htK, hseg t ht⟩)
  set X := E (b + y * I) - E (a + y * I) - ∫ t in a..b, h (t + y * I) with hX
  suffices hkey : ∀ η > 0, ‖X‖ < η by
    by_contra hne
    have := hkey ‖X‖ (norm_pos_iff.2 (sub_ne_zero.2 hne))
    exact lt_irrefl _ this
  intro η hη
  set A : ℝ → Set ℝ := fun δ => {t : ℝ | (t : ℂ) + y * I ∈ cthickening δ K} with hA
  have hAm : ∀ δ, MeasurableSet (A δ) := fun δ =>
    (isClosed_cthickening.preimage hline).measurableSet
  have hJ : Tendsto (fun δ => ∫ t in Ioc a b, (A δ).indicator (fun t => ‖γ t‖) t)
      (𝓝 (0 : ℝ)) (𝓝 (∫ t in Ioc a b, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖γ t‖)
      (Eventually.of_forall fun δ => (hmeas.norm.indicator (hAm δ)).aestronglyMeasurable)
      (Eventually.of_forall fun δ => Eventually.of_forall fun t => ?_)
      ((show IntegrableOn (fun t => ‖γ t‖) (Icc a b) volume from hint.norm).mono_set
        Ioc_subset_Icc_self)
      (Eventually.of_forall fun t => ?_)
    · exact (norm_indicator_le_norm_self _ _).trans (norm_norm _).le
    · by_cases htK : (t : ℂ) + y * I ∈ K
      · have hγ0 : γ t = 0 := h0 _ htK
        refine tendsto_const_nhds.congr fun δ => ?_
        by_cases htA : t ∈ A δ
        · simp [indicator_of_mem htA, hγ0]
        · simp [indicator_of_notMem htA]
      · have hev := eventually_notMem_cthickening_of_infEDist_pos
          (E := K) (x := (t : ℂ) + y * I) (by rwa [hK.closure_eq])
        refine tendsto_const_nhds.congr' (hev.mono fun δ hδ => ?_)
        exact (indicator_of_notMem (show t ∉ A δ from hδ) _).symm
  rw [integral_zero] at hJ
  obtain ⟨δ, hδJ, hδ⟩ := ((((hJ.eventually (gt_mem_nhds (half_pos hη))).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))).exists
  have hδJ' : ∫ t in Ioc a b ∩ {t : ℝ | (t : ℂ) + y * I ∈ cthickening δ K}, ‖γ t‖ < η / 2 := by
    rw [integral_indicator (hAm δ), Measure.restrict_restrict (hAm δ), inter_comm] at hδJ
    exact hδJ
  have hD : Tendsto (fun n => ∑ i, 3 * (lineShadow R (E ∘ F i) (F i) n y).toReal) atTop
      (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ =>
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hy2 i)).const_mul 3
    simpa using this
  have ev1 := hD.eventually (gt_mem_nhds (half_pos hη))
  have ev2 : ∀ᶠ n in atTop, ∀ i, lineShadow R (E ∘ F i) (F i) n y ≠ ⊤ :=
    eventually_all.2 fun i => ((hy2 i).eventually (gt_mem_nhds zero_lt_one)).mono
      fun n hn => ne_top_of_lt hn
  have ev3 : ∀ᶠ n in atTop, ∀ i, ∀ j < 2 ^ n,
      ediam (F i '' tent R n j) ≤ ENNReal.ofReal δ := by
    refine eventually_all.2 fun i => ?_
    have hc : (0 : ℝ≥0∞) < ENNReal.ofReal δ ^ 2 :=
      ENNReal.pow_pos (ENNReal.ofReal_pos.2 (show (0 : ℝ) < δ from hδ)) 2
    have hlev : Tendsto (ShadowNull.shadowLevel R (F i)) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hSH i).ne
    refine (hlev.eventually (gt_mem_nhds hc)).mono fun n hn j hj => ?_
    by_contra hcon
    have h1 : ENNReal.ofReal δ ^ 2 ≤ ediam (F i '' tent R n j) ^ 2 :=
      pow_le_pow_left₀ zero_le (not_le.1 hcon).le 2
    have h2 : ediam (F i '' tent R n j) ^ 2 ≤ ShadowNull.shadowLevel R (F i) n :=
      Finset.single_le_sum (f := fun j => ediam (F i '' tent R n j) ^ 2)
        (fun _ _ => zero_le) (Finset.mem_range.2 hj)
    exact absurd (h1.trans h2) (not_le.2 hn)
  obtain ⟨n, hn1, hn2, hn3⟩ := (ev1.and (ev2.and ev3)).exists
  have hbound := norm_line_sub_le_local hK hR hF hE hab hint hder hcov' (le_of_lt hδ) hn3 hn2
  calc ‖X‖ ≤ _ := hbound
    _ < η / 2 + η / 2 := add_lt_add hn1 hδJ'
    _ = η := add_halves η

/-- A function integrable on the plane is integrable on almost every horizontal line. -/
lemma ae_integrable_slice {h : ℂ → ℂ} (hi : Integrable h) :
    ∀ᵐ y : ℝ, Integrable fun t : ℝ => h ((t : ℂ) + y * I) := by
  have h1 := ((volume_preserving_equiv_real_prod.symm _).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).2 hi
  have h2 : Integrable (fun p : ℝ × ℝ => h ((p.1 : ℂ) + p.2 * I)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine h1.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply, measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]
  exact h2.prod_left_ae

/-- The line identity on almost every horizontal line, for all segments in the disk. -/
lemma ae_line_identity {K : Set ℂ} (hK : IsClosed K) {ι : Type*} [Fintype ι] {R : ℝ}
    (hR : 0 < R) {F : ι → ℂ → ℂ}
    (hF : ∀ i, ContinuousOn (F i) (Icc (-2 * R) (2 * R) ×ℂ Icc 0 (4 * R)))
    (hSH : ∀ i, shadowSum R (F i) < ⊤) {E : ℂ → ℂ} (hE : Continuous E)
    (htop : ∀ i, ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k),
      ediam ((E ∘ F i) '' topBox R k j) ^ 2 < ⊤)
    {h : ℂ → ℂ} (hm : Measurable h) (hint : Integrable h) (h0 : ∀ z ∈ K, h z = 0)
    {c : ℂ} {σ : ℝ} (hderiv : ∀ z ∈ ball c σ, z ∉ K → HasDerivAt E (h z) z)
    (hcov : K ∩ ball c σ ⊆ ⋃ i, F i '' ((↑) '' Icc (-R) R)) :
    ∀ᵐ y : ℝ, ∀ a b : ℝ, (∀ t ∈ uIcc a b, (t : ℂ) + y * I ∈ ball c σ) →
      E (b + y * I) - E (a + y * I) = ∫ t in a..b, h (t + y * I) := by
  have h2 : ∀ᵐ y : ℝ, ∀ i, Tendsto (fun n => lineShadow R (E ∘ F i) (F i) n y) atTop (𝓝 0) :=
    ae_all_iff.2 fun i => ae_tendsto_shadow hR (hF i) (hSH i) (htop i)
  filter_upwards [ae_integrable_slice hint, h2] with y hy1 hy2
  intro a b hseg
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hseg
    exact line_identity_local hK hR hF hSH hE hm h0 hderiv hcov hy1 hy2 hab hseg
  · rw [uIcc_of_ge hba] at hseg
    have := line_identity_local hK hR hF hSH hE hm h0 hderiv hcov hy1 hy2 hba hseg
    rw [intervalIntegral.integral_symm] at this
    linear_combination -this

/-- Morera from lines, in a disk. -/
lemma differentiableOn_ball_of_lines {e g : ℂ → ℂ} (he : Continuous e)
    (hg : LocallyIntegrable g volume) {c : ℂ} {σ : ℝ}
    (hh : ∀ᵐ y : ℝ, ∀ a b : ℝ, (∀ t ∈ uIcc a b, (t : ℂ) + y * I ∈ ball c σ) →
      e (b + y * I) - e (a + y * I) = ∫ t in a..b, g (t + y * I))
    (hv : ∀ᵐ x : ℝ, ∀ a b : ℝ, (∀ t ∈ uIcc a b, (x : ℂ) + t * I ∈ ball c σ) →
      e (x + b * I) - e (x + a * I) = I * ∫ t in a..b, g (x + t * I)) :
    DifferentiableOn ℂ e (ball c σ) := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_ball).1
    ⟨?_, he.continuousOn⟩
  intro z w hrect
  rw [eq_neg_iff_add_eq_zero, wedgeIntegral_add_wedgeIntegral_eq]
  have hin : ∀ x ∈ uIcc z.re w.re, ∀ y ∈ uIcc z.im w.im, (x : ℂ) + y * I ∈ ball c σ := by
    intro x hx y hy
    refine hrect ?_
    refine mem_reProdIm.2 ⟨?_, ?_⟩
    · simpa using hx
    · simpa using hy
  set a := z.re
  set b := w.re
  set c' := z.im
  set d := w.im
  have hcont : ∀ s : ℝ, Continuous fun x : ℝ => e (x + s * I) := fun s => by fun_prop
  have hcont' : ∀ s : ℝ, Continuous fun y : ℝ => e (s + y * I) := fun s => by fun_prop
  have H1 : (∫ x : ℝ in a..b, e (x + c' * I)) - (∫ x : ℝ in a..b, e (x + d * I)) =
      -(I * ∫ x : ℝ in a..b, ∫ y : ℝ in c'..d, g (x + y * I)) := by
    rw [← intervalIntegral.integral_sub ((hcont c').intervalIntegrable _ _)
        ((hcont d).intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae (hv.mono fun x hx hxm => ?_)
    rw [← hx c' d (fun t ht => hin x (uIoc_subset_uIcc hxm) t ht)]
    ring
  have H2 : I • (∫ y : ℝ in c'..d, e (b + y * I)) - I • (∫ y : ℝ in c'..d, e (a + y * I)) =
      I * ∫ y : ℝ in c'..d, ∫ x : ℝ in a..b, g (x + y * I) := by
    rw [smul_eq_mul, smul_eq_mul, ← mul_sub,
      ← intervalIntegral.integral_sub ((hcont' b).intervalIntegrable _ _)
        ((hcont' a).intervalIntegrable _ _)]
    congr 1
    exact intervalIntegral.integral_congr_ae (hh.mono fun y hy hym =>
      hy a b (fun t ht => hin t ht y (uIoc_subset_uIcc hym)))
  have hswap : (∫ x : ℝ in a..b, ∫ y : ℝ in c'..d, g (x + y * I)) =
      ∫ y : ℝ in c'..d, ∫ x : ℝ in a..b, g (x + y * I) :=
    MeasureTheory.intervalIntegral_intervalIntegral_swap
      (F := fun x y => g (x + y * I))
      (integrableOn_uIoc_prod_of_locallyIntegrable hg a b c' d)
  rw [add_sub_assoc, H1, H2, hswap]
  ring

/-- The dyadic subchart number `j` of level `m`. -/
def sub (R : ℝ) (F : ℂ → ℂ) (m j : ℕ) : ℂ → ℂ :=
  fun z => F (((-R + (j + 1 / 2) * dyLen R m : ℝ) : ℂ) + ((((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) * z)

/-- The affine map behind `sub`, in coordinates. -/
lemma affine_re_im (a s : ℝ) (z : ℂ) :
    ((a : ℂ) + (s : ℂ) * z).re = a + s * z.re ∧ ((a : ℂ) + (s : ℂ) * z).im = s * z.im := by
  simp

lemma affine_mem_box {R : ℝ} (hR : 0 < R) {m j : ℕ} (hj : j < 2 ^ m) {z : ℂ}
    (hz : z ∈ Icc (-2 * R) (2 * R) ×ℂ Icc 0 (4 * R)) :
    ((-R + (j + 1 / 2) * dyLen R m : ℝ) : ℂ) + ((((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) * z ∈
      Icc (-2 * R) (2 * R) ×ℂ Icc 0 (4 * R) := by
  set s : ℝ := ((2 : ℝ) ^ m)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hℓ : dyLen R m = 2 * R * s := by rw [dyLen, hs, div_eq_mul_inv]
  have hj' : ((j : ℝ) + 1) * s ≤ 1 := by
    have h1 : ((j : ℝ) + 1) ≤ (2 : ℝ) ^ m := by exact_mod_cast hj
    calc ((j : ℝ) + 1) * s ≤ (2 : ℝ) ^ m * s := mul_le_mul_of_nonneg_right h1 hs0.le
      _ = 1 := mul_inv_cancel₀ (by positivity)
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_reProdIm.1 hz
  have hjs : 0 ≤ (j : ℝ) * s := by positivity
  have e := affine_re_im (-R + (j + 1 / 2) * dyLen R m) s z
  have l1 : s * (-2 * R) ≤ s * z.re := mul_le_mul_of_nonneg_left h1 hs0.le
  have l2 : s * z.re ≤ s * (2 * R) := mul_le_mul_of_nonneg_left h2 hs0.le
  have l3 : (((j : ℝ) + 1) * s) * R ≤ 1 * R := mul_le_mul_of_nonneg_right hj' hR.le
  have l4 : 0 ≤ ((j : ℝ) * s) * R := mul_nonneg hjs hR.le
  have l5 : s * R ≤ 1 * R := mul_le_mul_of_nonneg_right hs1 hR.le
  have l6 : s * z.im ≤ 1 * z.im := mul_le_mul_of_nonneg_right hs1 h3
  refine mem_reProdIm.2 ⟨?_, ?_⟩
  · rw [e.1, hℓ]
    constructor <;> nlinarith
  · rw [e.2]
    exact ⟨mul_nonneg hs0.le h3, by linarith⟩

lemma affine_mem_H {a : ℝ} {m : ℕ} {z : ℂ} (hz : z ∈ H) :
    (a : ℂ) + ((((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) * z ∈ H := by
  show 0 < ((a : ℂ) + ((((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) * z).im
  rw [(affine_re_im a _ z).2]
  exact mul_pos (by positivity) hz

lemma isChart_sub {K : Set ℂ} {R : ℝ} {F : ℂ → ℂ} (hF : IsChart K R F) {m j : ℕ}
    (hj : j < 2 ^ m) : IsChart K R (sub R F m j) where
  pos := hF.pos
  cont := hF.cont.comp (by fun_prop) fun _ hz => affine_mem_box hF.pos hj hz
  holo := hF.holo.comp (by fun_prop) fun _ hz => affine_mem_H hz
  inj := fun z hz w hw h => by
    have h1 := hF.inj (affine_mem_H hz) (affine_mem_H hw) h
    have hs : ((((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (inv_ne_zero (pow_ne_zero m (two_ne_zero' ℝ)))
    exact mul_left_cancel₀ hs (add_left_cancel h1)
  mapsTo := fun _ hz => hF.mapsTo (affine_mem_H hz)

/-- The shadow sum of a dyadic subchart is at most that of the chart. -/
lemma shadowSum_sub_le {R : ℝ} (F : ℂ → ℂ) {m j : ℕ} (hj : j < 2 ^ m) :
    shadowSum R (sub R F m j) ≤ shadowSum R F := by
  have key : ∀ k, ∑ i ∈ Finset.range (2 ^ k), ediam (sub R F m j '' tent R k i) ^ 2 ≤
      ∑ i ∈ Finset.range (2 ^ (m + k)), ediam (F '' tent R (m + k) i) ^ 2 := by
    intro k
    have hlen : dyLen R (m + k) = ((2 : ℝ) ^ m)⁻¹ * dyLen R k := by
      simp only [dyLen, pow_add]
      field_simp
    have hlen' : dyLen R m = 2 ^ k * dyLen R (m + k) := by
      simp only [dyLen, pow_add]
      field_simp
    have hcen : -R + (j + 1 / 2) * dyLen R m + ((2 : ℝ) ^ m)⁻¹ * -R = -R + j * dyLen R m := by
      simp only [dyLen]
      field_simp
      ring
    have hsub : ∀ i, sub R F m j '' tent R k i ⊆ F '' tent R (m + k) (j * 2 ^ k + i) := by
      rintro i _ ⟨z, hz, rfl⟩
      refine ⟨_, ?_, rfl⟩
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_reProdIm.1 hz
      have hs0 : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := by positivity
      have e := affine_re_im (-R + (j + 1 / 2) * dyLen R m) (((2 : ℝ) ^ m)⁻¹) z
      have l1 := mul_le_mul_of_nonneg_left h1 hs0.le
      have l2 := mul_le_mul_of_nonneg_left h2 hs0.le
      have l4 := mul_le_mul_of_nonneg_left h4 hs0.le
      have hcast : (((j * 2 ^ k + i : ℕ)) : ℝ) * dyLen R (m + k) =
          j * dyLen R m + i * dyLen R (m + k) := by
        rw [hlen']
        push_cast
        ring
      have r1 : ((2 : ℝ) ^ m)⁻¹ * (-R + i * dyLen R k) =
          ((2 : ℝ) ^ m)⁻¹ * -R + i * dyLen R (m + k) := by rw [hlen]; ring
      have r2 : ((2 : ℝ) ^ m)⁻¹ * (-R + (i + 1) * dyLen R k) =
          ((2 : ℝ) ^ m)⁻¹ * -R + (i + 1) * dyLen R (m + k) := by rw [hlen]; ring
      refine mem_reProdIm.2 ⟨?_, ?_⟩
      · rw [e.1]
        constructor
        · show -R + (((j * 2 ^ k + i : ℕ)) : ℝ) * dyLen R (m + k) ≤ _
          linarith
        · show _ ≤ -R + ((((j * 2 ^ k + i : ℕ)) : ℝ) + 1) * dyLen R (m + k)
          rw [add_one_mul, hcast]
          linarith
      · rw [e.2]
        exact ⟨mul_nonneg hs0.le h3, by rw [hlen]; exact l4⟩
    have hinj : InjOn (fun i => j * 2 ^ k + i) (Finset.range (2 ^ k) : Set ℕ) :=
      fun _ _ _ _ h => Nat.add_left_cancel h
    have himg : (Finset.range (2 ^ k)).image (fun i => j * 2 ^ k + i) ⊆
        Finset.range (2 ^ (m + k)) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_range] at hi ⊢
      calc j * 2 ^ k + i < (j + 1) * 2 ^ k := by rw [add_one_mul]; omega
        _ ≤ 2 ^ m * 2 ^ k := Nat.mul_le_mul_right _ hj
        _ = 2 ^ (m + k) := (pow_add _ _ _).symm
    calc ∑ i ∈ Finset.range (2 ^ k), ediam (sub R F m j '' tent R k i) ^ 2
        ≤ ∑ i ∈ Finset.range (2 ^ k), ediam (F '' tent R (m + k) (j * 2 ^ k + i)) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ zero_le (ediam_mono (hsub i)) 2
      _ = ∑ x ∈ (Finset.range (2 ^ k)).image (fun i => j * 2 ^ k + i),
            ediam (F '' tent R (m + k) x) ^ 2 := (Finset.sum_image (f := fun x => ediam (F '' tent R (m + k) x) ^ 2) hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset himg
  refine (ENNReal.tsum_le_tsum key).trans ?_
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun k => m + k) (add_right_injective m)
    (fun n => ∑ i ∈ Finset.range (2 ^ n), ediam (F '' tent R n i) ^ 2)

/-- Dyadic subcharts of a small enough level have small images of their rectangles. -/
lemma eventually_dist_sub_lt {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Icc (-2 * R) (2 * R) ×ℂ Icc 0 (4 * R))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ j < 2 ^ m, ∀ z ∈ Icc (-2 * R) (2 * R) ×ℂ Icc 0 (4 * R),
      ∀ w ∈ Icc (-2 * R) (2 * R) ×ℂ Icc 0 (4 * R),
        dist (sub R F m j z) (sub R F m j w) < ε := by
  have hu := (isCompact_Icc.reProdIm isCompact_Icc).uniformContinuousOn_of_continuous hF
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  have hlim : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹ * (8 * R)) atTop (𝓝 (0 * (8 * R))) :=
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).mul_const _
  rw [zero_mul] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with m hm j hj z hz w hw
  refine hδF _ (affine_mem_box hR hj hz) _ (affine_mem_box hR hj hw) (lt_of_le_of_lt ?_ hm)
  have hs0 : (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹ := by positivity
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hs0]
  refine mul_le_mul_of_nonneg_left ?_ hs0
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_reProdIm.1 hz
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := mem_reProdIm.1 hw
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 : |(z - w).re| ≤ 4 * R := by
    rw [sub_re, abs_le]; exact ⟨by linarith, by linarith⟩
  have h2 : |(z - w).im| ≤ 4 * R := by
    rw [sub_im, abs_le]; exact ⟨by linarith, by linarith⟩
  linarith

end SeamRemovable

open SeamRemovable

/-- **Local removability.** A continuous injective function on an open set which is holomorphic
there off `K` is holomorphic on the whole set. `K` need not lie in `Ω`. -/
theorem differentiableOn_of_shadow {K : Set ℂ} (hK : IsCompact K) {ι : Type*} [Fintype ι] {R : ℝ}
    {F : ι → ℂ → ℂ} (hF : ∀ i, IsChart K R (F i)) (hSH : ∀ i, shadowSum R (F i) < ⊤)
    (hcov : K ⊆ ⋃ i, F i '' ((↑) '' Set.Icc (-R) R))
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {g : ℂ → ℂ} (hg : ContinuousOn g Ω) (hinj : InjOn g Ω)
    (hd : DifferentiableOn ℂ g (Ω \ K)) : DifferentiableOn ℂ g Ω := by
  classical
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hKe : K = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨i, -⟩ := mem_iUnion.1 (hcov hz)
      exact hι.false i
    exact (hd.mono (by rw [hKe, sdiff_empty])).differentiableAt (hΩ.mem_nhds hz₀)
  have hR : 0 < R := (hF hι.some).pos
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ z₀ hz₀
  set ρ := ε / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  have hDΩ : closedBall z₀ (3 * ρ) ⊆ Ω :=
    (closedBall_subset_ball (by rw [hρdef]; linarith)).trans hεΩ
  set U := ball z₀ (3 * ρ) with hUdef
  have hUΩ : U ⊆ Ω := ball_subset_closedBall.trans hDΩ
  -- a continuous function on the plane equal to `g` near `z₀`
  obtain ⟨E₀, hE₀⟩ := ContinuousMap.exists_restrict_eq (isClosed_closedBall (x := z₀) (ε := 3 * ρ))
    ⟨(closedBall z₀ (3 * ρ)).domRestrict g, (hg.mono hDΩ).domRestrict⟩
  set E : ℂ → ℂ := ⇑E₀ with hEdef
  have hE : Continuous E := E₀.continuous
  have hEg : EqOn E g U := fun z hz => by
    have := DFunLike.congr_fun hE₀ ⟨z, ball_subset_closedBall hz⟩
    exact this
  have hUK : IsOpen (U \ K) := isOpen_ball.sdiff hK.isClosed
  have hEd : DifferentiableOn ℂ E (U \ K) :=
    (hd.mono (sdiff_subset_sdiff_left hUΩ)).congr fun z hz => hEg hz.1
  have hEinj : InjOn E U := (hinj.mono hUΩ).congr hEg.symm
  -- the density
  set h : ℂ → ℂ := (U \ K).indicator (deriv E) with hhdef
  have hm : Measurable h := (measurable_deriv E).indicator hUK.measurableSet
  have hint : Integrable h := by
    rw [hhdef, integrable_indicator_iff hUK.measurableSet]
    refine ⟨(measurable_deriv E).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have h1 : ∫⁻ z in U \ K, ‖deriv E z‖ₑ ≤ ∫⁻ z in U \ K, (1 + ‖deriv E z‖ₑ ^ 2) :=
      lintegral_mono fun z => le_one_add_sq _
    rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
      Measure.restrict_apply MeasurableSet.univ, univ_inter,
      ← volume_image_eq_lintegral_normSq_deriv hUK hEd (hEinj.mono sdiff_subset)] at h1
    refine lt_of_le_of_lt h1 (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · exact lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top
    · have hsub : E '' (U \ K) ⊆ E '' closedBall z₀ (3 * ρ) :=
        image_mono (sdiff_subset.trans ball_subset_closedBall)
      exact lt_of_le_of_lt (measure_mono hsub)
        ((isCompact_closedBall _ _).image hE).measure_lt_top
  have h0 : ∀ z ∈ K, h z = 0 := fun z hz => indicator_of_notMem (fun hzU => hzU.2 hz) _
  have hderiv : ∀ z ∈ ball z₀ ρ, z ∉ K → HasDerivAt E (h z) z := by
    intro z hz hzK
    have hzU : z ∈ U \ K := ⟨ball_subset_ball (by linarith) hz, hzK⟩
    rw [hhdef, indicator_of_mem hzU]
    exact (hEd.differentiableAt (hUK.mem_nhds hzU)).hasDerivAt
  -- small dyadic subcharts
  set B : Set ℂ := Icc (-2 * R) (2 * R) ×ℂ Icc 0 (4 * R) with hBdef
  have hev : ∀ᶠ m in atTop, ∀ i, ∀ j < 2 ^ m, ∀ z ∈ B, ∀ w ∈ B,
      dist (sub R (F i) m j z) (sub R (F i) m j w) < ρ :=
    eventually_all.2 fun i => eventually_dist_sub_lt hR (hF i).cont hρ
  obtain ⟨m, hmsmall⟩ := hev.exists
  set J := {p : ι × Fin (2 ^ m) // ∃ z ∈ B, sub R (F p.1) m p.2 z ∈ closedBall z₀ ρ} with hJ
  set G : J → ℂ → ℂ := fun p => sub R (F p.1.1) m p.1.2 with hG
  have hGchart : ∀ p : J, IsChart K R (G p) := fun p => isChart_sub (hF p.1.1) p.1.2.isLt
  have hGSH : ∀ p : J, shadowSum R (G p) < ⊤ := fun p =>
    (shadowSum_sub_le (F p.1.1) p.1.2.isLt).trans_lt (hSH p.1.1)
  have hGU : ∀ p : J, MapsTo (G p) B U := by
    intro p z hz
    obtain ⟨w, hw, hwρ⟩ := p.2
    have h1 := hmsmall p.1.1 p.1.2 p.1.2.isLt z hz w hw
    have h2 := dist_triangle (G p z) (G p w) z₀
    rw [mem_closedBall] at hwρ
    rw [hUdef, mem_ball]
    change dist (G p z) (G p w) < ρ at h1
    change dist (G p w) z₀ ≤ ρ at hwρ
    linarith
  have hGcov : K ∩ ball z₀ ρ ⊆ ⋃ p : J, G p '' ((↑) '' Icc (-R) R) := by
    rintro z ⟨hzK, hzρ⟩
    obtain ⟨i, x, hx, hxz⟩ := mem_iUnion.1 (hcov hzK)
    obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨j, hj, htj⟩ := exists_dyI_of_mem_Icc hR.le ht m
    set s : ℝ := ((2 : ℝ) ^ m)⁻¹ with hs
    have hs0 : 0 < s := by positivity
    set a : ℝ := -R + (j + 1 / 2) * dyLen R m with ha
    set u : ℝ := (t - a) / s with hu
    have hℓ : dyLen R m = 2 * R * s := by rw [dyLen, hs, div_eq_mul_inv]
    have huI : u ∈ Icc (-R) R := by
      obtain ⟨h1, h2⟩ := htj
      have e1 : a - R * s = -R + j * dyLen R m := by rw [ha, hℓ]; ring
      have e2 : a + R * s = -R + (j + 1) * dyLen R m := by rw [ha, hℓ]; ring
      rw [hu]
      constructor
      · rw [le_div_iff₀ hs0]; linarith
      · rw [div_le_iff₀ hs0]; linarith
    have huz : sub R (F i) m j (u : ℂ) = z := by
      have : (a : ℂ) + (s : ℂ) * (u : ℂ) = (t : ℂ) := by
        have : a + s * u = t := by
          rw [hu, mul_div_cancel₀ _ hs0.ne']; ring
        exact_mod_cast this
      show F i ((a : ℂ) + (s : ℂ) * (u : ℂ)) = z
      rw [this]; exact hxz
    have huB : (u : ℂ) ∈ B := by
      refine mem_reProdIm.2 ⟨?_, ?_⟩
      · rw [ofReal_re]; exact ⟨by linarith [huI.1], by linarith [huI.2]⟩
      · rw [ofReal_im]; exact ⟨le_rfl, by linarith⟩
    have hp : ∃ w ∈ B, sub R (F i) m j w ∈ closedBall z₀ ρ :=
      ⟨u, huB, by rw [huz]; exact ball_subset_closedBall hzρ⟩
    refine mem_iUnion.2 ⟨⟨(i, ⟨j, hj⟩), hp⟩, (u : ℂ), ⟨u, huI, rfl⟩, huz⟩
  -- `E` after a subchart is conformal on a layer
  have hSB : layerOpen R (5 * dyLen R 0 / 4) ⊆ B := by
    intro z hz
    rw [layerOpen, mem_reProdIm, dyLen_zero] at hz
    exact mem_reProdIm.2 ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      hz.2.1.le, by linarith [hz.2.2]⟩
  have htop : ∀ p : J, ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k),
      ediam ((E ∘ G p) '' topBox R k j) ^ 2 < ⊤ := by
    intro p
    have hSH' : layerOpen R (5 * dyLen R 0 / 4) ⊆ H := layerOpen_subset_H hR.le _
    have hmaps : MapsTo (G p) (layerOpen R (5 * dyLen R 0 / 4)) (U \ K) :=
      fun z hz => ⟨hGU p (hSB hz), (hGchart p).mapsTo (hSH' hz)⟩
    refine tsum_topBox_lt_top hR (hE.comp_continuousOn (hGchart p).cont)
      (hEd.comp ((hGchart p).holo.mono hSH') hmaps) ?_
    exact hEinj.comp ((hGchart p).inj.mono hSH') fun z hz => (hmaps hz).1
  -- horizontal lines
  have hh := ae_line_identity hK.isClosed hR (fun p => (hGchart p).cont) hGSH hE htop hm hint h0
    hderiv hGcov
  -- vertical lines, by rotation
  set K' : Set ℂ := (fun w => I * w) ⁻¹' K with hK'
  set E' : ℂ → ℂ := fun w => E (I * w) with hE'
  set h' : ℂ → ℂ := fun w => I * h (I * w) with hh'
  have hK'c : IsClosed K' := hK.isClosed.preimage (by fun_prop)
  have hE'c : Continuous E' := hE.comp (by fun_prop)
  have hm' : Measurable h' := (hm.comp (measurable_const_mul I)).const_mul I
  have hint' : Integrable h' := by
    let r : ℂ ≃ₗᵢ[ℝ] ℂ :=
      { toFun := fun w => I * w
        invFun := fun w => -I * w
        map_add' := mul_add I
        map_smul' := fun a w => by simp only [RingHom.id_apply, real_smul]; ring
        left_inv := fun w => by
          show -I * (I * w) = w
          rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
        right_inv := I_mul_neg_I_mul
        norm_map' := fun w => by
          show ‖I * w‖ = ‖w‖
          rw [norm_mul, norm_I, one_mul] }
    have h1 := ((LinearIsometryEquiv.measurePreserving r).integrable_comp_emb
      r.toHomeomorph.measurableEmbedding).2 hint
    exact h1.const_mul I
  have h0' : ∀ z ∈ K', h' z = 0 := fun z hz => by
    show I * h (I * z) = 0
    rw [h0 _ hz, mul_zero]
  have hdist : ∀ w : ℂ, dist (I * w) z₀ = dist w (-I * z₀) := by
    intro w
    rw [dist_eq_norm, dist_eq_norm,
      show I * w - z₀ = I * (w - -I * z₀) by rw [mul_sub, I_mul_neg_I_mul],
      norm_mul, norm_I, one_mul]
  have hderiv' : ∀ z ∈ ball (-I * z₀) ρ, z ∉ K' → HasDerivAt E' (h' z) z := by
    intro z hz hzK
    have hz' : I * z ∈ ball z₀ ρ := by rw [mem_ball, hdist]; exact hz
    have h1 := (hderiv _ hz' hzK).comp z ((hasDerivAt_id z).const_mul I)
    rw [mul_one] at h1
    have h2 : h' z = h (I * z) * I := mul_comm _ _
    rw [h2]
    exact h1
  have hGcov' : K' ∩ ball (-I * z₀) ρ ⊆
      ⋃ p : J, (fun z => -I * G p z) '' ((↑) '' Icc (-R) R) := by
    rintro w ⟨hwK, hwρ⟩
    have hw' : I * w ∈ ball z₀ ρ := by rw [mem_ball, hdist]; exact hwρ
    obtain ⟨p, z, hz, hzw⟩ := mem_iUnion.1 (hGcov ⟨hwK, hw'⟩)
    refine mem_iUnion.2 ⟨p, z, hz, ?_⟩
    simp only [hzw, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have htop' : ∀ p : J, ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k),
      ediam ((E' ∘ fun z => -I * G p z) '' topBox R k j) ^ 2 < ⊤ := by
    intro p
    have : (E' ∘ fun z => -I * G p z) = E ∘ G p := by
      funext z
      simp only [Function.comp_apply, hE', I_mul_neg_I_mul]
    rw [this]
    exact htop p
  have hH := ae_line_identity hK'c hR (fun p => (isChart_rot (hGchart p)).cont)
    (fun p => by rw [shadowSum_rot]; exact hGSH p) hE'c htop' hm' hint' h0' hderiv' hGcov'
  have hv : ∀ᵐ x : ℝ, ∀ a b : ℝ, (∀ t ∈ uIcc a b, (x : ℂ) + t * I ∈ ball z₀ ρ) →
      E (x + b * I) - E (x + a * I) = I * ∫ t in a..b, h (x + t * I) := by
    have hH2 : ∀ᵐ y : ℝ, ∀ a b : ℝ,
        (∀ t ∈ uIcc a b, ((-y : ℝ) : ℂ) + t * I ∈ ball z₀ ρ) →
        E (((-y : ℝ) : ℂ) + b * I) - E (((-y : ℝ) : ℂ) + a * I)
          = I * ∫ t in a..b, h (((-y : ℝ) : ℂ) + t * I) := by
      filter_upwards [hH] with y hy a b hseg
      have hseg' : ∀ t ∈ uIcc a b, (t : ℂ) + y * I ∈ ball (-I * z₀) ρ := by
        intro t ht
        rw [mem_ball, ← hdist, I_mul_line]
        exact hseg t ht
      have h1 := hy a b hseg'
      simp only [hE', hh', I_mul_line] at h1
      rw [intervalIntegral.integral_const_mul] at h1
      exact h1
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hH2
    filter_upwards [hneg] with x hx
    simpa only [neg_neg] using hx
  have hEdiff := differentiableOn_ball_of_lines hE hint.locallyIntegrable hh hv
  have hat := hEdiff.differentiableAt (ball_mem_nhds z₀ hρ)
  refine hat.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds z₀ (show 0 < 3 * ρ by positivity)] with z hz
  exact (hEg hz).symm

end IGBlueprint
