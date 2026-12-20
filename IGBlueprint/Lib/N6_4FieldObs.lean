import IGBlueprint.Lib.N6_4FieldPull
import IGBlueprint.Lib.N2_3Phys

/-! Node 6.4, field comparison near the chord end: the Möbius observation
window over a chart window. It is the Möbius image of the chart window, so
it is a region when the chart window is connected, and it is bounded when the
chart window stays away from the point sent to infinity. Its real boundary
points read real boundary points of the chart window through the inverse
chart, real points whose inverse image has a half-disk in the chart window
are boundary points, and the inverse chart escapes every compact set of the
half-plane at the real line, also at the image of infinity. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib

/-- The Möbius window over a chart window. -/
def mobWin (j : ℝ) (W' : Window) : Window :=
  ⟨QuantumZipper.H ∩ mobR j ⁻¹' (points W'),
    differentiableOn_mobR.continuousOn.isOpen_inter_preimage N4_5.isOpen_QH W'.isOpen⟩

theorem mem_mobWin {j : ℝ} {W' : Window} {z : ℂ} :
    z ∈ points (mobWin j W') ↔ z ∈ QuantumZipper.H ∧ mobR j z ∈ points W' := Iff.rfl

theorem mobWin_eq_image {j : ℝ} (hj : j ≠ 0) {W' : Window} (hW'H : points W' ⊆ QuantumZipper.H) :
    points (mobWin j W') = mobS j '' points W' := by
  ext z
  constructor
  · rintro ⟨hz, hRz⟩
    exact ⟨_, hRz, mobS_mobR hj (add_ne_zero_of_QH hz)⟩
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨mobS_mem_QH hj (hW'H hζ), ?_⟩
    show mobR j (mobS j ζ) ∈ points W'
    rw [mobR_mobS hj (sub_ne_zero_of_QH (hW'H hζ))]
    exact hζ

theorem isRegion_mobWin {j : ℝ} (hj : j ≠ 0) {W' : Window} (hW'H : points W' ⊆ QuantumZipper.H)
    (hc : IsConnected (points W')) : IsRegion (points (mobWin j W')) := by
  refine ⟨(mobWin j W').isOpen, ?_⟩
  rw [mobWin_eq_image hj hW'H]
  exact hc.image _ (differentiableOn_mobS.continuousOn.mono hW'H)

theorem norm_mobS_le {j δ : ℝ} (hδ : 0 < δ) {ζ : ℂ} (hζ : δ ≤ ‖ζ - j‖) :
    ‖mobS j ζ‖ ≤ |j| + j ^ 2 / δ := by
  have hd : 0 < ‖ζ - j‖ := lt_of_lt_of_le hδ hζ
  have hd' : ‖(j : ℂ) - ζ‖ = ‖ζ - j‖ := norm_sub_rev _ _
  unfold mobS
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, hd', div_le_iff₀ hd]
  have h1 : ‖ζ‖ ≤ ‖ζ - j‖ + |j| := by
    have := norm_add_le (ζ - j) (j : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at this
    exact this
  have h2 : j ^ 2 ≤ j ^ 2 / δ * ‖ζ - j‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left hζ (sq_nonneg j)
  have h3 : |j| * ‖ζ‖ ≤ |j| * (‖ζ - j‖ + |j|) := mul_le_mul_of_nonneg_left h1 (abs_nonneg j)
  have h4 : |j| * |j| = j ^ 2 := by rw [← sq, sq_abs]
  nlinarith

theorem isCompact_closure_mobWin {j δ : ℝ} (hj : j ≠ 0) (hδ : 0 < δ) {W' : Window}
    (hW'H : points W' ⊆ QuantumZipper.H) (hW'j : ∀ ζ ∈ points W', δ ≤ ‖ζ - j‖) :
    IsCompact (closure (points (mobWin j W'))) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure (Bornology.IsBounded.closure ?_)
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := |j| + j ^ 2 / δ)).subset ?_
  rw [mobWin_eq_image hj hW'H]
  rintro _ ⟨ζ, hζ, rfl⟩
  rw [mem_closedBall, dist_zero_right]
  exact norm_mobS_le hδ (hW'j ζ hζ)

/-- Boundary points of the Möbius window read boundary points of the chart window. -/
theorem mobR_mem_closure {j : ℝ} {W' : Window} {z : ℂ} (hz : z ∈ closure (points (mobWin j W')))
    (hjz : (j : ℂ) + z ≠ 0) : mobR j z ∈ closure (points W') := by
  have h := mem_closure_image (hasDerivAt_mobR hjz).continuousAt hz
  refine closure_mono ?_ h
  rintro _ ⟨y, hy, rfl⟩
  exact hy.2

theorem ofReal_add_ne_zero {j t : ℝ} (h : j + t ≠ 0) : (j : ℂ) + (t : ℂ) ≠ 0 := by
  exact_mod_cast h

/-- **A real point whose inverse image has a half-disk in the chart window is a
boundary point of the Möbius window.** -/
theorem mem_closure_mobWin {j : ℝ} (hj : j ≠ 0) {W' : Window} {t ε : ℝ} (hjt : j + t ≠ 0) (hε : 0 < ε)
    (hW : ∀ ζ ∈ QuantumZipper.H, ‖ζ - ((mobRr j t : ℝ) : ℂ)‖ < ε → ζ ∈ points W') :
    (t : ℂ) ∈ closure (points (mobWin j W')) := by
  have hc : ContinuousAt (mobR j) (t : ℂ) := (hasDerivAt_mobR (ofReal_add_ne_zero hjt)).continuousAt
  have hpath : Tendsto (fun s : ℝ => (t : ℂ) + (s : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (t : ℂ)) := by
    have h : Continuous (fun s : ℝ => (t : ℂ) + (s : ℂ) * Complex.I) := by fun_prop
    have h0 := h.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hpath ?_
  have hR := (hc.tendsto.comp hpath)
  rw [mobR_ofReal] at hR
  filter_upwards [hR.eventually (Metric.ball_mem_nhds _ hε), self_mem_nhdsWithin] with s hs hs0
  have hH : (t : ℂ) + (s : ℂ) * Complex.I ∈ QuantumZipper.H := by
    show 0 < ((t : ℂ) + (s : ℂ) * Complex.I).im
    simpa using hs0
  have hs' : ‖mobR j ((t : ℂ) + (s : ℂ) * Complex.I) - ((mobRr j t : ℝ) : ℂ)‖ < ε := by
    simpa only [mem_ball, dist_eq_norm, Function.comp_apply] using hs
  exact ⟨hH, hW _ (mobR_mem_QH hj hH) hs'⟩

theorem abs_mobRr_le {j t : ℝ} (ht : |t| ≤ |j| / 2) (hj : j ≠ 0) : |mobRr j t| ≤ 2 * |t| := by
  unfold mobRr
  have hj0 : 0 < |j| := abs_pos.2 hj
  have h1 : |j| / 2 ≤ |j + t| := by
    have := abs_sub_abs_le_abs_sub j (-t)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  have h2 : 0 < |j + t| := lt_of_lt_of_le (by linarith) h1
  rw [abs_div, abs_mul, div_le_iff₀ h2]
  nlinarith [abs_nonneg t]

/-- **The Möbius window has an open interval of boundary points around zero**
when the chart window contains a half-disk at zero. -/
theorem Ioo_sub_contacts {j : ℝ} (hj : j ≠ 0) {W' : Window} {ε : ℝ} (hε : 0 < ε)
    (hW : ∀ ζ ∈ QuantumZipper.H, ‖ζ‖ < ε → ζ ∈ points W') :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ∈ Ioo (-r) r → (t : ℂ) ∈ closure (points (mobWin j W')) := by
  have hj0 : 0 < |j| := abs_pos.2 hj
  refine ⟨min (|j| / 4) (ε / 8), lt_min (by linarith) (by linarith), fun t ht => ?_⟩
  have hta : |t| < min (|j| / 4) (ε / 8) := abs_lt.2 ⟨by linarith [ht.1], ht.2⟩
  have ht1 : |t| < |j| / 4 := lt_of_lt_of_le hta (min_le_left _ _)
  have ht2 : |t| < ε / 8 := lt_of_lt_of_le hta (min_le_right _ _)
  have hjt : j + t ≠ 0 := by
    intro h
    have : |j| = |t| := by rw [show j = -t by linarith, abs_neg]
    linarith
  have hR := abs_mobRr_le (by linarith) hj (t := t)
  refine mem_closure_mobWin hj hjt (by linarith : (0 : ℝ) < ε / 2) fun ζ hζ hd => hW ζ hζ ?_
  have := norm_add_le (ζ - ((mobRr j t : ℝ) : ℂ)) ((mobRr j t : ℝ) : ℂ)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at this
  linarith

/-- The inverse chart is large near the image of infinity. -/
theorem norm_mobR_gt {j : ℝ} (hj : j ≠ 0) (B : ℝ) :
    ∃ δ > 0, ∀ z ∈ ball (((-j : ℝ)) : ℂ) δ, (j : ℂ) + z ≠ 0 → B < ‖mobR j z‖ := by
  have hj0 : 0 < |j| := abs_pos.2 hj
  set δ := min (|j| / 2) (j ^ 2 / (2 * (|B| + 1))) with hδ
  have hB1 : 0 < |B| + 1 := by positivity
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  refine ⟨δ, hδ0, fun z hz hjz => ?_⟩
  have hd : ‖(j : ℂ) + z‖ < δ := by
    have := hz
    rw [mem_ball, Complex.dist_eq] at this
    rw [show (j : ℂ) + z = z - ((-j : ℝ) : ℂ) by push_cast; ring]
    exact this
  have hpos : 0 < ‖(j : ℂ) + z‖ := norm_pos_iff.2 hjz
  have hz2 : |j| / 2 < ‖z‖ := by
    have := norm_sub_norm_le ((j : ℂ)) (-z)
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs] at this
    linarith [min_le_left (|j| / 2) (j ^ 2 / (2 * (|B| + 1)))]
  unfold mobR
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, lt_div_iff₀ hpos]
  have hδ2 : δ ≤ j ^ 2 / (2 * (|B| + 1)) := min_le_right _ _
  have h1 : B * ‖(j : ℂ) + z‖ ≤ |B| * ‖(j : ℂ) + z‖ :=
    mul_le_mul_of_nonneg_right (le_abs_self B) hpos.le
  have h2 : (|B| + 1) * ‖(j : ℂ) + z‖ < j ^ 2 / 2 := by
    calc (|B| + 1) * ‖(j : ℂ) + z‖ < (|B| + 1) * (j ^ 2 / (2 * (|B| + 1))) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le hd hδ2) hB1
      _ = j ^ 2 / 2 := by field_simp
  have h3 : j ^ 2 / 2 ≤ |j| * ‖z‖ := by
    have h4 : |j| * |j| = j ^ 2 := by rw [← sq, sq_abs]
    nlinarith
  nlinarith

/-- **The inverse chart escapes every compact set of the half-plane at the real
line**, also at the image of infinity. -/
theorem eventually_mobR_not_mem {j : ℝ} (hj : j ≠ 0) (t : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hKH : K ⊆ QuantumZipper.H) : ∀ᶠ z in 𝓝[QuantumZipper.H] (t : ℂ), mobR j z ∉ K := by
  by_cases hjt : j + t = 0
  · obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
    obtain ⟨δ, hδ, hgt⟩ := norm_mobR_gt hj B
    have ht : t = -j := by linarith
    subst ht
    filter_upwards [inter_mem_nhdsWithin QuantumZipper.H (Metric.ball_mem_nhds _ hδ)] with z hz
    intro hzK
    exact absurd (hB _ hzK) (not_le.2 (hgt z hz.2 (add_ne_zero_of_QH hz.1)))
  · have hc := (hasDerivAt_mobR (ofReal_add_ne_zero hjt)).continuousAt
    rw [ContinuousAt, mobR_ofReal] at hc
    have hnot : ((mobRr j t : ℝ) : ℂ) ∉ K := fun h => by
      have := hKH h
      change (0 : ℝ) < ((mobRr j t : ℝ) : ℂ).im at this
      simp at this
    exact (hc.eventually (hK.isClosed.isOpen_compl.mem_nhds hnot)).filter_mono nhdsWithin_le_nhds

end IGBlueprint.Lib.N6_4
