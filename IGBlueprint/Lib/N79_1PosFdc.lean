import IGBlueprint.Lib.N79_1PosFldPts
import IGBlueprint.Lib.N79_2LocalZero
import IGBlueprint.Lib.N11_1FinMax
import IGBlueprint.Lib.N4_1CorrA

/-!
# `DecayStep` of `FieldStep` (step 1a of 79.1)

`half_linear`: a bounded harmonic function in a half disc whose horizontal limits on the diameter are 0, outside a countable set, vanishes linearly
on the middle ray, with an explicit constant. `left_linear` puts such a half disc at a height of the left edge of a slanted strip; the right edge
follows by the rotation of the strip by a half turn (`turn_mem`). `decayStep` is the result.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex InnerProductSpace
open scoped Real

namespace IGBlueprint.Lib.N79_1Pos.Fld

open IGBlueprint IGBlueprint.Lib.N79_2

theorem barrier_nonneg {σ : ℝ} {w : ℂ} (hw : 0 < w.re) : 0 ≤ barrier σ w := by
  have a1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (w + σ * I).re by simpa using hw)))
  have a2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (w - σ * I).re by simpa using hw)))
  have : (arg (w + σ * I) - arg (w - σ * I)) / π ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [a1.2, a2.1]
  unfold barrier; linarith

/-- On the middle ray the barrier is at most linear. -/
theorem barrier_real {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) : barrier σ x ≤ 2 * (x / σ) := by
  have harg : ∀ t : ℝ, arg ((x : ℂ) + t * I) = Real.arctan (t / x) := fun t => by
    have h1 : 0 < ((x : ℂ) + t * I).re := by simpa using hx
    have h2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
    rw [← Real.arctan_tan h2.1 h2.2, tan_arg]
    simp
  have h1 := harg σ
  have h2 : arg ((x : ℂ) - σ * I) = -Real.arctan (σ / x) := by
    have := harg (-σ)
    rw [neg_div, Real.arctan_neg] at this
    rw [← this]; congr 1; push_cast; ring
  have h3 : Real.arctan (σ / x) = π / 2 - Real.arctan (x / σ) := by
    rw [← Real.arctan_inv_of_pos (div_pos hx hσ), inv_div]
  have h4 : Real.arctan (x / σ) ≤ x / σ := by
    have h5 : 0 ≤ Real.arctan (x / σ) := Real.arctan_nonneg.2 (by positivity)
    have h6 := Real.le_tan h5 (Real.arctan_lt_pi_div_two _)
    rwa [Real.tan_arctan] at h6
  have h5 : barrier σ x = 4 / π * Real.arctan (x / σ) := by
    unfold barrier; rw [h1, h2, h3]; field_simp; ring
  rw [h5]
  have h6 : 4 / π ≤ 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  exact mul_le_mul h6 h4 (Real.arctan_nonneg.2 (by positivity)) (by norm_num)

/-- The open half disc at 0. -/
def halfDisc (r : ℝ) : Set ℂ := {w | 0 < w.re ∧ ‖w‖ < r}

theorem isOpen_halfDisc (r : ℝ) : IsOpen (halfDisc r) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)

/-- The horizontal limits give the limit 0 at every point of the open diameter. -/
theorem diameter_zero {r B : ℝ} {u : ℂ → ℝ} (hu : HarmonicOnNhd u (halfDisc r)) (hB : ∀ w ∈ halfDisc r, |u w| ≤ B) {E : Set ℝ}
    (hE : E.Countable) (hlim : ∀ y ∉ E, |y| < r → Tendsto (fun x : ℝ => u (x + y * I)) (𝓝[>] 0) (𝓝 0)) {p : ℂ} (hp : p.re = 0)
    (hpr : ‖p‖ < r) : Tendsto u (𝓝[halfDisc r] p) (𝓝 0) := by
  have hpI : p = (p.im : ℂ) * I := by apply Complex.ext <;> simp [hp]
  have hpn : ‖p‖ = |p.im| := by
    conv_lhs => rw [hpI]
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have hin : ∀ w : ℂ, 0 < w.re → ‖w‖ < r - ‖p‖ → w + p ∈ halfDisc r := fun w h1 h2 =>
    ⟨by rw [add_re, hp, add_zero]; exact h1, (norm_add_le _ _).trans_lt (by linarith)⟩
  have key := tendsto_zero_of_horizontal (r := r - ‖p‖) (M := B) (v := fun w => u (w + p)) (E := (fun y => y + p.im) ⁻¹' E) (by linarith)
    (fun w hw => IGBlueprint.Lib.N4_1.harmonicAt_comp (m := u) (f := fun w => w + p) (hu _ (hin w hw.1 hw.2)) (by fun_prop))
    (fun w h1 h2 => hB _ (hin w h1 h2)) (hE.preimage (add_left_injective _)) (fun y hy hyr => by
      have h := hlim (y + p.im) hy ((abs_add_le _ _).trans_lt (by rw [← hpn]; linarith))
      refine h.congr fun x => ?_
      congr 1
      conv_rhs => rw [hpI]
      push_cast; ring)
  have h2 : Tendsto (fun w : ℂ => w - p) (𝓝[halfDisc r] p) (𝓝[{w | 0 < w.re}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun w : ℂ => w - p) (𝓝 p) (𝓝 (p - p)) := (continuous_sub_right p).tendsto p
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      show 0 < (w - p).re
      rw [sub_re, hp, sub_zero]; exact hw.1
  refine (key.comp h2).congr fun w => ?_
  simp

theorem half_le {r B : ℝ} (hr : 0 < r) (hB0 : 0 ≤ B) {u : ℂ → ℝ} (hu : HarmonicOnNhd u (halfDisc r)) (hB : ∀ w ∈ halfDisc r, |u w| ≤ B)
    {E : Set ℝ} (hE : E.Countable) (hlim : ∀ y ∉ E, |y| < r → Tendsto (fun x : ℝ => u (x + y * I)) (𝓝[>] 0) (𝓝 0)) :
    ∀ w ∈ halfDisc r, u w ≤ B * barrier (r / 2) w := by
  intro w hw
  have h := IGBlueprint.Lib.N11_1FinMax.harm_max (isOpen_halfDisc r)
    (isBounded_ball.subset fun z (hz : z ∈ halfDisc r) => mem_ball_zero_iff.2 hz.2) (w := fun w => u w - B * barrier (r / 2) w)
    (fun z hz => (hu z hz).sub ((harmonicOnNhd_barrier (r / 2) z hz.1).const_smul (c := B))) (fun p hp η hη => ?_) w hw
  · simpa using h
  · have hcl : 0 ≤ p.re ∧ ‖p‖ ≤ r := by
      have h1 : closure (halfDisc r) ⊆ {z | 0 ≤ z.re} ∩ {z | ‖z‖ ≤ r} := closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
        ((isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_norm continuous_const))
      exact h1 hp.1
    have hnot : p ∉ halfDisc r := fun h => hp.2 (by rwa [(isOpen_halfDisc r).interior_eq])
    rcases hcl.2.lt_or_eq with h1 | h1
    · have h2 : p.re = 0 := (hcl.1.eq_or_lt.resolve_right fun h => hnot ⟨h, h1⟩).symm
      filter_upwards [(diameter_zero hu hB hE hlim h2 h1).eventually (gt_mem_nhds hη), self_mem_nhdsWithin] with z hz hzU
      linarith [mul_nonneg hB0 (barrier_nonneg (σ := r / 2) hzU.1)]
    · have h2 : ∀ᶠ z in 𝓝[halfDisc r] p, r / 2 < ‖z‖ :=
        (continuous_norm.continuousAt.eventually (lt_mem_nhds (show r / 2 < ‖p‖ by linarith))).filter_mono nhdsWithin_le_nhds
      filter_upwards [h2, self_mem_nhdsWithin] with z hz hzU
      have h3 := mul_le_mul_of_nonneg_left (one_le_barrier (half_pos hr) hzU.1 hz.le) hB0
      linarith [(abs_le.1 (hB z hzU)).2]

/-- **Linear vanishing on the middle ray of a half disc.** -/
theorem half_linear {r B : ℝ} (hr : 0 < r) {u : ℂ → ℝ} (hu : HarmonicOnNhd u (halfDisc r)) (hB : ∀ w ∈ halfDisc r, |u w| ≤ B)
    {E : Set ℝ} (hE : E.Countable) (hlim : ∀ y ∉ E, |y| < r → Tendsto (fun x : ℝ => u (x + y * I)) (𝓝[>] 0) (𝓝 0)) {x : ℝ} (hx : 0 < x)
    (hxr : x < r) : |u x| ≤ 4 * B * (x / r) := by
  have hxm : (x : ℂ) ∈ halfDisc r := ⟨by simpa using hx, by rwa [norm_real, Real.norm_eq_abs, abs_of_pos hx]⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB _ hxm)
  have h1 := half_le hr hB0 hu hB hE hlim _ hxm
  have h2 := half_le hr hB0 (u := fun w => -u w) (fun w hw => (hu w hw).neg) (fun w hw => by rw [abs_neg]; exact hB w hw) hE
    (fun y hy hyr => by simpa using (hlim y hy hyr).neg) _ hxm
  have h3 := mul_le_mul_of_nonneg_left (barrier_real (half_pos hr) hx) hB0
  have h4 : B * (2 * (x / (r / 2))) = 4 * B * (x / r) := by field_simp; ring
  rw [h4] at h3
  exact abs_le.2 ⟨by linarith, h1.trans h3⟩

/-! ### The strip -/

variable {s m c w w' : ℝ}

/-- The half disc of radius `ρ s` at the height of a point of the narrow strip lies in the wide strip. -/
theorem half_mem {ρ : ℝ} (hs : 0 < s) (h1 : ρ ≤ 1) (h2 : ρ * (1 + |m|) ≤ w' - w) {z : ℂ} (hz : z ∈ slant s m c w) (hx : z.re < ρ * s) {ζ : ℂ}
    (hζ : ζ ∈ halfDisc (ρ * s)) : ζ + (z.im : ℂ) * I ∈ slant s m c w' := by
  have hre : (ζ + (z.im : ℂ) * I).re = ζ.re := by simp
  have him : (ζ + (z.im : ℂ) * I).im = ζ.im + z.im := by simp
  have a1 := (abs_re_le_norm ζ).trans_lt hζ.2
  have a2 := (abs_im_le_norm ζ).trans_lt hζ.2
  have hρ : ρ * s ≤ s := by nlinarith
  refine ⟨⟨by rw [hre]; exact hζ.1, by rw [hre]; exact ((le_abs_self _).trans_lt a1).trans_le hρ⟩, ?_⟩
  rw [hre, him]
  have a3 : |z.re - ζ.re| ≤ ρ * s := by
    have := hz.1.1; have := hζ.1; have := (le_abs_self _).trans_lt a1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have a4 : |m * (z.re - ζ.re)| ≤ |m| * (ρ * s) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left a3 (abs_nonneg _)
  have e : ζ.im + z.im - (c + m * ζ.re) = ζ.im + (z.im - (c + m * z.re)) + m * (z.re - ζ.re) := by ring
  rw [e]
  refine ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans_lt ?_
  have a5 := hz.2
  nlinarith [mul_le_mul_of_nonneg_right h2 hs.le]

/-- The left edge. -/
theorem left_linear {ρ B : ℝ} (hs : 0 < s) (h0 : 0 < ρ) (h1 : ρ ≤ 1) (h2 : ρ * (1 + |m|) ≤ w' - w) {v : ℂ → ℝ}
    (hv : HarmonicOnNhd v (slant s m c w')) (hB : ∀ z ∈ slant s m c w', |v z| ≤ B) {F : Set ℝ} (hF : F.Finite)
    (hlim : ∀ y ∉ F, |y - c| < w' * s → Tendsto v (𝓝[slant s m c w'] ((y : ℂ) * I)) (𝓝 0)) {z : ℂ} (hz : z ∈ slant s m c w)
    (hx : z.re < ρ * s) : |v z| ≤ 4 / ρ * B * (z.re / s) := by
  have hr : 0 < ρ * s := mul_pos h0 hs
  have hin : ∀ ζ ∈ halfDisc (ρ * s), ζ + (z.im : ℂ) * I ∈ slant s m c w' := fun ζ hζ => half_mem hs h1 h2 hz hx hζ
  have key := half_linear hr (u := fun ζ => v (ζ + (z.im : ℂ) * I)) (B := B) (E := (fun y => y + z.im) ⁻¹' F)
    (fun ζ hζ => IGBlueprint.Lib.N4_1.harmonicAt_comp (m := v) (f := fun ζ => ζ + (z.im : ℂ) * I) (hv _ (hin ζ hζ)) (by fun_prop))
    (fun ζ hζ => hB _ (hin ζ hζ)) (hF.countable.preimage (add_left_injective _)) (fun y hy hyr => ?_) hz.1.1 hx
  · have e : ((z.re : ℂ) + (z.im : ℂ) * I) = z := re_add_im z
    simp only [e] at key
    refine key.trans (le_of_eq ?_)
    field_simp
  · have hyc : |y + z.im - c| < w' * s := by
      have a1 : |m * z.re| ≤ |m| * (ρ * s) := by
        rw [abs_mul, abs_of_pos hz.1.1]; exact mul_le_mul_of_nonneg_left hx.le (abs_nonneg _)
      have e : y + z.im - c = y + (z.im - (c + m * z.re)) + m * z.re := by ring
      rw [e]
      refine ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans_lt ?_
      have a5 := hz.2
      nlinarith [mul_le_mul_of_nonneg_right h2 hs.le]
    refine (hlim (y + z.im) hy hyc).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have hc : Continuous fun x : ℝ => (x : ℂ) + (y : ℂ) * I + (z.im : ℂ) * I := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      convert this using 2
      push_cast; ring
    · have hyr' : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖(x : ℂ) + (y : ℂ) * I‖ < ρ * s := by
        have hc : Continuous fun x : ℝ => ‖(x : ℂ) + (y : ℂ) * I‖ := by fun_prop
        refine ((hc.tendsto 0).eventually (gt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
        simpa using hyr
      filter_upwards [hyr', self_mem_nhdsWithin] with x h3 h4
      exact hin _ ⟨by simpa using h4, h3⟩

/-- The half turn of the strip. -/
theorem turn_mem {z : ℂ} (hz : z ∈ slant s m c w) : (s : ℂ) + ((2 * c + m * s : ℝ) : ℂ) * I - z ∈ slant s m c w := by
  have hre : ((s : ℂ) + ((2 * c + m * s : ℝ) : ℂ) * I - z).re = s - z.re := by simp
  have him : ((s : ℂ) + ((2 * c + m * s : ℝ) : ℂ) * I - z).im = 2 * c + m * s - z.im := by simp
  refine ⟨⟨by rw [hre]; linarith [hz.1.2], by rw [hre]; linarith [hz.1.1]⟩, ?_⟩
  rw [hre, him, show 2 * c + m * s - z.im - (c + m * (s - z.re)) = -(z.im - (c + m * z.re)) by ring, abs_neg]
  exact hz.2

/-- The right edge. -/
theorem right_linear {ρ B : ℝ} (hs : 0 < s) (h0 : 0 < ρ) (h1 : ρ ≤ 1) (h2 : ρ * (1 + |m|) ≤ w' - w) {v : ℂ → ℝ}
    (hv : HarmonicOnNhd v (slant s m c w')) (hB : ∀ z ∈ slant s m c w', |v z| ≤ B) {F : Set ℝ} (hF : F.Finite)
    (hlim : ∀ y ∉ F, |y - (c + m * s)| < w' * s → Tendsto v (𝓝[slant s m c w'] ((s : ℂ) + y * I)) (𝓝 0)) {z : ℂ} (hz : z ∈ slant s m c w)
    (hx : s - z.re < ρ * s) : |v z| ≤ 4 / ρ * B * ((s - z.re) / s) := by
  set a : ℂ := (s : ℂ) + ((2 * c + m * s : ℝ) : ℂ) * I with ha
  have hre : (a - z).re = s - z.re := by simp [ha]
  have key := left_linear hs h0 h1 h2 (v := fun ζ => v (a - ζ)) (B := B) (F := (fun y => 2 * c + m * s - y) ⁻¹' F)
    (fun ζ hζ => IGBlueprint.Lib.N4_1.harmonicAt_comp (m := v) (f := fun ζ => a - ζ) (hv _ (turn_mem hζ)) (by fun_prop))
    (fun ζ hζ => hB _ (turn_mem hζ)) (hF.preimage (sub_right_injective.injOn)) (fun y hy hyc => ?_) (turn_mem hz) (by rw [← ha, hre]; exact hx)
  · simp only [← ha] at key
    rwa [sub_sub_cancel, hre] at key
  · refine (hlim (2 * c + m * s - y) hy ?_).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · rwa [show 2 * c + m * s - y - (c + m * s) = -(y - c) by ring, abs_neg]
    · have hc : Continuous fun ζ : ℂ => a - ζ := by fun_prop
      have := (hc.tendsto ((y : ℂ) * I)).mono_left (nhdsWithin_le_nhds (s := slant s m c w'))
      convert this using 2
      rw [ha]; push_cast; ring
    · filter_upwards [self_mem_nhdsWithin] with ζ hζ using turn_mem hζ

/-- **`DecayStep`.** -/
theorem decayStep : DecayStep := by
  intro m w w' _ hww
  set ρ := min 1 ((w' - w) / (1 + |m|)) with hρ
  have hm : 0 < 1 + |m| := by positivity
  have h0 : 0 < ρ := lt_min one_pos (div_pos (by linarith) hm)
  have h1 : ρ ≤ 1 := min_le_left _ _
  have h2 : ρ * (1 + |m|) ≤ w' - w := (le_div_iff₀ hm).1 (min_le_right _ _)
  refine ⟨4 / ρ, by positivity, fun s c B v hs hv hB ⟨F, hF, hl, hr⟩ z hz => ?_⟩
  have hzw : z ∈ slant s m c w' := ⟨hz.1, hz.2.trans (mul_lt_mul_of_pos_right hww hs)⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB z hzw)
  rcases le_total z.re (s - z.re) with h | h
  · rw [edge, min_eq_left h]
    rcases lt_or_ge z.re (ρ * s) with h3 | h3
    · exact left_linear hs h0 h1 h2 hv hB hF hl hz h3
    · exact (hB z hzw).trans (far h0 hs hB0 h3)
  · rw [edge, min_eq_right h]
    rcases lt_or_ge (s - z.re) (ρ * s) with h3 | h3
    · exact right_linear hs h0 h1 h2 hv hB hF hr hz h3
    · exact (hB z hzw).trans (far h0 hs hB0 h3)
where
  /-- Away from the edges the bound is trivial. -/
  far {ρ s B x : ℝ} (h0 : 0 < ρ) (hs : 0 < s) (hB : 0 ≤ B) (hx : ρ * s ≤ x) : B ≤ 4 / ρ * B * (x / s) := by
    have h1 : ρ ≤ x / s := (le_div_iff₀ hs).2 hx
    have h2 : 4 / ρ * B * ρ ≤ 4 / ρ * B * (x / s) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 4 / ρ * B * ρ = 4 * B := by field_simp
    linarith

end IGBlueprint.Lib.N79_1Pos.Fld
