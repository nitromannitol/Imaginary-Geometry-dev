import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FinSteps
import IGBlueprint.Lib.N76_1ChartIndex
import IGBlueprint.Lib.N76_1ChartGeometry
import IGBlueprint.Lib.N76_1ZeroWidth
import IGBlueprint.Lib.N76_1TargetContinuity

/-!
# Node 76.1, step 2a: image circles in the classes, and continuity of the limit reading

`exists_room`, `curve_good`: small circles of a holomorphic chart lie in one class.
`class_control`: what `ChartGood` says about the limit reading `rawRead`.
`rawRead_cont`: `rawRead h (curve F z r)` is continuous in the circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N76_1Fin

open N76_1CircleIndex N76_1ZeroWidth N76_1ChartIndex N76_1ChartGeometry N76_1CirclePatch

theorem curve_eq {V : Window} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (points V)) {z : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hB : closedBall z r ⊆ points V) : curve F z r = chartCurve hF hr hB := by
  have h : Continuous fun u : UnitCircle => F (z + r • u.val) := (chartCurve hF hr hB).continuous
  unfold curve
  rw [dif_pos h]
  rfl

theorem curve_apply {V : Window} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (points V)) {z : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hB : closedBall z r ⊆ points V) (u : UnitCircle) :
    curve F z r u = F (z + r • u.val) := by rw [curve_eq hF hr hB]; rfl

/-- The constants of a chart on one closed disk. -/
structure Room (U : Window) (F : ℂ → ℂ) (z₀ : ℂ) (ρ : ℝ) (B k : ℕ) (m : ℝ) : Prop where
  bound : ∀ w ∈ closedBall z₀ ρ, ‖F w‖ ≤ (B : ℝ) + 1
  buf : ∀ w ∈ closedBall z₀ ρ, F w ∈ buffer U ((B : ℝ) + 1) (aa k)
  pos : 0 < m
  low : ∀ w ∈ closedBall z₀ ρ, ∀ w' ∈ closedBall z₀ ρ, m * ‖w - w'‖ ≤ ‖F w - F w'‖

theorem aa_tendsto : Tendsto aa atTop (𝓝 0) := scales_limit

theorem aa_le_one (k : ℕ) : aa k ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])

theorem mm_pos (l : ℕ) : 0 < mm l := by unfold mm; positivity

theorem mm_tendsto : Tendsto mm atTop (𝓝 0) := by
  have h : Tendsto (fun l : ℕ => 2 * ((l : ℝ) + 4)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop two_pos
  exact h.inv_tendsto_atTop

theorem rr_tendsto : Tendsto rr atTop (𝓝 1) := by
  have h := scales_limit.const_add 1
  rwa [add_zero] at h

theorem one_lt_rr (i : ℕ) : 1 < rr i := by
  unfold rr
  have : (0 : ℝ) < ((i : ℝ) + 1)⁻¹ := by positivity
  linarith

theorem exists_room {U V : Window} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (points V))
    (hi : InjOn F (points V)) (hm : MapsTo F (points V) (points U)) {z₀ : ℂ} {ρ : ℝ}
    (hρ : closedBall z₀ ρ ⊆ points V) : ∃ (B k : ℕ) (m : ℝ), Room U F z₀ ρ B k m := by
  have hK := isCompact_closedBall z₀ ρ
  have hc := hF.continuousOn.mono hρ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨δ, hδ, hth⟩ := (hK.image_of_continuousOn hc).exists_cthickening_subset_open U.isOpen
    (image_subset_iff.2 fun w hw => hm (hρ hw))
  obtain ⟨m, hm0, hlow⟩ := lower_chord V.isOpen hK hρ hF hi
  obtain ⟨k, hk⟩ := (aa_tendsto.eventually (Iio_mem_nhds (half_pos hδ))).exists
  have hB : ∀ w ∈ closedBall z₀ ρ, ‖F w‖ ≤ (⌈C⌉₊ : ℝ) + 1 := fun w hw =>
    (hC w hw).trans ((Nat.le_ceil C).trans (by linarith))
  refine ⟨⌈C⌉₊, k, m, hB, fun w hw => ⟨by simpa using hB w hw, mem_iInter.2 fun y => ?_⟩, hm0, hlow⟩
  by_contra h
  have h1 : dist (F w) y.val < 2 * aa k := not_le.1 h
  have hk' : aa k < δ / 2 := hk
  refine y.property (hth (mem_cthickening_of_dist_le y.val (F w) δ _ (mem_image_of_mem F hw) ?_))
  rw [dist_comm]
  linarith

theorem curve_good {U V : Window} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (points V)) {z₀ : ℂ}
    {ρ : ℝ} (hρ : closedBall z₀ ρ ⊆ points V) {B k : ℕ} {m : ℝ} (hR : Room U F z₀ ρ B k m) {z : ℂ}
    {r R μ s : ℝ} {n : ℕ} (hr : 0 < r) (h1 : 1 ≤ R) (hz : closedBall z (r * R) ⊆ closedBall z₀ ρ)
    (hμ : μ * (1 / 2 : ℝ) ^ n ≤ m * r) (hs : 0 < s) (hsa : s ≤ aa k) :
    (curve F z r, s) ∈ good U R ((B : ℝ) + 1) (aa k) μ n := by
  have hz' : closedBall z r ⊆ closedBall z₀ ρ :=
    (closedBall_subset_closedBall (le_mul_of_one_le_right hr.le h1)).trans hz
  rw [curve_eq hF hr.le (hz'.trans hρ)]
  refine chartCurve_good hF hr h1 (hz.trans hρ) (fun w hw => hR.bound w (hz hw))
    (fun w hw => hR.buf w (hz' hw)) (fun w hw w' hw' => ?_) hs hsa
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (hR.low w (hz' hw) w' (hz' hw'))
  rwa [div_le_iff₀ hr]

theorem dist_zero_pt {U : Window} {R B a m : ℝ} {n : ℕ} {c c' : CurveIndex}
    (h : (c, (0 : ℝ)) ∈ closure (good U R B a m n)) (h' : (c', (0 : ℝ)) ∈ closure (good U R B a m n)) :
    dist (⟨_, h⟩ : closure (good U R B a m n)) ⟨_, h'⟩ = dist c c' := by
  rw [Subtype.dist_eq, Prod.dist_eq]
  simp

/-- What `ChartGood` says about the limit readings. -/
theorem class_control {U : Window} {h : Fld U} (hh : ChartGood h) (i B k l : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
      let C := {c : CurveIndex | (c, aa k) ∈ good U (rr i) ((B : ℝ) + 1) (aa k) (mm l) n}
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ C, ∀ c' ∈ C, dist c c' < δ →
        dist (rawRead h c) (rawRead h c') < ε) ∧
      (∀ c ∈ C, ∀ c' ∈ C, dist c c' ≤ ((l : ℝ) + 2) * (1 / 2 : ℝ) ^ (2 * n) →
        dist (rawRead h c) (rawRead h c') ≤ M * qq ^ n) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ c s,
        (c, s) ∈ good U (rr i) ((B : ℝ) + 1) (aa k) (mm l) n → s < δ →
          dist (smoothRead h c s) (rawRead h c) < ε := by
  obtain ⟨M, hM, hG⟩ := hh i B k l
  refine ⟨M, hM, fun n => ?_⟩
  obtain ⟨G, g1, g2, g3⟩ := hG n
  have hr : ∀ c (hc : (c, aa k) ∈ good U (rr i) ((B : ℝ) + 1) (aa k) (mm l) n),
      rawRead h c = G ⟨(c, 0), zero_mem_closure (aa_pos k) hc⟩ := fun c hc =>
    rawRead_eq_extension (aa_pos k) h G g1.continuous g2 hc
  refine ⟨fun ε hε => ?_, fun c hc c' hc' hd => ?_, uniform_reading_limit (aa_pos k) h G g1 g2⟩
  · obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 g1 ε hε
    refine ⟨δ, hδ, fun c hc c' hc' hd => ?_⟩
    rw [hr c hc, hr c' hc']
    exact hu (by rwa [dist_zero_pt])
  · rw [hr c hc, hr c' hc']
    exact g3 _ _ (by rwa [dist_zero_pt])

/-- A slightly larger disk still lies in the window. -/
theorem exists_larger {V : Window} {z : ℂ} {r : ℝ} (h : (z, r) ∈ circleDomain V) :
    ∃ ρ, r < ρ ∧ closedBall z ρ ⊆ points V := by
  obtain ⟨δ, hδ, hth⟩ := (isCompact_closedBall z r).exists_cthickening_subset_open V.isOpen h.2
  rw [cthickening_closedBall hδ.le h.1.le] at hth
  exact ⟨δ + r, by linarith, hth⟩

theorem ball_in {z z₀ : ℂ} {s ρ : ℝ} (h : ‖z - z₀‖ + s ≤ ρ) : closedBall z s ⊆ closedBall z₀ ρ :=
  closedBall_subset_closedBall' (by rw [dist_eq_norm]; linarith)

/-- **Continuity of the limit reading in the circle.** -/
theorem rawRead_cont {U V : Window} {F : ℂ → ℂ} {h : Fld U} (hh : ChartGood h)
    (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U)) :
    ContinuousOn (fun p : ℂ × ℝ => rawRead h (curve F p.1 p.2)) (circleDomain V) := by
  rintro ⟨z₀, r₀⟩ hp
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.2 fun ε hε => ?_)
  have hr₀ : 0 < r₀ := hp.1
  obtain ⟨ρ, hrρ, hρ⟩ := exists_larger hp
  obtain ⟨B, k, m, hR⟩ := exists_room hF hi hm hρ
  obtain ⟨i, hi'⟩ := ((rr_tendsto.const_mul r₀).eventually
    (Iio_mem_nhds (show r₀ * 1 < ρ by rwa [mul_one]))).exists
  obtain ⟨l, hl⟩ := (mm_tendsto.eventually (Iio_mem_nhds
    (show 0 < m * (r₀ / 2) from mul_pos hR.pos (half_pos hr₀)))).exists
  obtain ⟨M, -, hM⟩ := class_control hh i B k l
  obtain ⟨δ, hδ, hd⟩ := (hM 0).1 ε hε
  obtain ⟨η, hη, he⟩ := chartCurve_modulus hF (isCompact_closedBall z₀ ρ) hρ δ hδ
  have hgood : ∀ (z : ℂ) (r : ℝ), r₀ / 2 < r → ‖z - z₀‖ + r * rr i < ρ →
      (curve F z r, aa k) ∈ good U (rr i) ((B : ℝ) + 1) (aa k) (mm l) 0 := fun z r h1 h2 => by
    refine curve_good hF hρ hR (by linarith) (one_lt_rr i).le (ball_in h2.le) ?_ (aa_pos k) le_rfl
    rw [pow_zero, mul_one]
    exact (show mm l < m * (r₀ / 2) from hl).le.trans (mul_le_mul_of_nonneg_left h1.le hR.pos.le)
  have e1 : ∀ᶠ p : ℂ × ℝ in 𝓝 (z₀, r₀), r₀ / 2 < p.2 :=
    continuousAt_snd.eventually (Ioi_mem_nhds (show r₀ / 2 < r₀ by linarith))
  have e2 : ∀ᶠ p : ℂ × ℝ in 𝓝 (z₀, r₀), ‖p.1 - z₀‖ + p.2 * rr i < ρ := by
    have hc : Continuous fun p : ℂ × ℝ => ‖p.1 - z₀‖ + p.2 * rr i := by fun_prop
    exact hc.continuousAt.eventually (Iio_mem_nhds (by simpa using hi'))
  have e3 : ∀ᶠ p : ℂ × ℝ in 𝓝 (z₀, r₀), ‖p.1 - z₀‖ + |p.2 - r₀| < η := by
    have hc : Continuous fun p : ℂ × ℝ => ‖p.1 - z₀‖ + |p.2 - r₀| := by fun_prop
    exact hc.continuousAt.eventually (Iio_mem_nhds (by simpa using hη))
  filter_upwards [e1, e2, e3] with p h1 h2 h3
  have hsub : ∀ (z : ℂ) (r : ℝ), 0 < r → ‖z - z₀‖ + r * rr i < ρ → closedBall z r ⊆ closedBall z₀ ρ :=
    fun z r hr h => ball_in (by nlinarith [one_lt_rr i])
  have h0 : ‖z₀ - z₀‖ + r₀ * rr i < ρ := by simpa using hi'
  refine hd _ (hgood _ _ h1 h2) _ (hgood _ _ (by linarith) h0) ?_
  have hp0 : 0 < p.2 := by linarith
  rw [curve_eq hF hp0.le ((hsub _ _ hp0 h2).trans hρ), curve_eq hF hr₀.le ((hsub _ _ hr₀ h0).trans hρ)]
  exact he _ _ _ _ _ _ (hsub _ _ hp0 h2) (hsub _ _ hr₀ h0) h3

end IGBlueprint.Lib.N76_1Fin
