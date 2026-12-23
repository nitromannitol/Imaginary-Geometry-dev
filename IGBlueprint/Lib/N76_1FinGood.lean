import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FinRead
import IGBlueprint.Lib.N76_1FinLinear
import IGBlueprint.Lib.N76_1FinWinLine

/-!
# Node 76.1: circle averages of good samples and of their pull-backs

`RawTo g q`: the mollified circle readings of `g` converge to the continuous function `q`.
`raw_pull`, `raw_id`: this holds for the pull-backs of a good sample and for the sample itself.
`step_area_window`, `step_line_window`: steps 4 and 5.
`unif_read`: the comparison of step 3 in terms of the circle averages of the sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N76_1Fin

open N76_1ZeroWidth N76_1CirclePatch

theorem avg_sub_le {b : ℂ → ℝ} {K : Set ℂ} (hb : ContinuousOn b K) {δ ε : ℝ}
    (hδ : ∀ w ∈ K, ∀ w' ∈ K, dist w w' < δ → dist (b w) (b w') ≤ ε) {z z' : ℂ} {r r' : ℝ}
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (h : closedBall z r ⊆ K) (h' : closedBall z' r' ⊆ K)
    (hd : ‖z - z'‖ + |r - r'| < δ) :
    |Real.circleAverage b z r - Real.circleAverage b z' r'| ≤ ε := by
  have hi : CircleIntegrable b z r := (hb.mono (sphere_subset_closedBall.trans h)).circleIntegrable hr
  have hi' : CircleIntegrable b z' r' :=
    (hb.mono (sphere_subset_closedBall.trans h')).circleIntegrable hr'
  have h1 : Real.circleAverage b z r - Real.circleAverage b z' r' =
      (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, (b (circleMap z r θ) - b (circleMap z' r' θ)) := by
    rw [intervalIntegral.integral_sub hi hi', smul_sub]
    rfl
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := ε)
    (f := fun θ => b (circleMap z r θ) - b (circleMap z' r' θ)) fun θ _ => by
      rw [← dist_eq_norm]
      refine hδ _ (h (circleMap_mem_closedBall z hr θ)) _ (h' (circleMap_mem_closedBall z' hr' θ))
        (lt_of_le_of_lt ?_ hd)
      rw [dist_eq_norm]
      simp only [circleMap]
      have e : z + r * Complex.exp (θ * Complex.I) - (z' + r' * Complex.exp (θ * Complex.I)) =
          (z - z') + ((r - r' : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [h1, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hpi)]
  rw [sub_zero, abs_of_pos hpi, Real.norm_eq_abs] at h2
  rw [inv_mul_le_iff₀ hpi]
  linarith

theorem avg_cont {V : Window} {b : ℂ → ℝ} (hb : ContinuousOn b (points V)) :
    ContinuousOn (fun p : ℂ × ℝ => Real.circleAverage b p.1 p.2) (circleDomain V) := by
  rintro ⟨z₀, r₀⟩ hp
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.2 fun ε hε => ?_)
  have hr₀ : 0 < r₀ := hp.1
  obtain ⟨ρ, hrρ, hρ⟩ := exists_larger hp
  have hbK := hb.mono hρ
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall z₀ ρ).uniformContinuousOn_of_continuous hbK) (ε / 2) (half_pos hε)
  have e1 : ∀ᶠ p : ℂ × ℝ in 𝓝 (z₀, r₀), 0 < p.2 := continuousAt_snd.eventually (Ioi_mem_nhds hr₀)
  have e2 : ∀ᶠ p : ℂ × ℝ in 𝓝 (z₀, r₀), ‖p.1 - z₀‖ + p.2 < ρ := by
    have hc : Continuous fun p : ℂ × ℝ => ‖p.1 - z₀‖ + p.2 := by fun_prop
    exact hc.continuousAt.eventually (Iio_mem_nhds (by simpa using hrρ))
  have e3 : ∀ᶠ p : ℂ × ℝ in 𝓝 (z₀, r₀), ‖p.1 - z₀‖ + |p.2 - r₀| < δ := by
    have hc : Continuous fun p : ℂ × ℝ => ‖p.1 - z₀‖ + |p.2 - r₀| := by fun_prop
    exact hc.continuousAt.eventually (Iio_mem_nhds (by simpa using hδ))
  filter_upwards [e1, e2, e3] with p h1 h2 h3
  refine lt_of_le_of_lt (b := ε / 2) ?_ (by linarith)
  rw [Real.dist_eq]
  exact avg_sub_le hbK (fun w hw w' hw' h => (hu w hw w' hw' h).le) h1.le hr₀.le (ball_in h2.le)
    (closedBall_subset_closedBall hrρ.le) h3

theorem avg_small {V : Window} {b : ℂ → ℝ} (hb : ContinuousOn b (points V)) {K : Set ℂ}
    (hK : IsCompact K) (hKV : K ⊆ points V) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ r ∈ Ioo 0 η, ∀ z ∈ K, |Real.circleAverage b z r - b z| ≤ ε := by
  obtain ⟨ρ, hρ, hth⟩ := hK.exists_cthickening_subset_open V.isOpen hKV
  have hbK := hb.mono hth
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hK.cthickening.uniformContinuousOn_of_continuous hbK) ε hε
  refine ⟨min ρ δ, lt_min hρ hδ, fun r hr z hz => ?_⟩
  have h1 : closedBall z r ⊆ cthickening ρ K := (closedBall_subset_cthickening hz r).trans
    (cthickening_mono (hr.2.le.trans (min_le_left _ _)) K)
  have h2 := avg_sub_le hbK (fun w hw w' hw' h => (hu w hw w' hw' h).le) hr.1.le le_rfl h1
    ((closedBall_subset_closedBall hr.1.le).trans h1)
    (by rw [sub_self, norm_zero, zero_add, sub_zero, abs_of_pos hr.1]
        exact hr.2.trans_le (min_le_right _ _))
  rwa [Real.circleAverage_zero] at h2

/-- The mollified circle readings converge to the continuous function `q`. -/
def RawTo {V : Window} (g : Fld V) (q : ℂ × ℝ → ℝ) : Prop :=
  ContinuousOn q (circleDomain V) ∧ ∀ z r, (z, r) ∈ circleDomain V →
    Tendsto (fun n => g (circleTest (U := V) z r n)) atTop (𝓝 (q (z, r)))

theorem RawTo.quantum {V : Window} {g : Fld V} {q : ℂ × ℝ → ℝ} (h : RawTo g q) {z : ℂ} {r : ℝ}
    (hz : (z, r) ∈ circleDomain V) : quantumCircle g z r = q (z, r) := by
  refine scalarLimit_eq ((h.2 z r hz).congr' ?_)
  filter_upwards [eventually_ball hz.1 hz.2] with n hn
  unfold circleTerm
  exact (ite_eq_left ⟨hz.1, hn⟩).symm

theorem RawTo.patch {V : Window} {g : Fld V} {q : ℂ × ℝ → ℝ} (h : RawTo g q) {Z : Set ℂ}
    (hZ : Z ⊆ points V) : CirclePatch g Z := circlePatch_of_raw hZ h.1 h.2

theorem RawTo.circleGood {V : Window} {g : Fld V} {q : ℂ × ℝ → ℝ} (h : RawTo g q) :
    CircleGood g := by
  refine ⟨fun z r hz => ?_, h.1.congr fun p hp => h.quantum hp⟩
  rw [h.quantum hz]
  exact h.2 z r hz

theorem raw_pull {U V : Window} {F : ℂ → ℂ} {b : ℂ → ℝ} {h : Fld U} (hh : ChartGood h)
    (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U)) (hb : ContinuousOn b (points V)) :
    RawTo (pullAdd V F b h) fun p =>
      rawRead h (curve F p.1 p.2) + Real.circleAverage b p.1 p.2 := by
  obtain ⟨h1, h2⟩ := step_read U V F b h hh hF hi hm hb
  exact ⟨h1.add (avg_cont hb), h2⟩

theorem raw_id {U : Window} {h : Fld U} (hh : ChartGood h) :
    RawTo h fun p => rawRead h (curve id p.1 p.2) := by
  refine ⟨rawRead_cont hh differentiableOn_id (injOn_id _) (mapsTo_id _), fun z r hz => ?_⟩
  obtain ⟨ρ, hrρ, hρ⟩ := exists_larger hz
  exact tendsto_pushed (P := id) hh differentiableOn_id (injOn_id _) (mapsTo_id _)
    (fun φ => by rw [image_id]; exact φ.tsupport_subset) (fun _ _ => rfl)
    (fun φ z _ => by simp) hz.1 hrρ hρ

/-- **Step 4.** -/
theorem step_area_window : StepAreaWindow :=
  area_window fun U hU => (step_chart U hU).mono fun _ hh => (raw_id hh).circleGood

/-- **Step 5.** -/
theorem step_line_window : StepLineWindow :=
  line_window ((step_chart dWin isBounded_dWin).mono fun _ hh => (raw_id hh).circleGood)

/-- Small image circles are read by the circle averages of the sample. -/
theorem unif_read {U V : Window} {F : ℂ → ℂ} {h : Fld U} (hh : ChartGood h)
    (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U)) {K : Set ℂ} (hK : IsCompact K) (hKV : K ⊆ points V)
    {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ r ∈ Ioo 0 η, ∀ z ∈ K,
      |rawRead h (curve F z r) - quantumCircle h (F z) (r * ‖deriv F z‖)| ≤ ε := by
  obtain ⟨δ, hδ, h1⟩ := step_linear U V F h hh hF hi hm K hKV hK ε hε
  obtain ⟨ρ, hρ, hth⟩ := (hK.image_of_continuousOn (hF.continuousOn.mono hKV)).exists_cthickening_subset_open
    U.isOpen (image_subset_iff.2 fun w hw => hm (hKV hw))
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn ((hF.deriv V.isOpen).continuousOn.mono hKV)
  refine ⟨min δ (ρ / (|D| + 1)), lt_min hδ (by positivity), fun r hr z hz => ?_⟩
  have hr1 : r < δ := hr.2.trans_le (min_le_left _ _)
  have hr2 : r < ρ / (|D| + 1) := hr.2.trans_le (min_le_right _ _)
  have hne : 0 < ‖deriv F z‖ :=
    norm_pos_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hF hi (hKV hz))
  have h2 : r * ‖deriv F z‖ ≤ ρ := by
    rw [lt_div_iff₀ (by positivity)] at hr2
    have h3 : ‖deriv F z‖ ≤ |D| + 1 := (hD z hz).trans (by linarith [le_abs_self D])
    exact (mul_le_mul_of_nonneg_left h3 hr.1.le).trans hr2.le
  have h4 : (F z, r * ‖deriv F z‖) ∈ circleDomain U := ⟨mul_pos hr.1 hne,
    ((closedBall_subset_cthickening (mem_image_of_mem F hz) _).trans (cthickening_mono h2 _)).trans hth⟩
  rw [(raw_id hh).quantum h4]
  exact h1 z hz r ⟨hr.1, hr1⟩

/-- A small multiple of a bounded function stays below a positive continuous function. -/
theorem small_mul {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {u ρ : X → ℝ}
    (hu : ContinuousOn u K) (hρ : ContinuousOn ρ K) (hρ0 : ∀ x ∈ K, 0 < ρ x) :
    ∃ η : ℝ, 0 < η ∧ ∀ r ∈ Ioo 0 η, ∀ x ∈ K, r * u x ≤ ρ x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ _ _ hx => hx.elim⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hρ
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hu
  have h0 := hρ0 x₀ hx₀
  refine ⟨ρ x₀ / (|D| + 1), by positivity, fun r hr x hx => ?_⟩
  have h2 := hr.2
  rw [lt_div_iff₀ (by positivity)] at h2
  have h3 : u x ≤ |D| + 1 := (le_abs_self _).trans ((hD x hx).trans (by linarith [le_abs_self D]))
  exact ((mul_le_mul_of_nonneg_left h3 hr.1.le).trans h2.le).trans (hmin hx)

end IGBlueprint.Lib.N76_1Fin
