import IGBlueprint.Lib.N13_4FinClr
import IGBlueprint.Lib.N10_9FinWolff
import IGBlueprint.Lib.N10_9FinWn

/-!
# Node 13.4: the two places of the origin in the chart after the first stub

`zero_clear`: if the path after the stub keeps a distance from the real line at the scale of the stub, then in the chart of
the slit half-plane it stays away from both places of the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N13_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N10_7Fin IGBlueprint.Lib.N10_9Fin
open IGBlueprint.Lib.N5_3Fin (toRound toRound_pt)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- **The chart of a slit is a chart that may glue boundary points.** -/
theorem slit_zp {a : Curve} (ha : Stub a) {h : SphereMap} {r : Side → ℝ → ℝ} (hs : Slit a h r) : Zp h := by
  have hf := hs.fine ha
  have hu : ∀ p ∈ closure half, ∀ q ∈ half, h p = h q → p = q := fun p hp q hq e => hf.sg p hp q (kor_half hq) e
  have hne : ∀ z ∈ Hbar, h (pt z) ≠ pole := fun z hz e =>
    OnePoint.coe_ne_infty z (hs.pol _ (N6_1.pt_mem_closure_half' hz) e)
  have hv : ∀ z ∈ Hbar, h (pt z) = pt (localCoord h z) := fun z hz => (N17_2Chart.pt_value (hne z hz)).symm
  have hHb : ∀ z ∈ H, z ∈ Hbar := fun z hz => QuantumZipper.H_subset_Hbar hz
  refine ⟨hf.cont, hf.injh, hf.up, hf.diff, hu, fun q C hC hpre => ?_⟩
  by_cases hq : q = pole
  · intro x hx x' hx'
    have h1 : ∀ p ∈ C, p = pole := fun p hp => hs.pol p (hC hp).1 ((hC hp).2.trans hq)
    rw [h1 x hx, h1 x' hx']
  have hCp : ∀ p ∈ C, p ≠ pole := fun p hp e => hq (by
    have h1 : h p = q := (hC hp).2
    rw [← h1, e]; exact hs.chart.2.2)
  have hCv : ∀ p ∈ C, p = pt (value p) := fun p hp => (N17_2Chart.pt_value (hCp p hp)).symm
  have hCH : ∀ p ∈ C, value p ∈ Hbar := fun p hp => mem_hbar (by rw [← hCv p hp]; exact (hC hp).1)
  have hpre' : IsPreconnected (value '' C) := hpre.image _ fun p hp =>
    (N4_5.continuousAt_value (hCp p hp)).continuousWithinAt
  have key := InteractingSLE.subsingleton_of_isPreconnected_of_forall_eq (F := localCoord h) hf.diff (fun z hz => ?_)
    (fun z hz w hw e => ?_) (fun x hx => ?_) hpre' (c := value q) (by rintro _ ⟨p, hp, rfl⟩; exact hCH p hp)
    (by
      rintro _ ⟨p, hp, rfl⟩
      show value (h (pt (value p))) = _
      rw [← hCv p hp]; exact congrArg value (hC hp).2)
  · intro x hx x' hx'
    rw [hCv x hx, hCv x' hx', key ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩]
  · have h1 := hf.cont.comp OnePoint.continuous_coe.continuousOn (fun w (hw : w ∈ Hbar) => N6_1.pt_mem_closure_half' hw) z hz
    exact ContinuousAt.comp_continuousWithinAt (f := fun z => h (pt z)) (N4_5.continuousAt_value (hne z hz)) h1
  · have h1 : h (pt z) = h (pt w) := by rw [hv z (hHb z hz), hv w (hHb w hw), e]
    exact OnePoint.coe_injective (hf.injh ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ h1)
  · rintro ⟨w, hw, e⟩
    have hxb : x ∈ Hbar := hx.ge
    have h1 : h (pt x) = h (pt w) := by rw [hv x hxb, hv w (hHb w hw), e]
    have h2 := OnePoint.coe_injective (hu _ (N6_1.pt_mem_closure_half' hxb) _ ⟨w, hw, rfl⟩ h1)
    rw [h2] at hx
    exact absurd hx (ne_of_gt hw)

/-- Close points of the round disk are close in the half-plane. -/
theorem round_near {z w : ℂ} {M ω : ℝ} (hz : z ∈ Hbar) (hw : w ∈ Hbar) (hzM : ‖z‖ ≤ M) (hwM : ‖w‖ ≤ M)
    (h : ‖toRound (pt z) - toRound (pt w)‖ ≤ ω) : ‖z - w‖ ≤ ω * (M + 1) ^ 2 / 2 := by
  have h1 : z + Complex.I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hz
  have h2 : w + Complex.I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hw
  have h3 : z - w = (toRound (pt z) - toRound (pt w)) * ((z + Complex.I) * (w + Complex.I)) / (2 * Complex.I) := by
    rw [toRound_pt, toRound_pt]
    unfold QuantumZipper.CA.cayley
    field_simp
    ring
  have h4 : ∀ {z : ℂ}, ‖z‖ ≤ M → ‖z + Complex.I‖ ≤ M + 1 := fun {z} hz =>
    (norm_add_le _ _).trans (by rw [Complex.norm_I]; linarith)
  have h0 : 0 ≤ ω := (norm_nonneg _).trans h
  have h5 : 0 ≤ M := (norm_nonneg _).trans hzM
  rw [h3, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_two, mul_one]
  gcongr
  rw [pow_two]
  exact mul_le_mul (h4 hzM) (h4 hwM) (norm_nonneg _) (by positivity)

/-- **The rest of the path stays away from both places of the origin.** -/
theorem zero_clear {κ : ℝ} (hκ : 0 < κ) : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ {n : ℝ} {a : Curve} {h : SphereMap} {r : Side → ℝ → ℝ},
    Stub a → Slit a h r → Nr h (176 * Real.exp (-n)) → ∀ {y : Curve}, Middle y →
    (∀ z, z ≠ 0 → pt z ∈ y.trace → ∀ w, h (pt z) = pt w → ‖w‖ ≤ 528 * Real.exp (-n) → κ * Real.exp (-n) ≤ w.im) →
    ∀ s, ∀ z ∈ ball ((s.sign * r s 0 : ℝ) : ℂ) (η * |s.sign * r s 0|), pt z ∉ y.trace := by
  obtain ⟨ρ₀, h0, h1, H⟩ := wolff (ω := κ / (528 + 1) ^ 2) (by positivity)
  refine ⟨ρ₀ ^ 2, by positivity, by nlinarith, fun {n a h r} ha hs hn {y} hy hev s z hz hzy => ?_⟩
  set ρ := Real.exp (-n) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hr0 : 0 < r s 0 := hs.pos s 0 le_rfl
  set x : ℝ := s.sign * r s 0 with hx
  have hxa : |x| = r s 0 := by rw [hx, N13_1Fin.abs_sign_mul, abs_of_pos hr0]
  have hx0 : x ≠ 0 := fun e => by rw [e, abs_zero] at hxa; linarith
  have hxρ : |x| ≤ 176 * ρ := by
    have := place_near hs hn s (m := 0) le_rfl
    rw [sub_zero] at this
    rw [hxa]; exact (le_abs_self _).trans this
  obtain ⟨t, ⟨ht1, ht2⟩, hwf⟩ := H (zp_dl (slit_zp ha hs) (-n)) hx0
  set R := t * |x| with hR
  have ht0 : 0 < t := (by positivity : (0 : ℝ) < ρ₀ ^ 2).trans ht1
  have hxp : 0 < |x| := abs_pos.2 hx0
  have hR0 : 0 < R := mul_pos ht0 hxp
  have hRx : R < |x| := by nlinarith
  -- the path crosses the circle
  obtain ⟨z₁, hz₁, hz₁R⟩ : ∃ z₁ : ℂ, pt z₁ ∈ y.trace ∧ ‖z₁ - x‖ = R := by
    by_contra hcon
    push Not at hcon
    have o1 : IsOpen (pt '' ball (x : ℂ) R) := OnePoint.isOpenMap_coe _ isOpen_ball
    have o2 : IsOpen (pt '' closedBall (x : ℂ) R)ᶜ :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have hcov : y.trace ⊆ pt '' ball (x : ℂ) R ∪ (pt '' closedBall (x : ℂ) R)ᶜ := fun p hp => by
      by_cases h2 : p ∈ pt '' closedBall (x : ℂ) R
      · obtain ⟨u, hu, rfl⟩ := h2
        refine .inl ⟨u, ?_, rfl⟩
        rw [mem_closedBall, dist_eq_norm] at hu
        rw [mem_ball, dist_eq_norm]
        exact lt_of_le_of_ne hu (hcon u hp)
      · exact .inr h2
    have hpre : IsPreconnected y.trace := isPreconnected_Icc.image _ (N17_2Window.continuous_run y).continuousOn
    obtain ⟨p, -, ⟨u, hu, e1⟩, h3⟩ := hpre _ _ o1 o2 hcov ⟨pt z, hzy, z, ball_subset_ball (by rw [hR]; nlinarith) hz, rfl⟩
      ⟨pt 0, by rw [← hy.1.1]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, by
        rintro ⟨u, hu, e⟩
        rw [OnePoint.coe_injective e, mem_closedBall, dist_eq_norm, zero_sub, norm_neg, Complex.norm_real,
          Real.norm_eq_abs] at hu
        linarith⟩
    exact h3 ⟨u, ball_subset_closedBall hu, e1⟩
  have hz₁b : z₁ ∈ Hbar := mem_hbar (hy.1.2.2 hz₁)
  have hz₁0 : z₁ ≠ 0 := fun e => by
    rw [e, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hz₁R; linarith
  have hz₁n : ‖z₁‖ ≤ |x| + R := by
    have := norm_add_le (z₁ - x) (x : ℂ)
    rw [sub_add_cancel, hz₁R, Complex.norm_real, Real.norm_eq_abs] at this; linarith
  obtain ⟨w₁, hw₁, hw₁n⟩ := hn z₁ hz₁b
  have hw₁M : ‖w₁‖ ≤ 528 * ρ := by
    have := norm_add_le (w₁ - z₁) z₁
    rw [sub_add_cancel] at this; linarith
  have hκw := hev z₁ hz₁0 hz₁ w₁ hw₁ hw₁M
  have hw₁b : w₁ ∈ Hbar := (by positivity : (0 : ℝ) ≤ κ * ρ).trans hκw
  -- the real end of the circle
  obtain ⟨m, hm, hmr⟩ := hs.all s (r s 0 + R) (by linarith)
  have hq : h (realPt (s.sign * (r s 0 + R))) = realPt (s.sign * m) := by rw [hmr]; exact hs.val s m hm
  have hmM : m ≤ 528 * ρ := by
    have := (abs_le.1 (place_near hs hn s hm)).1
    rw [← hmr] at this; linarith
  have c1 : pt z₁ ∈ circ x R := mem_circ.2 ⟨hz₁b, hz₁R⟩
  have c2 : realPt (s.sign * (r s 0 + R)) ∈ circ x R := by
    refine mem_circ.2 ⟨by simp, ?_⟩
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hx, ← mul_sub, N13_1Fin.abs_sign_mul,
      add_sub_cancel_left, abs_of_pos hR0]
  have h3 := hwf _ c1 _ c2
  have en : Real.exp (- -n) * ρ = 1 := by rw [hρ, ← Real.exp_add]; simp
  have hEp : 0 < Real.exp (- -n) := Real.exp_pos _
  have h4 : (dl (-n) ∘ h) (pt z₁) = pt (((Real.exp (- -n) : ℝ) : ℂ) * w₁) := by
    show dl (-n) (h (pt z₁)) = _
    rw [hw₁]; rfl
  have h5 : (dl (-n) ∘ h) (realPt (s.sign * (r s 0 + R))) = pt ((Real.exp (- -n) * (s.sign * m) : ℝ) : ℂ) := by
    show dl (-n) (h _) = _
    rw [hq]
    show pt (((Real.exp (- -n) : ℝ) : ℂ) * ((s.sign * m : ℝ) : ℂ)) = _
    rw [← Complex.ofReal_mul]
  rw [h4, h5] at h3
  have h6 := round_near (M := 528) ?_ (by simp [Hbar]) ?_ ?_ h3
  · have h7 : (((Real.exp (- -n) : ℝ) : ℂ) * w₁ - ((Real.exp (- -n) * (s.sign * m) : ℝ) : ℂ)).im = Real.exp (- -n) * w₁.im := by
      rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im, sub_zero]
    have h8 := (Complex.abs_im_le_norm _).trans h6
    rw [h7] at h8
    have h9 : κ ≤ Real.exp (- -n) * w₁.im := by
      calc κ = Real.exp (- -n) * (κ * ρ) := by rw [mul_left_comm, en, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hκw hEp.le
    have h10 := (le_abs_self _).trans h8
    have h11 : κ / (528 + 1) ^ 2 * (528 + 1) ^ 2 / 2 = κ / 2 := by field_simp
    linarith
  · show 0 ≤ (((Real.exp (- -n) : ℝ) : ℂ) * w₁).im
    rw [Complex.im_ofReal_mul]; exact mul_nonneg hEp.le hw₁b
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hEp.le]
    calc _ ≤ Real.exp (- -n) * (528 * ρ) := mul_le_mul_of_nonneg_left hw₁M hEp.le
      _ = 528 := by rw [mul_left_comm, en, mul_one]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, N13_1Fin.abs_sign_mul, abs_of_pos hEp, abs_of_nonneg hm]
    calc _ ≤ Real.exp (- -n) * (528 * ρ) := mul_le_mul_of_nonneg_left hmM hEp.le
      _ = 528 := by rw [mul_left_comm, en, mul_one]

end IGBlueprint.Lib.N13_4Fin
