import IGBlueprint.Lib.N25_5FinInt

/-! Point values and local integrability of the difference of the two means in the bank chart
(Lib for node 25.5). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Function
open scoped ENNReal ComplexConjugate
open IGBlueprint LQGMetric IGBlueprint.Lib.N26_2
open InteractingSLE.GFF (bumpFun bumpMass bumpMass_pos integral_mul_bumpFun_of_harmonic
  tsupport_bumpFun_subset contDiff_bumpFun bumpFun_nonneg bumpFun_le hasCompactSupport_bumpFun)

namespace IGBlueprint.Lib.N25_5Fin

open N25_5BankRectangle

variable {Ω : Type} {G₁ G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {b : Background} {h M₁ M : Ω → Fld b.U} {A B : Ω → Window} {f : Ω → ℂ → ℂ} {r : ℝ}

/-- **Point values** have a uniformly bounded second moment on smaller half disks. -/
theorem Setup.point_moment (H : Setup G₁ G mΩ P b h M₁ M A B f r) {u : ℝ} (hu0 : 0 < u) (hu : u < r) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ w ∈ halfDisk u, ∃ Z : Ω → ℝ≥0∞, AEMeasurable Z P ∧ ∫⁻ x, Z x ∂P ≤ C ∧
      ∀ᵐ x ∂P, x ∈ {x | MapsTo (f x) (halfDisk r) (points (B x))} →
        Z x = ENNReal.ofReal ((hvalue (M x - M₁ x) ∘ f x) w ^ 2) := by
  set κ : ℝ := min (1 / 4) ((r - u) / (16 * u)) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hκ1 : κ ≤ 1 / 4 := min_le_left _ _
  have hκ2 : κ * u ≤ (r - u) / 16 := by
    calc κ * u ≤ (r - u) / (16 * u) * u := mul_le_mul_of_nonneg_right (min_le_right _ _) hu0.le
      _ = _ := by field_simp
  have hbm := bumpMass_pos
  set e₁ : ℝ := expNegInvGlue 1 with he₁
  have he₁0 : 0 < e₁ := expNegInvGlue.pos_of_pos one_pos
  refine ⟨4 * ENNReal.ofReal (384 * Real.pi * e₁ ^ 2 / (κ ^ 3 * bumpMass ^ 2)),
    ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top, fun w hw => ?_⟩
  have hy : 0 < w.im := hw.1
  have hyu : w.im ≤ u := ((le_abs_self _).trans (Complex.abs_im_le_norm w)).trans
    (mem_ball_zero_iff.1 hw.2).le
  set δ : ℝ := κ * w.im with hδ
  have hδ0 : 0 < δ := mul_pos hκ0 hy
  have hδ1 : δ ≤ w.im / 4 := by rw [hδ]; nlinarith
  have hδ2 : δ ≤ (r - u) / 16 := (mul_le_mul_of_nonneg_left hyu hκ0.le).trans hκ2
  have hm : 0 < δ ^ 2 * bumpMass := by positivity
  let τ : ℂ → ℝ := fun v => (δ ^ 2 * bumpMass)⁻¹ * bumpFun w δ v
  have hτs : tsupport τ ⊆ closedBall w δ := by
    refine (closure_mono fun v hv => ?_).trans (tsupport_bumpFun_subset hδ0)
    exact right_ne_zero_of_mul hv
  have hR := bump_rect (s := (u + r) / 2) hw hδ0 (by linarith)
  obtain ⟨Z, h1, h2, h3⟩ := H.exists_reading (isCompact_closedBall w (2 * δ))
    (a := w.re - 3 * δ) (c := w.re + 3 * δ) (e := w.im + 2 * δ) (s := (u + r) / 2)
    (T := (δ ^ 2 * bumpMass)⁻¹ * e₁) (by linarith) (by linarith) (by linarith)
    (closedBall_sub_rect hδ0 (by linarith)) hR (τ := τ) (contDiff_const.mul (contDiff_bumpFun w δ))
    ((isCompact_closedBall w δ).of_isClosed_subset (isClosed_tsupport _) hτs)
    (hτs.trans ((closedBall_subset_ball (by linarith)).trans ball_subset_interior_closedBall))
    (by positivity) (fun v => by
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hm.le) (bumpFun_nonneg w δ v))]
      exact mul_le_mul_of_nonneg_left (bumpFun_le w δ v) (inv_nonneg.2 hm.le))
  refine ⟨Z, h1, h2.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _), ?_⟩
  · have h4 : (w.im + 2 * δ) ^ 3 ≤ (2 * w.im) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    calc 2 * Real.pi * (w.im + 2 * δ) ^ 2 * ((2 * ((δ ^ 2 * bumpMass)⁻¹ * e₁)) ^ 2 *
          ((w.re + 3 * δ - (w.re - 3 * δ)) * (w.im + 2 * δ)))
        = (w.im + 2 * δ) ^ 3 * (48 * Real.pi * e₁ ^ 2 * δ * ((δ ^ 2 * bumpMass)⁻¹) ^ 2) := by ring
      _ ≤ (2 * w.im) ^ 3 * (48 * Real.pi * e₁ ^ 2 * δ * ((δ ^ 2 * bumpMass)⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 384 * Real.pi * e₁ ^ 2 / (κ ^ 3 * bumpMass ^ 2) := by
          rw [hδ]
          field_simp
          ring
  · filter_upwards [h3, H.harmonic] with x h5 h6 hx
    rw [h5 hx]
    congr 2
    have hsub : closedBall w δ ⊆ halfDisk r := by
      refine fun v hv => ⟨?_, ball_subset_ball (by linarith) (hR (closedBall_sub_rect hδ0 (by linarith)
        (closedBall_subset_closedBall (by linarith) hv)))⟩
      exact (closedBall_sub_rect hδ0 (by linarith) (closedBall_subset_closedBall (by linarith) hv)).2.1
    have h7 := integral_mul_bumpFun_of_harmonic (isOpen_hd r) (h6 hx) hδ0 hsub
    calc ∫ v, hvalue (M x - M₁ x) (f x v) * τ v
        = (δ ^ 2 * bumpMass)⁻¹ * ∫ v, (hvalue (M x - M₁ x) ∘ f x) v * bumpFun w δ v := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun v => by
            show _ * ((δ ^ 2 * bumpMass)⁻¹ * bumpFun w δ v) = _ * (_ * _)
            simp only [comp_apply]; ring)
      _ = _ := by rw [h7]; field_simp

/-- **Local integrability** up to the diameter. -/
theorem Setup.integrable (H : Setup G₁ G mΩ P b h M₁ M A B f r) (hr : 0 < r) :
    ∀ᵐ x ∂P, MapsTo (f x) (halfDisk r) (points (B x)) →
      LocallyIntegrableOn (oddExt (hvalue (M x - M₁ x) ∘ f x)) (ball (0 : ℂ) r) := by
  let u : ℕ → ℝ := fun n => r * (1 - 1 / ((n:ℝ) + 2))
  have hn2 : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 2) ∧ 1 / ((n:ℝ) + 2) < 1 := fun n =>
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]⟩
  have hu0 : ∀ n, 0 < u n := fun n => mul_pos hr (by linarith [(hn2 n).2])
  have hur : ∀ n, u n < r := fun n => by
    show r * (1 - 1 / ((n:ℝ) + 2)) < r
    nlinarith [(hn2 n).1]
  have hulim : Tendsto u atTop (𝓝 r) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [comp_apply]
      push_cast
      ring_nf
    have := (tendsto_const_nhds (x := (1:ℝ))).sub h1 |>.const_mul r
    simpa [u] using this
  have hsub : ∀ n, halfDisk (u n) ⊆ halfDisk r := fun n w hw => ⟨hw.1, ball_subset_ball (hur n).le hw.2⟩
  have hvol : ∀ n, volume (halfDisk (u n)) < ⊤ := fun n =>
    (measure_mono (halfDisk_subset_ball _)).trans_lt measure_ball_lt_top
  have hne : ∀ n, (halfDisk (u n)).Nonempty := fun n => by
    refine ⟨((u n / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · show 0 < (((u n / 2 : ℝ) : ℂ) * Complex.I).im
      simpa using hu0 n
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos (hu0 n))]
      exact half_lt_self (hu0 n)
  have hsq : ∀ᵐ x ∂P, ∀ n, x ∈ {x | MapsTo (f x) (halfDisk r) (points (B x))} →
      ∫⁻ w in halfDisk (u n), ENNReal.ofReal ((hvalue (M x - M₁ x) ∘ f x) w ^ 2) < ⊤ :=
    ae_all_iff.2 fun n => by
      obtain ⟨C, hC, h1⟩ := H.point_moment (hu0 n) (hur n)
      refine ae_lintegral_sq_lt_top (g := fun x => hvalue (M x - M₁ x) ∘ f x)
        (isOpen_hd _) (hne n) (hvol n) hC ?_ h1
      filter_upwards [H.harmonic] with x hx hE
      exact (hx hE).continuousOn.mono (hsub n)
  filter_upwards [hsq, H.harmonic] with x h1 h2 hE
  exact locallyIntegrableOn_of_halfDisks hulim fun n =>
    integrableOn_of_sq (isOpen_hd _) (hvol n) ((h2 hE).continuousOn.mono (hsub n)) (h1 n hE)

end IGBlueprint.Lib.N25_5Fin
