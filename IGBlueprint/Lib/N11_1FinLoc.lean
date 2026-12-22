import IGBlueprint.Lib.N11_1FinKoe

/-! # Node 11.1: the local covariance bound

If the smaller domain contains a long band around the centers of the gates, the two covariances are
close on the gates. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function
open LQGMetric QuantumZipper QuantumZipper.K3
open InteractingSLE (upperHalfPlaneOpens)
open InteractingSLE.LocalSets (energyC norm_gradFeat_sq_eq_energyC)
open scoped ENNReal

namespace IGBlueprint.Lib.N11_1FinCov

variable {F : ℂ → ℂ} {D V : Set ℂ} {i : ℝ}

/-- Square means over a ball in the interior of a gate, by the energy in the middle part. -/
theorem Gated.ball_sq (H : Gated (cell i) 1 F D) (hDH : D ⊆ QuantumZipper.H) {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace D) {S : Set ℂ} (hS : MeasurableSet S) (hSB : S ⊆ box (cell i) 0 1)
    {κ l : ℝ} (hκ : 0 < κ) {M : ℕ} (h1 : ∀ z ∈ S, |Real.log ‖F z‖ - l| < M)
    (h2 : ∀ z ∈ S, κ ≤ ‖deriv F z / F z‖) :
    ∫⁻ z in S, ENNReal.ofReal (f (F z) ^ 2) ≤ ENNReal.ofReal (Real.pi ^ 2 / κ ^ 2) *
      ∫⁻ z in mid l M, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) := by
  set L : ℂ → ℂ := fun z => Complex.log (F z) with hL
  have hfH : f ∈ zeroSpace QuantumZipper.H := ⟨hf.1, hf.2.1, hf.2.2.trans hDH⟩
  have hne : ∀ z ∈ box (cell i) 0 1, F z ≠ 0 := fun z hz h => by
    have : 0 < (F z).im := hDH (H.maps hz)
    rw [h] at this
    exact lt_irrefl _ this
  have h3 := lintegral_comp_holo (H.isOpen) (H.log_diff hDH) (H.log_inj hDH)
    (fun z hz => CA.deriv_ne_zero_of_injOn H.isOpen (H.log_diff hDH) (H.log_inj hDH) hz) hS hSB
    fun w => ENNReal.ofReal (pull univ Real.pi Complex.exp f w ^ 2)
  have h4 : L '' S ⊆ box (Ioo (l - M) (l + M)) 0 Real.pi := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, (H.log_maps hDH (hSB hz)).2⟩
    have := h1 z hz
    rw [abs_lt] at this
    show (Complex.log (F z)).re ∈ _
    rw [Complex.log_re]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have h5 := gated_exp.box_sq hfH (B := Ioo (l - M) (l + M)) measurableSet_Ioo (subset_univ _)
    Real.pi_pos.le (Or.inl rfl)
  rw [sub_zero, gated_exp.energy_image hfH (isOpen_box isOpen_Ioo _ _)
    (box_mono (subset_univ _) _ _)] at h5
  have h6 : ∫⁻ z in S, ENNReal.ofReal (f (F z) ^ 2) ≤ ENNReal.ofReal ((κ ^ 2)⁻¹) *
      ∫⁻ z in S, ENNReal.ofReal (‖deriv L z‖ ^ 2) *
        ENNReal.ofReal (pull univ Real.pi Complex.exp f (L z) ^ 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_restrict_mem hS).mono fun z hz => ?_)
    have hz' := hSB hz
    rw [pull_eq (H.log_maps hDH hz'), ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hL, Complex.exp_log (hne z hz'), H.log_deriv hDH hz', ← mul_assoc]
    refine le_mul_of_one_le_left (sq_nonneg _) ?_
    rw [inv_mul_eq_div, one_le_div (by positivity)]
    exact pow_le_pow_left₀ hκ.le (h2 z hz) 2
  refine h6.trans ?_
  rw [← h3]
  refine (mul_le_mul_right ((lintegral_mono_set h4).trans h5) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
  rfl

/-- Points of the interior of a gate see small representatives. -/
theorem exists_inner {η δ ε : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 10) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ (i : ℝ) (F : ℂ → ℂ) (D V : Set ℂ), Gated (cell i) 1 F D → IsOpen D →
      D ⊆ QuantumZipper.H → IsOpen V → V ⊆ D → δ ≤ ‖deriv F (cpt i)‖ / ‖F (cpt i)‖ →
      (∀ z ∈ D, |Real.log ‖z‖ - Real.log ‖F (cpt i)‖| ≤ R → z ∈ V) →
      ∀ e ∈ Perp D V, ∀ g, Rep D V e g → ∀ z : ℂ, |z.re - 10 * i| ≤ 33 / 10 →
        z.im ∈ Icc η (1 - η) → g (F z) ^ 2 ≤ ε * ‖e‖ ^ 2 := by
  obtain ⟨K, hK, hKm⟩ := exists_mean
  obtain ⟨M, κ, hκ, hlog⟩ := exists_log_bound (η := η / 2) (by linarith) (by linarith)
  obtain ⟨K₂, hK₂, hmid⟩ := exists_mid
  set c := K / (η / 2) ^ 2 * (2 * (Real.pi ^ 2 / (κ * δ) ^ 2)) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (c * K₂ / ε)
  have hJ0 : (0 : ℝ) < J := lt_of_le_of_lt (by positivity) hJ
  refine ⟨M + J, by positivity, fun i F D V H hD hDH hV hVD hd hDV e he g hg z hx hy => ?_⟩
  obtain ⟨f, hf, hfe⟩ := exists_seq hD he.1
  set l := Real.log ‖F (cpt i)‖ with hl
  have hB1 : ∀ w ∈ Metric.closedBall z (η / 2), |w.re - 10 * i| ≤ 7 / 2 ∧
      w.im ∈ Icc (η / 2) (1 - η / 2) := fun w hw => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have h1 := (Complex.abs_re_le_norm (w - z)).trans hw
    have h2 := (Complex.abs_im_le_norm (w - z)).trans hw
    rw [Complex.sub_re] at h1
    rw [Complex.sub_im] at h2
    rw [abs_le] at h1 h2 hx
    refine ⟨abs_le.2 ⟨by linarith [h1.1, hx.1], by linarith [h1.2, hx.2]⟩, ?_, ?_⟩
    · linarith [h2.1, hy.1]
    · linarith [h2.2, hy.2]
  have hB : Metric.closedBall z (η / 2) ⊆ box (cell i) 0 1 := fun w hw =>
    ball_cell (by linarith) (hB1 w hw).1 (hB1 w hw).2 (Metric.mem_ball_self (by linarith : 0 < η / 2))
  have hBV : MapsTo F (Metric.closedBall z (η / 2)) V := fun w hw => by
    refine hDV _ (H.maps (hB hw)) ?_
    have := (hlog i δ F D H hDH hd w (hB1 w hw).1 (hB1 w hw).2).1
    linarith
  have hbound : ∀ ξ : ℝ, 0 < ξ → g (F z) ^ 2 ≤ c * (K₂ * ‖e‖ ^ 2 / J + ξ) := fun ξ hξ => by
    have h1 := hmid D V l (M + J) M J hD hDH hV hVD (by exact_mod_cast hJ0) le_rfl hDV e he f hf hfe ξ hξ
    have h2 := H.point hKm hD hDH hV hVD hg hf hfe (by linarith : 0 < η / 2) hB hBV
      (S := ENNReal.ofReal (Real.pi ^ 2 / (κ * δ) ^ 2) *
        ENNReal.ofReal (K₂ * ‖e‖ ^ 2 / J + ξ)) (h1.mono fun n hn => by
        have h3 := H.ball_sq hDH (hf n) Metric.isClosed_closedBall.measurableSet hB
          (mul_pos hκ hδ) (l := l) (M := M)
          (fun w hw => (hlog i δ F D H hDH hd w (hB1 w hw).1 (hB1 w hw).2).1)
          fun w hw => (hlog i δ F D H hDH hd w (hB1 w hw).1 (hB1 w hw).2).2
        refine le_trans (le_of_eq ?_) (h3.trans (mul_le_mul_right hn _))
        refine setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun w hw => ?_
        rw [pull_eq (hB hw)])
    have h30 : ∀ t, 2 * ENNReal.ofReal t = ENNReal.ofReal (2 * t) := fun t => by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [← ENNReal.ofReal_mul (by positivity), h30, ← ENNReal.ofReal_mul (by positivity)] at h2
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h2.trans_eq ?_)
    congr 1
    rw [hc]
    ring
  have h1 : g (F z) ^ 2 ≤ c * (K₂ * ‖e‖ ^ 2 / J) := by
    refine le_of_forall_pos_le_add fun ξ hξ => ?_
    refine (hbound (ξ / c) (by positivity)).trans_eq ?_
    field_simp
  refine h1.trans ?_
  rw [div_lt_iff₀ hε] at hJ
  rw [mul_div_assoc', div_le_iff₀ hJ0]
  nlinarith [sq_nonneg ‖e‖]

theorem cell_sub {n : ℕ} (i : Fin n) : cell (i : ℝ) ⊆ cells n 4 := fun x hx =>
  mem_cells.2 ⟨i, by rw [abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

theorem volume_strip (n : ℕ) {a p q : ℝ} (_ha : 0 ≤ a) (hpq : p ≤ q) :
    volume (box (ccells n a) p q) ≤ ENNReal.ofReal (n * (2 * a) * (q - p)) := by
  have h1 : box (ccells n a) p q ⊆ ⋃ i : Fin n, box (Icc (10 * (i : ℝ) - a) (10 * i + a)) p q := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz.1
    exact mem_iUnion.2 ⟨i, hi, hz.2⟩
  refine (measure_mono h1).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  have h2 : ∀ i : Fin n, volume (box (Icc (10 * (i : ℝ) - a) (10 * i + a)) p q) =
      ENNReal.ofReal (2 * a * (q - p)) := fun i => by
    have h3 := lintegral_box (measurableSet_Icc (a := 10 * (i : ℝ) - a) (b := 10 * i + a)) p q
      (F := fun _ => 1) measurable_const
    rw [setLIntegral_one] at h3
    rw [h3]
    simp only [setLIntegral_one, Real.volume_Ioo, setLIntegral_const, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc (n : ℝ),
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

/-- The weight of the points: small in the interior, bounded near the rails. -/
def wt (η ε K : ℝ) (z : ℂ) : ℝ := ε + {z : ℂ | z.im < η ∨ 1 - η < z.im}.indicator (fun _ => K) z

theorem wt_meas (η ε K : ℝ) : Measurable (wt η ε K) :=
  measurable_const.add (measurable_const.indicator
    ((measurableSet_lt Complex.measurable_im measurable_const).union
      (measurableSet_lt measurable_const Complex.measurable_im)))

theorem wt_nonneg {η ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) (z : ℂ) : 0 ≤ wt η ε K z :=
  add_nonneg hε (indicator_nonneg (fun _ _ => hK) _)

theorem wt_le {η ε K : ℝ} (hK : 0 ≤ K) (z : ℂ) : wt η ε K z ≤ ε + K :=
  add_le_add le_rfl (indicator_le_self' (fun _ _ => hK) _)

theorem wt_int {n : ℕ} {θ : ℝ → ℝ} {L η ε K : ℝ} {A : Set ℝ} (hc : HCut A (ccells n (33 / 10)) θ L)
    (hε : 0 ≤ ε) (hK : 0 ≤ K) (hη : 0 ≤ η) :
    ∫ z in box (ccells n (33 / 10)) 0 1, deriv θ z.re ^ 2 * wt η ε K z ≤
      L ^ 2 * (n * (33 / 5) * (ε + 2 * η * K)) := by
  have hbm := measurableSet_box (isCompact_ccells n (33 / 10)).measurableSet 0 1
  have h0 : ∀ z, 0 ≤ deriv θ z.re ^ 2 * wt η ε K z := fun z =>
    mul_nonneg (sq_nonneg _) (wt_nonneg hε hK z)
  have hθm : Measurable fun z : ℂ => deriv θ z.re ^ 2 :=
    ((measurable_deriv θ).comp Complex.measurable_re).pow_const 2
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0)
    (hθm.mul (wt_meas η ε K)).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have h1 : ∀ z ∈ box (ccells n (33 / 10)) 0 1, ENNReal.ofReal (deriv θ z.re ^ 2 * wt η ε K z) ≤
      ENNReal.ofReal (L ^ 2) * (ENNReal.ofReal ε +
        ((box (ccells n (33 / 10)) 0 η).indicator (fun _ => ENNReal.ofReal K) z +
        (box (ccells n (33 / 10)) (1 - η) 1).indicator (fun _ => ENNReal.ofReal K) z)) := fun z hz => by
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc.slope _) 2
    rw [wt, ENNReal.ofReal_add hε (indicator_nonneg (fun _ _ => hK) _)]
    refine add_le_add le_rfl ?_
    by_cases hw : z ∈ {z : ℂ | z.im < η ∨ 1 - η < z.im}
    · rw [indicator_of_mem hw]
      rcases hw with h | h
      · rw [indicator_of_mem (show z ∈ box (ccells n (33 / 10)) 0 η from ⟨hz.1, hz.2.1, h⟩)]
        exact le_self_add
      · rw [indicator_of_mem (show z ∈ box (ccells n (33 / 10)) (1 - η) 1 from ⟨hz.1, h, hz.2.2⟩)]
        exact le_add_self
    · rw [indicator_of_notMem hw, ENNReal.ofReal_zero]
      exact zero_le
  refine (lintegral_mono_ae ((ae_restrict_mem hbm).mono h1)).trans ?_
  have hm1 := measurableSet_box (isCompact_ccells n (33 / 10)).measurableSet 0 η
  have hm2 := measurableSet_box (isCompact_ccells n (33 / 10)).measurableSet (1 - η) 1
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
    lintegral_add_left (measurable_const.indicator hm1), ENNReal.ofReal_mul (sq_nonneg _)]
  refine mul_le_mul_right ?_ _
  have e1 := volume_strip n (a := 33 / 10) (p := 0) (q := 1) (by norm_num) (by norm_num)
  have e2 := volume_strip n (a := 33 / 10) (p := 0) (q := η) (by norm_num) hη
  have e3 := volume_strip n (a := 33 / 10) (p := 1 - η) (q := 1) (by norm_num) (by linarith)
  have g2 : ∫⁻ z in box (ccells n (33 / 10)) 0 1,
      (box (ccells n (33 / 10)) 0 η).indicator (fun _ => ENNReal.ofReal K) z ≤
      ENNReal.ofReal K * ENNReal.ofReal (n * (2 * (33 / 10)) * (η - 0)) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_indicator_const hm1]
    exact mul_le_mul_right e2 _
  have g3 : ∫⁻ z in box (ccells n (33 / 10)) 0 1,
      (box (ccells n (33 / 10)) (1 - η) 1).indicator (fun _ => ENNReal.ofReal K) z ≤
      ENNReal.ofReal K * ENNReal.ofReal (n * (2 * (33 / 10)) * (1 - (1 - η))) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_indicator_const hm2]
    exact mul_le_mul_right e3 _
  rw [setLIntegral_const]
  refine (add_le_add (mul_le_mul_right e1 _) (add_le_add g2 g3)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul hK,
    ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg hK (mul_nonneg (by positivity) (by linarith))),
    ← ENNReal.ofReal_add (by positivity) (add_nonneg (mul_nonneg hK (mul_nonneg (by positivity)
      (by linarith))) (mul_nonneg hK (mul_nonneg (by positivity) (by linarith))))]
  congr 1
  ring

/-- **The local trace bound.** -/
theorem exists_local (n : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : ∃ R : ℝ, 0 < R ∧
    ∀ (F : ℂ → ℂ) (D V : Set ℂ), Gated (cells n 4) 1 F D → IsOpen D → D ⊆ QuantumZipper.H →
    IsOpen V → V ⊆ D → F '' box (cells n (7 / 2)) 0 1 ⊆ V →
    (∀ i : Fin n, δ ≤ ‖deriv F (cpt i)‖ / ‖F (cpt i)‖) →
    (∀ i : Fin n, ∀ z ∈ D, |Real.log ‖z‖ - Real.log ‖F (cpt i)‖| ≤ R → z ∈ V) →
    ∀ (r : ℕ) (Φ : Fin r → TestOn upperHalfPlaneOpens),
    (∀ i z, Φ i z ≠ 0 → z ∈ F '' box (cells n (31 / 10)) 0 1) →
    (∀ i j, zeroGFFTestCov V (Φ i) (Φ j) = if i = j then 1 else 0) →
    ∑ i, (zeroGFFTestCov D (Φ i) (Φ i) - zeroGFFTestCov V (Φ i) (Φ i)) ≤ ε := by
  obtain ⟨K₁, hK₁, hK⟩ := exists_unif
  obtain ⟨L, hL, hcut⟩ := exists_hcut
  obtain ⟨θ, hθ, hθ1⟩ := hcut n
  set c := (2 * Real.pi)⁻¹ * (L ^ 2 * (n * (33 / 5))) with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 10 ∧ c * (2 * η * K₁) ≤ ε / 2 := by
    refine ⟨min (1 / 10) (ε / (4 * (c + 1) * K₁)), by positivity, min_le_left _ _, ?_⟩
    have h1 : c * (2 * min (1 / 10) (ε / (4 * (c + 1) * K₁)) * K₁) ≤
        c * (2 * (ε / (4 * (c + 1) * K₁)) * K₁) := by
      gcongr
      exact min_le_right _ _
    refine h1.trans ?_
    have h2 : c * (2 * (ε / (4 * (c + 1) * K₁)) * K₁) = c / (c + 1) * (ε / 2) := by
      field_simp
      ring
    rw [h2]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨R, hR, hin⟩ := exists_inner hη0 hη1 hδ (ε := ε / (2 * (c + 1))) (by positivity)
  refine ⟨R, hR, fun F D V H hD hDH hV hVD hFV hd hDV r Φ hs ho => ?_⟩
  have H' : Gated (cells n (7 / 2)) 1 F D := H.mono (isOpen_cells _ _) (cells_mono n (by norm_num))
  have h1 := gate_trace H' hD hDH hθ hV hVD
    ((image_mono (box_mono (ccells_sub n (by norm_num)) 0 1)).trans hFV)
    (μ := wt η (ε / (2 * (c + 1))) K₁)
    (wt_nonneg (by positivity) hK₁.le) (wt_meas _ _ _) (wt_le hK₁.le)
    (fun e he g hg z hz => ?_)
    (cells_mono n (by norm_num)) hθ1 Φ hs ho
  · refine h1.trans ((mul_le_mul_of_nonneg_left (wt_int hθ (by positivity) hK₁.le hη0.le)
      (by positivity)).trans ?_)
    have h2 : (2 * Real.pi)⁻¹ * (L ^ 2 * (n * (33 / 5) * (ε / (2 * (c + 1)) + 2 * η * K₁))) =
        c / (c + 1) * (ε / 2) + c * (2 * η * K₁) := by
      rw [hc]
      field_simp
    rw [h2]
    have h3 : c / (c + 1) * (ε / 2) ≤ ε / 2 := by
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [div_le_one (by positivity)]
      linarith
    linarith
  · by_cases hw : z ∈ {z : ℂ | z.im < η ∨ 1 - η < z.im}
    · have h2 := hK _ F D V H' hD hDH hV hVD (mapsTo_iff_image_subset.2 hFV) e he g hg z
        (box_mono (ccells_sub n (by norm_num)) 0 1 hz) (near_cells hz.1)
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [wt, indicator_of_mem hw]
      have : 0 ≤ ε / (2 * (c + 1)) := by positivity
      linarith
    · obtain ⟨i, hi⟩ := mem_ccells.1 hz.1
      rw [mem_ofPred_eq, not_or, not_lt, not_lt] at hw
      have h2 := hin i F D V (H.mono isOpen_Ioo (cell_sub i)) hD hDH hV hVD (hd i) (hDV i) e he g hg z
        hi ⟨hw.1, hw.2⟩
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [wt, le_add_iff_nonneg_right]
      exact indicator_nonneg (fun _ _ => hK₁.le) _

end IGBlueprint.Lib.N11_1FinCov
