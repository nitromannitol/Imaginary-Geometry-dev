import IGBlueprint.Lib.N11_4RnrMid
import IGBlueprint.Lib.N11_1WidLoc

/-! # Node 11.3, the piece of the band: the local covariance bound

`inner_piece`, `local_piece`: `exists_inner` and `exists_local` of `N11_1WidLoc`, where the smaller domain is only asked to contain, for each gate,
the component of the band which holds the center of the gate. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function
open LQGMetric QuantumZipper QuantumZipper.K3
open InteractingSLE (upperHalfPlaneOpens)
open InteractingSLE.LocalSets (energyC norm_gradFeat_sq_eq_energyC)
open scoped ENNReal

namespace IGBlueprint.Lib.Wid.N11_1FinCov

open IGBlueprint.Lib.N11_1FinCov IGBlueprint.Lib.N11_4Rnr

variable [Tall]

/-- The piece of the open band of radius `R` at `q` in the domain `D`. -/
def pc (D : Set ℂ) (R : ℝ) (q : ℂ) : Set ℂ := connectedComponentIn (D ∩ {z | |Real.log ‖z‖ - Real.log ‖q‖| < R}) q

theorem band_op {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H) (R l : ℝ) :
    IsOpen (D ∩ {z : ℂ | |Real.log ‖z‖ - l| < R}) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => inter_mem (hD.mem_nhds hz.1) ?_
  have h0 : z ≠ 0 := fun e => by
    have h1 : (0 : ℝ) < z.im := hDH hz.1
    rw [e] at h1; exact lt_irrefl _ h1
  have hc : ContinuousAt (fun w : ℂ => |Real.log ‖w‖ - l|) z :=
    (((Real.continuousAt_log (norm_ne_zero_iff.2 h0)).comp continuous_norm.continuousAt).sub continuousAt_const).abs
  exact hc.eventually (gt_mem_nhds hz.2)

theorem pc_clop {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H) {R : ℝ} {q : ℂ} : Clop D (pc D R q) (Real.log ‖q‖) R := by
  have ho := band_op hD hDH R (Real.log ‖q‖)
  refine ⟨ho.connectedComponentIn, (connectedComponentIn_subset _ _).trans inter_subset_left, fun z hz hl hc => ?_⟩
  obtain ⟨w, h1, h2⟩ := mem_closure_iff.1 hc _ ho.connectedComponentIn (mem_connectedComponentIn (show z ∈ D ∩ {z | |Real.log ‖z‖ - Real.log ‖q‖| < R} from ⟨hz, hl⟩))
  show z ∈ connectedComponentIn _ q
  rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq h1]
  exact mem_connectedComponentIn ⟨hz, hl⟩

/-- Points of the interior of a gate see small representatives, if the smaller domain contains the piece of the band at the center. -/
theorem inner_piece {η δ ε : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 10) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ (i : ℝ) (F : ℂ → ℂ) (D V : Set ℂ), Gated (cell i) Hh F D → IsOpen D →
      D ⊆ QuantumZipper.H → IsOpen V → V ⊆ D → δ ≤ ‖deriv F (cpt i)‖ / ‖F (cpt i)‖ →
      pc D R (F (cpt i)) ⊆ V →
      ∀ e ∈ Perp D V, ∀ g, Rep D V e g → ∀ z : ℂ, |z.re - 10 * i| ≤ 33 / 10 →
        z.im ∈ Icc η (Hh - η) → g (F z) ^ 2 ≤ ε * ‖e‖ ^ 2 := by
  obtain ⟨K, hK, hKm⟩ := exists_mean
  obtain ⟨M, κ, hκ, hlog⟩ := exists_log_bound (η := η / 2) (by linarith) (by linarith)
  obtain ⟨K₂, hK₂, hmid⟩ := exists_midW
  set c := K / (η / 2) ^ 2 * (2 * (Real.pi ^ 2 / (κ * δ) ^ 2)) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (c * K₂ / ε)
  have hJ0 : (0 : ℝ) < J := lt_of_le_of_lt (by positivity) hJ
  refine ⟨M + J, by positivity, fun i F D V H hD hDH hV hVD hd hDV e he g hg z hx hy => ?_⟩
  obtain ⟨f, hf, hfe⟩ := exists_seq hD he.1
  set l := Real.log ‖F (cpt i)‖ with hl
  have hB1 : ∀ w ∈ Metric.closedBall z (η / 2), |w.re - 10 * i| ≤ 7 / 2 ∧
      w.im ∈ Icc (η / 2) (Hh - η / 2) := fun w hw => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have h1 := (Complex.abs_re_le_norm (w - z)).trans hw
    have h2 := (Complex.abs_im_le_norm (w - z)).trans hw
    rw [Complex.sub_re] at h1
    rw [Complex.sub_im] at h2
    rw [abs_le] at h1 h2 hx
    refine ⟨abs_le.2 ⟨by linarith [h1.1, hx.1], by linarith [h1.2, hx.2]⟩, ?_, ?_⟩
    · linarith [h2.1, hy.1]
    · linarith [h2.2, hy.2]
  have hB : Metric.closedBall z (η / 2) ⊆ box (cell i) 0 Hh := fun w hw =>
    ball_cell (by linarith) (hB1 w hw).1 (hB1 w hw).2 (Metric.mem_ball_self (by linarith : 0 < η / 2))
  have hHp := Hh_pos
  have hH1 := one_le_Hh
  have hcm : cpt i ∈ {w : ℂ | |w.re - 10 * i| ≤ 7 / 2 ∧ w.im ∈ Icc (η / 2) (Hh - η / 2)} :=
    ⟨by simp only [cpt, sub_self, abs_zero]; norm_num, by show η / 2 ≤ Hh / 2; linarith, by show Hh / 2 ≤ Hh - η / 2; linarith⟩
  have hcv : Convex ℝ {w : ℂ | |w.re - 10 * i| ≤ 7 / 2 ∧ w.im ∈ Icc (η / 2) (Hh - η / 2)} := by
    have e : {w : ℂ | |w.re - 10 * i| ≤ 7 / 2 ∧ w.im ∈ Icc (η / 2) (Hh - η / 2)} =
        Complex.reLm ⁻¹' Icc (10 * i - 7 / 2) (10 * i + 7 / 2) ∩ Complex.imLm ⁻¹' Icc (η / 2) (Hh - η / 2) := by
      ext w
      refine and_congr_left' ?_
      show |w.re - 10 * i| ≤ 7 / 2 ↔ w.re ∈ Icc _ _
      rw [abs_le]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    rw [e]
    exact ((convex_Icc _ _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)
  have hsub : {w : ℂ | |w.re - 10 * i| ≤ 7 / 2 ∧ w.im ∈ Icc (η / 2) (Hh - η / 2)} ⊆ box (cell i) 0 Hh := fun w hw =>
    ball_cell (by linarith) hw.1 hw.2 (Metric.mem_ball_self (by linarith : 0 < η / 2))
  have hBW : ∀ w, |w.re - 10 * i| ≤ 7 / 2 → w.im ∈ Icc (η / 2) (Hh - η / 2) → F w ∈ pc D (M + J) (F (cpt i)) := fun w h1 h2 => by
    refine (hcv.isPreconnected.image F (H.diff.continuousOn.mono hsub)).subset_connectedComponentIn (mem_image_of_mem F hcm) ?_
      (mem_image_of_mem F ⟨h1, h2⟩)
    rintro _ ⟨v, hv, rfl⟩
    have := (hlog i δ F D H hDH hd v hv.1 hv.2).1
    exact ⟨H.maps (hsub hv), lt_of_lt_of_le this (by linarith)⟩
  have hBV : MapsTo F (Metric.closedBall z (η / 2)) V := fun w hw => hDV (hBW w (hB1 w hw).1 (hB1 w hw).2)
  obtain ⟨hf', hmid'⟩ := hmid D V (pc D (M + J) (F (cpt i))) l (M + J) M J hD hDH hV hVD (by exact_mod_cast hJ0) le_rfl
    (pc_clop hD hDH) hDV e he f hf hfe
  have hbound : ∀ ξ : ℝ, 0 < ξ → g (F z) ^ 2 ≤ c * (K₂ * ‖e‖ ^ 2 / J + ξ) := fun ξ hξ => by
    have h1 := hmid' ξ hξ
    have h2 := H.point hKm hD hDH hV hVD hg hf hfe (by linarith : 0 < η / 2) hB hBV
      (S := ENNReal.ofReal (Real.pi ^ 2 / (κ * δ) ^ 2) *
        ENNReal.ofReal (K₂ * ‖e‖ ^ 2 / J + ξ)) (h1.mono fun n hn => by
        have h3 := H.ball_sqW hDH (hf' n) Metric.isClosed_closedBall.measurableSet hB
          (mul_pos hκ hδ) (l := l) (M := M)
          (fun w hw => (hlog i δ F D H hDH hd w (hB1 w hw).1 (hB1 w hw).2).1)
          fun w hw => (hlog i δ F D H hDH hd w (hB1 w hw).1 (hB1 w hw).2).2
        refine le_trans (le_of_eq ?_) (h3.trans (mul_le_mul_right hn _))
        refine setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun w hw => ?_
        have h4 := (hlog i δ F D H hDH hd w (hB1 w hw).1 (hB1 w hw).2).1
        rw [pull_eq (hB hw)]
        rw [levW, indicator_of_mem (hBW w (hB1 w hw).1 (hB1 w hw).2), levF_eq (hDH (H.maps (hB hw))), lev_one h4.le, one_mul])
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

/-- **The local trace bound, for the pieces of the band.** -/
theorem local_piece (n : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : ∃ R : ℝ, 0 < R ∧
    ∀ (F : ℂ → ℂ) (D V : Set ℂ), Gated (cells n 4) Hh F D → IsOpen D → D ⊆ QuantumZipper.H →
    IsOpen V → V ⊆ D → F '' box (cells n (7 / 2)) 0 Hh ⊆ V →
    (∀ i : Fin n, δ ≤ ‖deriv F (cpt i)‖ / ‖F (cpt i)‖) →
    (∀ i : Fin n, pc D R (F (cpt i)) ⊆ V) →
    ∀ (r : ℕ) (Φ : Fin r → TestOn upperHalfPlaneOpens),
    (∀ i z, Φ i z ≠ 0 → z ∈ F '' box (cells n (31 / 10)) 0 Hh) →
    (∀ i j, zeroGFFTestCov V (Φ i) (Φ j) = if i = j then 1 else 0) →
    ∑ i, (zeroGFFTestCov D (Φ i) (Φ i) - zeroGFFTestCov V (Φ i) (Φ i)) ≤ ε := by
  have hHp := Hh_pos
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
  obtain ⟨R, hR, hin⟩ := inner_piece hη0 hη1 hδ (ε := ε / (2 * (c + 1) * Hh)) (by positivity)
  refine ⟨R, hR, fun F D V H hD hDH hV hVD hFV hd hDV r Φ hs ho => ?_⟩
  have H' : Gated (cells n (7 / 2)) Hh F D := H.mono (isOpen_cells _ _) (cells_mono n (by norm_num))
  have h1 := gate_trace H' hD hDH hθ hV hVD
    ((image_mono (box_mono (ccells_sub n (by norm_num)) 0 Hh)).trans hFV)
    (μ := wt η (ε / (2 * (c + 1) * Hh)) K₁)
    (wt_nonneg (by positivity) hK₁.le) (wt_meas _ _ _) (wt_le hK₁.le)
    (fun e he g hg z hz => ?_)
    (cells_mono n (by norm_num)) hθ1 Φ hs ho
  · refine h1.trans ((mul_le_mul_of_nonneg_left (wt_int hθ (by positivity) hK₁.le hη0.le)
      (by positivity)).trans ?_)
    have h2 : (2 * Real.pi)⁻¹ * (L ^ 2 * (n * (33 / 5) * (Hh * (ε / (2 * (c + 1) * Hh)) + 2 * η * K₁))) =
        c / (c + 1) * (ε / 2) + c * (2 * η * K₁) := by
      rw [hc]
      field_simp
    rw [h2]
    have h3 : c / (c + 1) * (ε / 2) ≤ ε / 2 := by
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [div_le_one (by positivity)]
      linarith
    linarith
  · by_cases hw : z ∈ {z : ℂ | z.im < η ∨ Hh - η < z.im}
    · have h2 := hK _ F D V H' hD hDH hV hVD (mapsTo_iff_image_subset.2 hFV) e he g hg z
        (box_mono (ccells_sub n (by norm_num)) 0 Hh hz) (near_cells hz.1)
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [wt, indicator_of_mem hw]
      have : 0 ≤ ε / (2 * (c + 1) * Hh) := by positivity
      linarith
    · obtain ⟨i, hi⟩ := mem_ccells.1 hz.1
      rw [mem_ofPred_eq, not_or, not_lt, not_lt] at hw
      have h2 := hin i F D V (H.mono isOpen_Ioo (cell_sub i)) hD hDH hV hVD (hd i) (hDV i) e he g hg z
        hi ⟨hw.1, hw.2⟩
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [wt, le_add_iff_nonneg_right]
      exact indicator_nonneg (fun _ _ => hK₁.le) _

end IGBlueprint.Lib.Wid.N11_1FinCov
