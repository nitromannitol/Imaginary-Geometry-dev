import IGBlueprint.Lib.N20_0WindowShift
import IGBlueprint.Lib.N20_0ExteriorLimit
import IGBlueprint.Lib.RadCoverE

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_0

open RadSew SW WinDet

/-- A chordal trace representation of a small radial window. -/
def TracedShortWindow (W : Angle) (T : ℝ) : Prop :=
  ∃ θ A C u : ℝ → ℝ, IsWindow (shiftW W 0) T θ A C u ∧
    chordDriver A C θ (shiftW W 0) u T 0 = 0 ∧
      ∃ η : ℝ → ℂ, IsLoewnerTraceLT (chordDriver A C θ (shiftW W 0) u T) (u T) η

/-- Every small rational window with a separated pole carries actual chordal
trace data. Which of the rational poles is selected may depend on the sample. -/
theorem exists_traced_short_window {W : Angle} {V : ℝ} {T : ℚ}
    (hT : 0 < T) (hTπ : (T : ℝ) ≤ π / 16) (hW : Continuous W)
    (hcl : ∀ r ∈ Icc (0 : ℝ) T, |W r.toNNReal - W 0| < π / 8)
    (htr : ∀ x : ℚ, AvoidsMod x V → WinTracedE W 0 T x) :
    TracedShortWindow W T := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hW' : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)) :=
    (continuous_toNNReal_comp hW).continuousOn
  obtain ⟨x, hx1, hx2, hxv⟩ := exists_rat_avoids
    (show W 0 - π - π / 8 < W 0 - π + π / 8 by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) V
  have hx : |(x : ℝ) - (W 0 - π)| < π / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hk : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨θ, hθ0, hθd⟩ := pole_exists hT0.le hW' hk (x : ℝ)
  have hθb : ∀ r ∈ Icc (0 : ℝ) T, |θ r - x| ≤ π / 8 := by
    intro r hr
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := θ) hθd
      (fun y _ => by rw [Real.norm_eq_abs]; exact (clampF_abs_le _ hk y (θ y)).trans (by norm_num : (1 : ℝ) / (1 / 2) ≤ 2)) r hr
    rw [Real.norm_eq_abs, hθ0, sub_zero] at this
    linarith [hr.2]
  have hsepk : ∀ r ∈ Icc (0 : ℝ) T, 1 / 2 ≤ Real.sin ((W r.toNNReal - θ r) / 2) := by
    intro r hr
    apply sin_ge_half
    have h1 := hcl r hr
    have h2 := hθb r hr
    have he : W r.toNNReal - θ r - π = (W r.toNNReal - W 0) + ((W 0 - π) - x) + (x - θ r) := by ring
    rw [he]
    calc
      _ ≤ |W r.toNNReal - W 0| + |(W 0 - π) - x| + |(x : ℝ) - θ r| := abs_add_three _ _ _
      _ < π / 8 + π / 8 + π / 8 := by
        rw [abs_sub_comm ((W 0 - π)) x, abs_sub_comm (x : ℝ) (θ r)]
        linarith
      _ = 3 * π / 8 := by ring
  have hpole := pole_of_clamp (W := W) hθd hsepk
  have hsep : ∀ r ∈ Icc (0 : ℝ) T, Real.sin ((θ r - W r.toNNReal) / 2) ≠ 0 := by
    intro r hr
    rw [show (θ r - W r.toNNReal) / 2 = -((W r.toNNReal - θ r) / 2) by ring, Real.sin_neg]
    have := hsepk r hr
    intro h; linarith
  have hzero : shiftW W 0 = W := shiftW_zero hW
  obtain ⟨A, C, u, hwin, hc0, η, hη, -⟩ := htr x hxv θ hθ0 (by rwa [hzero]) (by rwa [hzero])
  exact ⟨θ, A, C, u, hwin, hc0, η, hη⟩

/-- Piecewise generation on equal-length intervals sews to generation of the
entire finite radial window. -/
theorem sew_uniform_windows {W : Angle} (hW : Continuous W) {d t : ℝ≥0} (hd : 0 < d)
    (hstep : ∀ n : ℕ, (n : ℝ≥0) * d ≤ t + d →
      (∀ r : ℝ≥0, r ≤ d → diskGenerated (shiftW W (n * d)) r) ∧
      ContinuousOn (radialTip (shiftW W (n * d))) (Icc 0 d)) :
    diskGenerated W t ∧ ContinuousOn (radialTip W) (Icc 0 t) := by
  have hkey : ∀ n : ℕ, (n : ℝ≥0) * d ≤ t + d →
      (∀ r : ℝ≥0, r ≤ (n : ℝ≥0) * d → diskGenerated W r) ∧
      ContinuousOn (radialTip W) (Icc 0 ((n : ℝ≥0) * d)) := by
    intro n
    induction n with
    | zero =>
      intro _
      have h0 := hstep 0 (by simp)
      simp only [Nat.cast_zero, zero_mul, shiftW_zero hW] at h0 ⊢
      exact ⟨fun r hr => h0.1 r (hr.trans hd.le), h0.2.mono (Icc_subset_Icc_right hd.le)⟩
    | succ n ih =>
      intro hn
      have hle : (n : ℝ≥0) * d ≤ ((n + 1 : ℕ) : ℝ≥0) * d := by push_cast; gcongr; simp
      obtain ⟨ha, hca⟩ := ih (hle.trans hn)
      obtain ⟨hb, hcb⟩ := hstep n (hle.trans hn)
      let a := (n : ℝ≥0) * d
      have he : ((n + 1 : ℕ) : ℝ≥0) * d = a + d := by simp [a, add_mul]
      rw [he]
      refine ⟨fun r hr => ?_, continuousOn_tip_add hW (ha a le_rfl) hb hca hcb⟩
      by_cases hr' : r ≤ a
      · exact ha r hr'
      · have har : a ≤ r := (not_le.1 hr').le
        have hrd : r - a ≤ d := tsub_le_iff_right.2 (by simpa only [add_comm d a] using hr)
        have hgen := diskGenerated_add hW (ha a le_rfl) (fun v hv => hb v (hv.trans hrd))
        rwa [add_tsub_cancel_of_le har] at hgen
  let n : ℕ := ⌈(t : ℝ) / (d : ℝ)⌉₊
  have hn₀ : t ≤ (n : ℝ≥0) * d := by
    apply NNReal.coe_le_coe.1
    rw [NNReal.coe_mul, NNReal.coe_natCast, ← div_le_iff₀ (NNReal.coe_pos.2 hd)]
    exact Nat.le_ceil _
  have hn₁ : (n : ℝ≥0) * d ≤ t + d := by
    apply NNReal.coe_le_coe.1
    rw [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add]
    have h := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) / (d : ℝ) by positivity)
    have h' := (mul_lt_mul_of_pos_right h (NNReal.coe_pos.2 hd)).le
    rw [add_mul, div_mul_cancel₀ _ (NNReal.coe_ne_zero.2 hd.ne'), one_mul] at h'
    exact h'
  obtain ⟨hg, hc⟩ := hkey n hn₁
  exact ⟨hg t hn₀, hc.mono (Icc_subset_Icc_right hn₀)⟩

/-- Traced windows at all rational absolute cuts suffice for generated radial
windows at every real cut. A small overlap allows the finite chordal trace to
be restarted strictly inside one of the rational windows. -/
theorem exteriorGenerated_of_rational_short_windows {U : ℝ → ℝ} (hU : Continuous U)
    (htr : ∀ s T : ℚ, 0 < T → (T : ℝ) ≤ π / 16 →
      (∀ r ∈ Icc (0 : ℝ) T, |exteriorDriver U s r.toNNReal - exteriorDriver U s 0| < π / 8) →
      TracedShortWindow (exteriorDriver U s) T) : exteriorGenerated U := by
  intro s
  have hfin (t : ℝ≥0) : diskGenerated (exteriorDriver U s) t ∧
      ContinuousOn (radialTip (exteriorDriver U s)) (Icc 0 t) := by
    have hu := (isCompact_Icc (a := s - 1) (b := s + t + 2)).uniformContinuousOn_of_continuous hU.continuousOn
    obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 hu (π / 8) (by positivity)
    obtain ⟨T, hT₀, hT₁⟩ := exists_rat_btwn (show (0 : ℝ) < min δ (min 1 (π / 16)) by positivity)
    have hT : 0 < T := by exact_mod_cast hT₀
    have hTδ : (T : ℝ) < δ := hT₁.trans_le (min_le_left _ _)
    have hTπ : (T : ℝ) ≤ π / 16 := hT₁.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hT1 : (T : ℝ) < 1 := hT₁.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    let d := ((T : ℝ) / 2).toNNReal
    have hdc : (d : ℝ) = (T : ℝ) / 2 := Real.coe_toNNReal _ (by linarith)
    have hd : 0 < d := NNReal.coe_pos.1 (by rw [hdc]; positivity)
    apply sew_uniform_windows (continuous_exteriorDriver hU s) hd (t := t)
    intro n hn
    let b := s + (n : ℝ) * (d : ℝ)
    obtain ⟨p, hp₁, hp₂⟩ := exists_rat_btwn (show b - (T : ℝ) / 4 < b by linarith)
    have hbp : (p : ℝ) < b := hp₂
    have hpn : s - 1 ≤ (p : ℝ) := by
      dsimp [b] at hp₁
      linarith [show 0 ≤ (n : ℝ) * (d : ℝ) by positivity]
    have hpt : (p : ℝ) + T ≤ s + (t : ℝ) + 2 := by
      have hn' : (n : ℝ) * (d : ℝ) ≤ (t : ℝ) + d := by exact_mod_cast hn
      dsimp [b] at hp₂
      linarith [hdc]
    let W := exteriorDriver U p
    have hcl : ∀ r ∈ Icc (0 : ℝ) T, |W r.toNNReal - W 0| < π / 8 := by
      intro r hr
      have hP : (p : ℝ) ∈ Icc (s - 1) (s + t + 2) := ⟨hpn, by linarith⟩
      have hPr : (p : ℝ) + r ∈ Icc (s - 1) (s + t + 2) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have h := hδc _ hPr _ hP (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hr.1]; linarith [hr.2])
      rw [Real.dist_eq] at h
      simpa only [W, exteriorDriver, Real.coe_toNNReal _ hr.1, NNReal.coe_zero, add_zero,
        neg_sub_neg, abs_sub_comm] using h
    obtain ⟨θ, A, C, u, hwindow, hc0, η, hη⟩ := htr p T hT hTπ hcl
    let a := (b - (p : ℝ)).toNNReal
    have hac : (a : ℝ) = b - p := Real.coe_toNNReal _ (sub_nonneg.2 hp₂.le)
    have ha : (a : ℝ) + (d : ℝ) < T := by rw [hac, hdc]; linarith
    obtain ⟨hg, hc⟩ := traced_window_shift (t := a) hwindow (NNReal.coe_pos.2 hd) ha hc0 hη
    have he : shiftW W (0 + a) = shiftW (exteriorDriver U s) ((n : ℝ≥0) * d) := by
      funext v
      change -U ((p : ℝ) + (↑(0 + a + v) : ℝ)) = -U (s + (↑((n : ℝ≥0) * d + v) : ℝ))
      simp only [zero_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, hac]
      congr 2
      dsimp [b]
      ring
    rw [he] at hg hc
    exact ⟨fun r hr => hg r (NNReal.coe_le_coe.2 hr), hc.mono fun r hr => NNReal.coe_le_coe.2 hr.2⟩
  refine ⟨?_, fun t => (hfin t).1⟩
  rw [continuous_iff_continuousAt]
  intro t
  have h := (hfin (t + 1)).2
  exact h.continuousAt (mem_of_superset (Iio_mem_nhds (lt_add_one t)) fun r hr => ⟨bot_le, hr.le⟩)

end IGBlueprint.Lib.N20_0
