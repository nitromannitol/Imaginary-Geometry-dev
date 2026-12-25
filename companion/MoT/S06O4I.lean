import MoT.S06O4H
import MoT.S06O2S
import MoT.S03A1AG

/-!
# 6.O4, part I: size of the kernel and of the potentials in the two frames
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O4

open Anc6 (Frame.ker Frame.win Frame.model FreeEnd rightStrip)
open S03F1 (kerH kerD kerC potT Ker)
open S06O2 (LogB pt2 dep)

/-! ## Two logarithms -/

/-- The argument of the second logarithm of the kernel. -/
def sec : Anc6.Frame → ℂ → ℂ → ℂ
  | .half => fun ζ w => ζ - star w
  | .disk => fun ζ w => 1 - ζ * star w

theorem ker_eq (D : Anc6.Frame) (ζ w : ℂ) : D.ker ζ w = -Real.log ‖ζ - w‖ - Real.log ‖sec D ζ w‖ := by
  cases D <;> rfl

theorem sec_cont (D : Anc6.Frame) : Continuous fun p : ℂ × ℂ => sec D p.1 p.2 := by
  cases D
  · exact continuous_fst.sub (continuous_star.comp continuous_snd)
  · exact continuous_const.sub (continuous_fst.mul (continuous_star.comp continuous_snd))

theorem sec_ne (D : Anc6.Frame) {ζ w : ℂ} (h1 : ζ ∈ points D.win) (h2 : w ∈ points D.win) : sec D ζ w ≠ 0 := by
  cases D
  · intro h
    have h1' := mem_h.1 h1
    have h2' := mem_h.1 h2
    have h3 : (ζ - star w).im = 0 := by rw [show ζ - star w = 0 from h]; rfl
    simp at h3; linarith
  · exact one_sub_ne' h1 h2

/-- On a compact set of points the second argument has a lower and an upper bound. -/
theorem sec_bd (D : Anc6.Frame) {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ points D.win) :
    ∃ e R : ℝ, 0 < e ∧ ∀ w ∈ K, ‖w‖ ≤ R ∧ ∀ ζ ∈ points D.win, e ≤ ‖sec D ζ w‖ ∧ ‖sec D ζ w‖ ≤ ‖ζ‖ + (R + 1) := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have low : ∀ g : ℂ → ℝ, Continuous g → (∀ w ∈ K, 0 < g w) → ∃ e > 0, ∀ w ∈ K, e ≤ g w := fun g hg h0 => by
    by_cases he : K.Nonempty
    · obtain ⟨w₀, h1, h2⟩ := hK.exists_isMinOn he hg.continuousOn
      exact ⟨g w₀, h0 _ h1, fun w hw => h2 hw⟩
    · exact ⟨1, one_pos, fun w hw => absurd ⟨w, hw⟩ he⟩
  cases D
  · obtain ⟨e, he, h1⟩ := low Complex.im Complex.continuous_im fun w hw => mem_h.1 (hs hw)
    refine ⟨e, R, he, fun w hw => ⟨hR w hw, fun ζ hζ => ⟨?_, ?_⟩⟩⟩
    · have h2 := Complex.abs_im_le_norm (ζ - star w)
      have h3 : (ζ - star w).im = ζ.im + w.im := by simp
      have h4 := mem_h.1 hζ
      rw [h3] at h2
      exact (h1 w hw).trans ((by linarith : w.im ≤ ζ.im + w.im).trans ((le_abs_self _).trans h2))
    · have h2 := norm_sub_le ζ (star w)
      rw [norm_star] at h2
      have := hR w hw
      show ‖ζ - star w‖ ≤ _; linarith
  · have hb : ∀ w ∈ points dWin, ‖w‖ < 1 := fun w hw => S03F1.mem_disk.1 hw
    obtain ⟨e, he, h1⟩ := low (fun w => 1 - ‖w‖) (by fun_prop) fun w hw => by have := hb w (hs hw); linarith
    refine ⟨e, R, he, fun w hw => ⟨hR w hw, fun ζ hζ => ?_⟩⟩
    have h2 := hb w (hs hw)
    have h3 := hb ζ hζ
    have h4 : ‖ζ * star w‖ ≤ ‖w‖ := by
      rw [norm_mul, norm_star]; exact mul_le_of_le_one_left (norm_nonneg _) h3.le
    have h5 := norm_sub_norm_le (1 : ℂ) (ζ * star w)
    have h6 := norm_sub_le (1 : ℂ) (ζ * star w)
    rw [norm_one] at h5 h6
    have h7 : ‖ζ * star w‖ ≤ ‖ζ‖ := by
      rw [norm_mul, norm_star]; exact mul_le_of_le_one_right (norm_nonneg _) h2.le
    have h8 := h1 w hw
    have h9 := (norm_nonneg w).trans (hR w hw)
    exact ⟨by show _ ≤ ‖1 - ζ * star w‖; linarith, by show ‖1 - ζ * star w‖ ≤ _; linarith⟩

theorem log_bd {r x t R : ℝ} (hr : 0 < r) (h1 : r ≤ x) (h2 : x ≤ t + R) :
    |Real.log x| ≤ |Real.log r| + Real.log 2 + Real.posLog R + Real.posLog t := by
  have h3 : Real.log x ≤ Real.log 2 + Real.posLog t + Real.posLog R := by
    refine (Real.log_le_log (hr.trans_le h1) h2).trans ((le_max_right _ _).trans Real.posLog_add)
  have h4 := Real.log_le_log hr h1
  have h5 := Real.log_nonneg one_le_two
  have h6 := Real.posLog_nonneg (x := t)
  have h7 := Real.posLog_nonneg (x := R)
  have h8 := neg_abs_le (Real.log r)
  have h9 := abs_nonneg (Real.log r)
  rw [abs_le]; constructor <;> linarith

/-- The kernel at distance `≥ r` grows at most logarithmically, uniformly for the second point in a compact set. -/
theorem ker_bd (D : Anc6.Frame) {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ points D.win) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ K, ∀ ζ ∈ points D.win, r ≤ ‖ζ - w‖ → |D.ker ζ w| ≤ C * (1 + Real.posLog ‖ζ‖) := by
  obtain ⟨e, R, he, h⟩ := sec_bd D hK hs
  set A := |Real.log r| + Real.log 2 + Real.posLog R
  set B := |Real.log e| + Real.log 2 + Real.posLog (R + 1)
  have h5 := Real.log_nonneg one_le_two
  have hA : 0 ≤ A := by have := Real.posLog_nonneg (x := R); positivity
  have hB : 0 ≤ B := by have := Real.posLog_nonneg (x := R + 1); positivity
  refine ⟨A + B + 2, by positivity, fun w hw ζ hζ hd => ?_⟩
  obtain ⟨h1, h2⟩ := h w hw
  obtain ⟨h3, h4⟩ := h2 ζ hζ
  have h6 := log_bd hr hd ((norm_sub_le ζ w).trans (add_le_add le_rfl h1))
  have h7 := log_bd he h3 h4
  have h8 := Real.posLog_nonneg (x := ‖ζ‖)
  rw [ker_eq]
  calc |-Real.log ‖ζ - w‖ - Real.log ‖sec D ζ w‖| ≤ |Real.log ‖ζ - w‖| + |Real.log ‖sec D ζ w‖| := by
        refine (abs_sub _ _).trans ?_; rw [abs_neg]
    _ ≤ (A + Real.posLog ‖ζ‖) + (B + Real.posLog ‖ζ‖) := add_le_add h6 h7
    _ ≤ _ := by nlinarith

/-! ## Potentials -/

section
variable {D : Anc6.Frame}

theorem lp_cont {U : Window} (ρ : Test U) : Continuous fun z => ∫ w, kerC z w * ρ w := by
  have h := ρ.hasCompactSupport.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) ρ.contDiff.continuous
    QuantumZipper.K3.locallyIntegrable_log_norm (μ := volume)
  refine h.neg.congr fun z => ?_
  unfold MeasureTheory.convolution
  rw [Pi.neg_apply, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, kerC]; ring

/-- The logarithmic potential of a test is continuous and grows logarithmically. -/
theorem lp_bd {U : Window} (ρ : Test U) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ, |∫ w, kerC ζ w * ρ w| ≤ C * (1 + Real.posLog ‖ζ‖) := by
  obtain ⟨R, hR0, hR⟩ := S03F1.exists_ball ρ
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn (lp_cont ρ).continuousOn
  set A := |Real.log 1| + Real.log 2 + Real.posLog R
  have hA : 0 ≤ A := by
    have := Real.posLog_nonneg (x := R)
    have := Real.log_nonneg one_le_two
    positivity
  set N := ∫ w, |ρ w|
  have hN : 0 ≤ N := integral_nonneg fun _ => abs_nonneg _
  refine ⟨|M| + (A + 1) * N, by positivity, fun ζ => ?_⟩
  have h8 := Real.posLog_nonneg (x := ‖ζ‖)
  by_cases hζ : ‖ζ‖ ≤ R + 1
  · have h1 := hM ζ (by simpa using hζ)
    rw [Real.norm_eq_abs] at h1
    have h2 : 0 ≤ (A + 1) * N := by positivity
    calc _ ≤ |M| := h1.trans (le_abs_self _)
      _ ≤ (|M| + (A + 1) * N) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have h1 : |∫ w, kerC ζ w * ρ w| ≤ (A + Real.posLog ‖ζ‖) * N := by
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((test_int ρ).abs.const_mul _) (Eventually.of_forall fun w => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hw : ρ w = 0
      · simp [hw]
      · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have h2 : ‖w‖ ≤ R := by by_contra h; exact hw (hR w (not_le.1 h))
        have h3 : (1 : ℝ) ≤ ‖ζ - w‖ := by have := norm_sub_norm_le ζ w; linarith [not_le.1 hζ]
        have := log_bd one_pos h3 ((norm_sub_le ζ w).trans (add_le_add le_rfl h2))
        rw [show kerC ζ w = -Real.log ‖ζ - w‖ from rfl, abs_neg]; exact this
    refine h1.trans ?_
    have : 0 ≤ |M| * (1 + Real.posLog ‖ζ‖) := by positivity
    nlinarith [mul_nonneg hA (mul_nonneg h8 hN), mul_nonneg hA hN, mul_nonneg hN h8]

theorem sec_test (ρ : Test D.win) {ζ : ℂ} (hζ : ζ ∈ points D.win) : Integrable fun w => Real.log ‖sec D ζ w‖ * ρ w := by
  have hc : ContinuousOn (fun w => Real.log ‖sec D ζ w‖ * ρ w) (tsupport (ρ : ℂ → ℝ)) :=
    (ContinuousOn.log ((sec_cont D).comp (continuous_const.prodMk continuous_id)).norm.continuousOn fun w hw =>
      norm_ne_zero_iff.2 (sec_ne D hζ (ρ.tsupport_subset hw))).mul ρ.contDiff.continuous.continuousOn
  exact (integrableOn_iff_integrable_of_support_subset fun w hw =>
    subset_tsupport _ (right_ne_zero_of_mul (a := Real.log ‖sec D ζ w‖) hw)).1
    (hc.integrableOn_compact ρ.hasCompactSupport.isCompact)

theorem potT_eq (ρ : Test D.win) {ζ : ℂ} (hζ : ζ ∈ points D.win) :
    potT D.ker ρ ζ = (∫ w, kerC ζ w * ρ w) - ∫ w, Real.log ‖sec D ζ w‖ * ρ w := by
  have hj : Integrable fun w => kerC ζ w * ρ w := by
    refine (S03A1A.integrable_kerC_one ρ.contDiff.continuous ρ.hasCompactSupport ζ).congr (Eventually.of_forall fun w => ?_)
    simp only; rw [S03F1.kerC_symm]
  unfold potT
  rw [← integral_sub hj (sec_test ρ hζ)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [ker_eq, kerC]; ring

theorem pot_c (ρ : Test D.win) : ContinuousOn (potT D.ker ρ) (points D.win) := by
  have h2 : ContinuousOn (fun z => ∫ w, Real.log ‖sec D z w‖ * ρ w) (points D.win) := by
    refine continuousOn_integral_of_compact_support ρ.hasCompactSupport.isCompact ?_ fun z w _ hw => by
      rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
    rintro ⟨z, w⟩ ⟨hz, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hw : w ∈ tsupport (ρ : ℂ → ℝ)
    · exact ((sec_cont D).norm.continuousAt.log (norm_ne_zero_iff.2 (sec_ne D hz (ρ.tsupport_subset hw)))).mul
        (ρ.contDiff.continuous.comp continuous_snd).continuousAt
    · have h3 : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, w), Real.log ‖sec D p.1 p.2‖ * ρ p.2 = 0 := by
        have : ∀ᶠ w' in 𝓝 w, w' ∉ tsupport (ρ : ℂ → ℝ) := (isClosed_tsupport _).isOpen_compl.mem_nhds hw
        filter_upwards [(continuous_snd.tendsto (z, w)).eventually this] with p hp
        rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
      exact (continuousAt_const (y := (0 : ℝ))).congr (h3.mono fun p hp => hp.symm)
  exact ((lp_cont ρ).continuousOn.sub h2).congr fun z hz => potT_eq ρ hz

theorem pot_b (ρ : Test D.win) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ points D.win, |potT D.ker ρ ζ| ≤ C * (1 + Real.posLog ‖ζ‖) := by
  obtain ⟨C, hC, h1⟩ := lp_bd ρ
  obtain ⟨e, R, he, h⟩ := sec_bd D ρ.hasCompactSupport.isCompact ρ.tsupport_subset
  set B := |Real.log e| + Real.log 2 + Real.posLog (R + 1)
  have hB : 0 ≤ B := by
    have := Real.posLog_nonneg (x := R + 1)
    have := Real.log_nonneg one_le_two
    positivity
  set N := ∫ w, |ρ w|
  have hN : 0 ≤ N := integral_nonneg fun _ => abs_nonneg _
  refine ⟨C + (B + 1) * N, by positivity, fun ζ hζ => ?_⟩
  have h8 := Real.posLog_nonneg (x := ‖ζ‖)
  have h2 : |∫ w, Real.log ‖sec D ζ w‖ * ρ w| ≤ (B + Real.posLog ‖ζ‖) * N := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((test_int ρ).abs.const_mul _) (Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hw : ρ w = 0
    · simp [hw]
    · obtain ⟨h3, h4⟩ := (h w (subset_tsupport _ hw)).2 ζ hζ
      exact mul_le_mul_of_nonneg_right (log_bd he h3 h4) (abs_nonneg _)
  rw [potT_eq ρ hζ]
  refine (abs_sub _ _).trans ((add_le_add (h1 ζ) h2).trans ?_)
  nlinarith [mul_nonneg hB (mul_nonneg h8 hN), mul_nonneg hB hN, mul_nonneg hN h8]

/-! ## In the strip -/

variable {F : ℂ → ℂ}

theorem comp_ne (h : Conf F quantumStrip D.win) : F '' stripArea ≠ univ := fun e => by
  have h1 : ∀ ζ : ℂ, ζ ∈ points D.win := fun ζ => by
    obtain ⟨z, hz, rfl⟩ : ζ ∈ F '' stripArea := e ▸ mem_univ ζ
    exact h.maps (S06O2.mem_strip.2 hz)
  cases D
  · have := mem_h.1 (h1 0); simp at this
  · have := S03F1.mem_disk.1 (h1 1); simp at this

theorem grow (h : Conf F quantumStrip D.win) : ∃ k : ℝ, 0 ≤ k ∧ ∀ t, ∀ y ∈ Ioo 0 π,
    1 + Real.posLog ‖F (pt2 t y)‖ ≤ k * (1 + |t| + |Real.log (dep y)|) := by
  have hd : DifferentiableOn ℂ F stripArea := by have := h.diff; rwa [S06O2.points_strip] at this
  have hi : InjOn F stripArea := by have := h.inj; rwa [S06O2.points_strip] at this
  obtain ⟨k, hD⟩ := S06O1.distortion_strip hd hi (comp_ne h)
  have hk := hD.one_le
  refine ⟨k + 1, by linarith, fun t y hy => ?_⟩
  have h2 : Real.posLog ‖F (pt2 t y)‖ ≤ k * (1 + |t| + |Real.log (dep y)|) := hD.log_norm _ (S06O2.pt2_strip hy)
  have := abs_nonneg t
  have := abs_nonneg (Real.log (dep y))
  linarith

/-- A function on `D` with logarithmic growth, read in the strip. -/
theorem logB_of (h : Conf F quantumStrip D.win) {g : ℂ → ℝ} (hg : ContinuousOn g (points D.win)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ ζ ∈ points D.win, |g ζ| ≤ C * (1 + Real.posLog ‖ζ‖)) : LogB fun z => g (F z) := by
  obtain ⟨k, hk, h1⟩ := grow h
  refine ⟨hg.comp h.diff.continuousOn h.maps, C * k, by positivity, fun t y hy => ?_⟩
  refine (hb _ (h.maps (S06O2.pt2_mem hy))).trans ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h1 t y hy) hC

/-- The potential of a test on `D`, read in the strip. -/
theorem logB_pot (h : Conf F quantumStrip D.win) (ρ : Test D.win) : LogB fun z => potT D.ker ρ (F z) := by
  obtain ⟨C, hC, hb⟩ := pot_b ρ
  exact logB_of h (pot_c ρ) hC hb

end

end MoT.S06O4
