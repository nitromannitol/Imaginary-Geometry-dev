import IGBlueprint.Lib.N62_8FinBkStage
import IGBlueprint.Lib.N5_4Transfer
import IGBlueprint.Lib.N37_4FinTipJnt
import InteractingSLE.Spec.ZhanGT4.D9Upper

/-!
# Node 37.4: unzipping a short piece of a chord

When the piece of the chord until the time `t` stays in a small disc and leaves the line at once, the unzipping map is near the identity
(`unzip_near`), its values are off the piece, and its boundary values are real or on the piece (`unzip_bdry`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open QuantumZipper (fwdHull)
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib

variable {q : ℝ} {a : Stage} {t : ℝ≥0} {ε : ℝ}

theorem Rgl.w_cont (h : Rgl q a) : Continuous a.W := h.1.reg.fr.1

theorem Rgl.w_zero (h : Rgl q a) : a.W 0 = 0 := h.1.reg.zero

theorem Rgl.gen (h : Rgl q a) : a.generated := h.1.reg.gen

/-- The driver and the time of a small piece. -/
theorem small_drive (h : Rgl q a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) (hε : 0 < ε) (hup : ∀ s ∈ Ioc 0 t, 0 < (a.η s).im)
    (hη : ∀ s ∈ Ioc 0 t, ‖a.η s‖ ≤ ε) : (∀ r ≤ t, |a.W r| ≤ 7 * ε) ∧ Real.sqrt t ≤ ε := by
  have hW : Continuous a.toDrive.realDriver := h.w_cont.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by unfold Drive.realDriver; rw [Real.toNNReal_zero]; exact h.w_zero
  have hK : fwdHull a.toDrive.realDriver t ⊆ closedBall ((0 : ℝ) : ℂ) ε := by
    rw [N62_8Fin.hull_slit h.1.reg ht0 ht.le hup]
    rintro _ ⟨s, hs, rfl⟩
    rw [Complex.ofReal_zero, mem_closedBall_zero_iff]
    exact hη _ (N62_8Fin.arc_time ht0 hs)
  refine ⟨fun r hr => ?_, ?_⟩
  · have h1 := InteractingSLE.ZhanGT4.abs_driver_sub_le hW t.coe_nonneg hε hK (by rw [hW0]; simpa using hε.le)
      (s := (r : ℝ)) ⟨r.coe_nonneg, NNReal.coe_le_coe.2 hr⟩
    rw [sub_zero] at h1
    unfold Drive.realDriver at h1
    rwa [Real.toNNReal_coe] at h1
  · have h1 := InteractingSLE.HPHull.hcap_le_rad_sq ⟨_, InteractingSLE.isHPHull_fwdHull hW t.coe_nonneg⟩ hK
    rw [InteractingSLE.hcap_fwdHull hW hW0 t.coe_nonneg] at h1
    rw [Real.sqrt_le_left hε.le]
    linarith [t.coe_nonneg]

/-- **Unzipping a small piece.** -/
theorem unzip_near (h : Rgl q a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) (hε : 0 < ε) (hup : ∀ s ∈ Ioc 0 t, 0 < (a.η s).im)
    (hη : ∀ s ∈ Ioc 0 t, ‖a.η s‖ ≤ ε) {z : ℂ} (hz : z ∈ H) :
    ‖a.unzip t z - z‖ ≤ 176 * ε ∧ a.unzip t z ∈ H ∧ ∀ s ∈ Ioc 0 t, a.unzip t z ≠ a.η s := by
  obtain ⟨h1, h2⟩ := small_drive h ht0 ht hε hup hη
  have hW : Continuous a.toDrive.realDriver := h.w_cont.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by unfold Drive.realDriver; rw [Real.toNNReal_zero]; exact h.w_zero
  have h3 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 t.coe_nonneg hz
  have h4 := N5_4.norm_unzip_sub_le h.w_cont h.w_zero h1 hz
  refine ⟨by linarith, h3.1, fun s hs he => h3.2 ?_⟩
  rw [N62_8Fin.hull_slit h.1.reg ht0 ht.le hup]
  have ht' : (0 : ℝ) < t := ht0
  refine ⟨s / t, ⟨div_pos hs.1 ht', (div_le_one ht').2 (NNReal.coe_le_coe.2 hs.2)⟩, ?_⟩
  unfold N62_8Fin.arcOf
  rw [mul_div_cancel₀ _ ht'.ne', Real.toNNReal_coe]
  exact he.symm

/-- **The boundary values.** -/
theorem unzip_bdry (h : Rgl q a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) (hε : 0 < ε) (hup : ∀ s ∈ Ioc 0 t, 0 < (a.η s).im)
    (hη : ∀ s ∈ Ioc 0 t, ‖a.η s‖ ≤ ε) (x : ℝ) :
    ∃ p : ℂ, Tendsto (a.unzip t) (𝓝[H] (x : ℂ)) (𝓝 p) ∧ ‖p - x‖ ≤ 176 * ε ∧ (p.im = 0 ∨ ∃ s ∈ Ioc 0 t, p = a.η s) := by
  obtain ⟨h1, h2⟩ := small_drive h ht0 ht hε hup hη
  have hx : (x : ℂ) ∈ QuantumZipper.Hbar := by simp [QuantumZipper.Hbar]
  refine ⟨extendFrom QuantumZipper.H (a.unzip t) x, tendsto_extendFrom (N5_4.hasBdryLimits_unzip h.gen h.w_cont h.w_zero ht x hx), ?_, ?_⟩
  · have := N5_4.norm_Fb_sub_le h.gen h.w_cont h.w_zero ht h1 hx
    linarith
  · rcases N5_4.Fb_real h.gen h.w_cont h.w_zero ht x with ⟨s, hs, hse⟩ | h3
    · rcases (zero_le (a := s)).eq_or_lt with h4 | h4
      · left
        rw [hse, ← h4, h.gen.1.1]; simp
      · exact Or.inr ⟨s, ⟨h4, hs⟩, hse⟩
    · exact Or.inl h3

/-- The root is sent to the tip. -/
theorem unzip_tip (h : Rgl q a) (ht : (t : ℝ≥0∞) < a.life) : Tendsto (a.unzip t) (𝓝[H] (0 : ℂ)) (𝓝 (a.η t)) :=
  (InteractingSLE.Sec7.IsGeneratingTrace.isGeneratingTraceIcc h.gen.1 h.w_cont.continuousOn h.w_zero ht).2.2

end IGBlueprint.Lib.N37_4Fin
