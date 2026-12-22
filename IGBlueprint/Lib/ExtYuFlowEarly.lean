import IGBlueprint.Lib.ExtYuFlowEv
import IGBlueprint.Lib.ExtYuFlowInc

/-! # The flow at small times, and the side derivative of a very close point at late times -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (drive)
open QuantumZipper.RS (CPath canonBM)

namespace IGBlueprint.Lib.ExtYuFlow

open IGBlueprint.Lib.ExtYuOne
open IGBlueprint.Lib.ExtZhan (UP)

variable {κ : ℝ} {μ : Measure CPath}

/-- At small times nothing has moved much, whatever the force is, as long as it is at most `C / U`. -/
theorem early (hκ : 0 < κ) (hκ4 : κ < 4) (hμ : IsBrownianReal canonBM μ) (C : ℝ) (hC : 0 ≤ C) {η : ℝ}
    (hη : 0 < η) :
    ∃ (E : Set CPath) (t : ℝ), MeasurableSet E ∧ μ.real Eᶜ ≤ η ∧ 0 < t ∧
      ∀ c ∈ E, ∀ (f W U : ℝ → ℝ), Pushed (drive κ canonBM c) f W → Tk W 0 U → (∀ s, 0 < s → f s ≤ C / U s) →
        ∀ s, 0 ≤ s → s ≤ t → U s ≤ η ∧ ∀ (x : ℝ) (Y : ℝ → ℝ), 0 ≤ x → Tk W x Y → |Y s - x| ≤ η := by
  have hC3 : 0 < 3 + C := by linarith
  obtain ⟨E, t, h1, h2, h3, h4⟩ := ev_early hκ hκ4 hμ (div_pos hη hC3) hη
  refine ⟨E, t, h1, h2, h3, fun c hc f W U hW hU hf s hs hst => ?_⟩
  obtain ⟨hZ, hb⟩ := h4 c hc
  obtain ⟨b1, b2⟩ := hb s ⟨hs, hst⟩
  set Z := UP κ 0 c
  have i0 := hZ.int s hs
  have hinv : ∀ {x : ℝ} {Y : ℝ → ℝ}, 0 ≤ x → Tk W x Y → ∀ r, 0 < r → 1 / Y r ≤ 1 / Z r := fun hx hY r hr =>
    one_div_le_one_div_of_le (hZ.pos r hr) (mono hW hx hZ hY hr.le)
  have hfl : ∫ r in (0 : ℝ)..s, f r ≤ C * ∫ r in (0 : ℝ)..s, 1 / Z r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hs (hW.int s hs) (i0.const_mul C) fun r hr => ?_
    refine (hf r hr.1).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (hinv le_rfl hU r hr.1) hC
  have hf0 : 0 ≤ ∫ r in (0 : ℝ)..s, f r := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hs ?_
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => hW.nn r hr.1)
  have key : ∀ (x : ℝ) (Y : ℝ → ℝ), 0 ≤ x → Tk W x Y → |Y s - x| ≤ η := by
    intro x Y hx hY
    have g1 : ∫ r in (0 : ℝ)..s, 1 / Y r ≤ ∫ r in (0 : ℝ)..s, 1 / Z r :=
      intervalIntegral.integral_mono_on_of_le_Ioo hs (hY.int s hs) i0 fun r hr => hinv hx hY r hr.1
    have g0 : 0 ≤ ∫ r in (0 : ℝ)..s, 1 / Y r := intervalIntegral.integral_nonneg hs fun r hr =>
      one_div_nonneg.2 (Tk.nonneg hY hx hr.1)
    have e1 := hY.eq s hs
    have e2 := hW.eq s hs
    have e3 : η = (3 + C) * (η / (3 + C)) := by field_simp
    have g2 := mul_le_mul_of_nonneg_left b2 hC
    have b3 := abs_le.1 b1
    have ha := (div_pos hη hC3).le
    have := mul_nonneg hC ha
    refine abs_le.2 ⟨?_, ?_⟩ <;> rw [e3] <;> linarith
  refine ⟨?_, key⟩
  have := key 0 U le_rfl hU
  rw [sub_zero] at this
  exact (le_abs_self _).trans this

/-- After a fixed positive time the side derivative at a very close point does not change any more. -/
theorem late (hκ : 0 < κ) (hκ4 : κ < 4) (hμ : IsBrownianReal canonBM μ) {t : ℝ} (ht : 0 < t) {η : ℝ}
    (hη : 0 < η) :
    ∃ (E : Set CPath) (δ : ℝ), MeasurableSet E ∧ μ.real Eᶜ ≤ η ∧ 0 < δ ∧
      ∀ c ∈ E, ∀ (f W U Y : ℝ → ℝ) (ε : ℝ), Pushed (drive κ canonBM c) f W → Tk W 0 U → 0 < ε → ε ≤ δ →
        Tk W ε Y → ∀ s, t ≤ s → |dq U Y s - dq U Y t| ≤ η := by
  obtain ⟨p, hp, hp1, hpκ⟩ := exists_exp hκ hκ4
  obtain ⟨E, M, h1, h2, hM, h4⟩ := ev_tail hκ hκ4 hμ hp hpκ ht hη
  have hq : 0 < η / (2 * (M + 1)) := by positivity
  refine ⟨E, (η / (2 * (M + 1))) ^ (1 / p), h1, h2, Real.rpow_pos_of_pos hq _,
    fun c hc f W U Y ε hW hU hε hεδ hY s hs => ?_⟩
  obtain ⟨hZ, hb⟩ := h4 c hc
  refine (dq_inc hZ (fun t ht => mono hW le_rfl hZ hU ht) hU hY hε hεδ hp.le hp1 ht hs (hb s hs)).trans ?_
  rw [← Real.rpow_mul hq.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [show 2 * (η / (2 * (M + 1))) * M = η * (M / (M + 1)) by field_simp]
  exact mul_le_of_le_one_right hη.le ((div_le_one (by linarith)).2 (by linarith))

end IGBlueprint.Lib.ExtYuFlow
