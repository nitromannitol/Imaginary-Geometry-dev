import IGBlueprint.Lib.N29_4FinEdge

/-! # Node 29.4: deterministic estimates for images of the real flow -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
local notation "QH" => QuantumZipper.H

variable {u : ℝ → ℝ} {x a b η c : ℝ}

/-- Images increase at least by the integral of the reciprocal gap. -/
theorem img_ge (hu : Continuous u) (ha : 0 ≤ a) (hab : a ≤ b) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ r ∈ Icc a b, rightImg u x r - u r ≤ K) :
    2 * (b - a) ≤ K * (rightImg u x b - rightImg u x a) := by
  have hF := isForcePath_rightImg hu x
  have hb : 0 ≤ b := ha.trans hab
  have h1 := hF.intervalIntegrable_gap ha hab
  have h2 := hF.integral_gap_mem_uIcc ha hab
  have hmono := rightImg_mono_time hu x ha hab
  simp only [Real.coe_toNNReal _ hb, Real.coe_toNNReal _ ha] at h2
  rw [uIcc_of_le (by linarith)] at h2
  have key : ∀ ε : ℝ, 0 < ε → 2 * (b - a) ≤ (K + ε) * (rightImg u x b - rightImg u x a) := by
    intro ε hε
    have hKε : 0 < K + ε := by linarith
    have h3 : ∫ _s in a..b, 2 / (K + ε) ≤
        ∫ s in a..b, 2 / (rightImg u x (s.toNNReal : ℝ) - u (s.toNNReal : ℝ)) := by
      refine intervalIntegral.integral_mono_ae_restrict hab (by simp) h1 ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hF.2.2.2] with s hs hsI
      have hs0 : 0 ≤ s := ha.trans hsI.1
      simp only [mem_ofPred_eq, not_and, Real.coe_toNNReal _ hs0] at hs ⊢
      have h4 := le_rightImg hu x hs0
      have h5 : 0 < rightImg u x s - u s := lt_of_le_of_ne (by linarith) fun h' => hs hs0 (by linarith)
      exact div_le_div_of_nonneg_left (by norm_num) h5 (by linarith [h s hsI])
    rw [intervalIntegral.integral_const, smul_eq_mul] at h3
    have h6 := h3.trans h2.2
    rw [mul_div_assoc', div_le_iff₀ hKε] at h6
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set D := rightImg u x b - rightImg u x a with hD
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have h7 := key (δ / (D + 1)) (by positivity)
  have h8 : δ / (D + 1) * D ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- Mean value theorem away from collisions. -/
theorem img_mvt (hu : Continuous u) (ha : 0 ≤ a) (hab : a < b)
    (h : ∀ r ∈ Icc a b, 0 < rightImg u x r - u r) :
    ∃ r ∈ Icc a b, (rightImg u x r - u r) * (rightImg u x b - rightImg u x a) = 2 * (b - a) := by
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope (rightImg u x) (fun r => 2 / (rightImg u x r - u r))
    hab ((continuousOn_rightImg hu x).mono fun r hr => ha.trans hr.1) fun r hr =>
      hasDerivAt_rightImg hu (ha.trans_lt hr.1) (by
        have := h r (Ioo_subset_Icc_self hr); intro h'; linarith)
  refine ⟨r, Ioo_subset_Icc_self hr, ?_⟩
  have h1 := h r (Ioo_subset_Icc_self hr)
  have h2 : 0 < b - a := by linarith
  rw [div_eq_div_iff h1.ne' h2.ne'] at he
  linarith

/-- One cell of the capacity identity `(V - W) dV = 2 dt`. -/
theorem rcell (hu : Continuous u) (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ r ∈ Icc a b, |(rightImg u x r - u r) - (rightImg u x b - u b)| ≤ η) :
    |(rightImg u x b - u b) * (rightImg u x b - rightImg u x a) - 2 * (b - a)| ≤
      η * (rightImg u x b - rightImg u x a) := by
  have hmono := rightImg_mono_time hu x ha hab
  have hb : 0 ≤ b := ha.trans hab
  set γ := rightImg u x b - u b with hγ
  have hγ0 : 0 ≤ γ := by rw [hγ]; linarith [le_rightImg hu x hb]
  set D := rightImg u x b - rightImg u x a with hD
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (h b ⟨hab, le_rfl⟩)
  rcases le_or_gt γ η with hle | hlt
  · have h1 := img_ge (x := x) hu ha hab (K := γ + η) (by linarith) fun r hr => by
      have := (abs_le.1 (h r hr)).2; linarith
    rw [abs_le]
    constructor
    · nlinarith
    · have : γ * D ≤ η * D := mul_le_mul_of_nonneg_right hle hD0
      linarith
  · rcases eq_or_lt_of_le hab with rfl | hlt'
    · simp [hD]
    obtain ⟨r, hr, he⟩ := img_mvt (x := x) hu ha hlt' fun r hr => by
      have := (abs_le.1 (h r hr)).1; linarith
    rw [← he, ← hD, ← sub_mul, abs_mul, abs_of_nonneg hD0]
    refine mul_le_mul_of_nonneg_right ?_ hD0
    rw [abs_sub_comm]; exact h r hr

/-- Images away from the driver are Lipschitz. -/
theorem rlip (hu : Continuous u) (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c)
    (h : ∀ r ∈ Icc a b, c ≤ rightImg u x r - u r) :
    |rightImg u x b - rightImg u x a| ≤ 2 / c * (b - a) := by
  have hmono := rightImg_mono_time hu x ha hab
  rcases eq_or_lt_of_le hab with rfl | hlt'
  · simp
  obtain ⟨r, hr, he⟩ := img_mvt (x := x) hu ha hlt' fun r hr => hc.trans_le (h r hr)
  rw [abs_of_nonneg (by linarith), div_mul_eq_mul_div, le_div_iff₀ hc, ← he, mul_comm]
  exact mul_le_mul_of_nonneg_right (h r hr) (by linarith)

/-- The real flow contracts distances. -/
theorem rcontract (hu : Continuous u) {x x' t : ℝ} (ht : 0 ≤ t) (hx : x ≤ x') :
    rightImg u x' t - rightImg u x t ≤ x' - x := by
  rw [sub_le_iff_le_add]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨y, hxy, hy, hlt⟩ := exists_lt_of_rightImg_lt hu ht (x := x) (c := rightImg u x t + δ / 2) (by linarith)
  set y' := max y (x' + δ / 2) with hy'
  have hyy : y ≤ y' := le_max_left _ _
  have hal := hy.of_le hu hyy ht
  have h1 := rightImg_le_gImg hu ht (x := x') (y := y')
    (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hal
  have h2 := abs_gImg_sub_le hu ht hy hal
  have h3 : |y' - y| ≤ x' - x + δ / 2 := by
    rw [abs_of_nonneg (by linarith), hy']
    rcases le_total y (x' + δ / 2) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  linarith [(abs_le.1 h2).2]

end IGBlueprint.Lib.N29_4Fin
