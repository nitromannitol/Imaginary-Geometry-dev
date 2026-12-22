import InteractingSLE.Spec.Sec2.MartingaleFinalGeom
import InteractingSLE.Spec.Sec2.MartingaleDefect

/-!
# Node 10.6, part A: unbalanced gaps force a large driving noise

`P` and `Q` are the right images of a point under the driver `W` and under `-W`, so that `P` and
`-Q` are the images of the two extreme points `±b`, and `G = P + Q` is the width. If on a time
window the gap `P - W` stays below `ε G`, then `Q` moves little (`slope`), the window is short
compared with the final width (`time_le`), and a noise `β` with
`β = W + (r/2) P - (l/2) Q + O(E)` is at least a multiple of the width (`noise_ge`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_6Fin

open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

/-- What is used of the right image `P` of a point under the driver `W`. -/
structure IsImg (W P : ℝ → ℝ) : Prop where
  cont : ContinuousOn P (Ici 0)
  mono : MonotoneOn P (Ici 0)
  le : ∀ t, 0 ≤ t → W t ≤ P t
  null : ∀ᵐ t ∂(volume : Measure ℝ), 0 ≤ t → P t ≠ W t
  int : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable (fun s => 2 / (P s - W s)) volume a b
  int_le : ∀ a b, 0 ≤ a → a ≤ b → ∫ s in a..b, 2 / (P s - W s) ≤ P b - P a
  int_eq : ∀ a b c, 0 < a → a ≤ b → 0 < c → (∀ u ∈ Icc a b, c < P u - W u) →
    P b - P a = ∫ s in a..b, 2 / (P s - W s)

theorem isImg_rightImg {W : ℝ → ℝ} (hW : Continuous W) (x : ℝ) : IsImg W (rightImg W x) := by
  have hF := isForcePath_rightImg hW x
  have hcg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → EqOn
      (fun s : ℝ => 2 / (rightImg W x (s.toNNReal : ℝ) - W (s.toNNReal : ℝ)))
      (fun s => 2 / (rightImg W x s - W s)) (uIcc a b) := by
    intro a b ha hab s hs
    rw [uIcc_of_le hab] at hs
    simp only [Real.coe_toNNReal s (ha.trans hs.1)]
  refine ⟨continuousOn_rightImg hW x, fun s hs t _ hst => rightImg_mono_time hW x hs hst,
    fun t ht => le_rightImg hW x ht, ?_, fun a b ha hab => ?_, fun a b ha hab => ?_,
    fun a b c ha hab hc h => ?_⟩
  · have h := measure_eq_zero_iff_ae_notMem.1 (volume_rightImg_eq_zero hW x)
    filter_upwards [h] with t ht h0 he
    exact ht ⟨h0, he⟩
  · refine IntervalIntegrable.congr ?_ (hF.intervalIntegrable_gap ha hab)
    intro s hs
    exact hcg a b ha hab (uIoc_subset_uIcc hs)
  · have h := hF.integral_gap_mem_uIcc ha hab
    rw [intervalIntegral.integral_congr (hcg a b ha hab)] at h
    simp only [Real.coe_toNNReal a ha, Real.coe_toNNReal b (ha.trans hab)] at h
    rw [uIcc_of_le (sub_nonneg.2 (rightImg_mono_time hW x ha hab))] at h
    exact h.2
  · rw [rightImg_eq_add_integral hW ha hab hc h ⟨hab, le_rfl⟩]
    ring

variable {W P Q : ℝ → ℝ} {ε s₀ t : ℝ}

/-- The gap opposite to a small gap. -/
theorem opp_gap (hε' : ε ≤ 1 / 2) {u : ℝ} (hG : 0 < P u + Q u)
    (h : P u - W u ≤ ε * (P u + Q u)) : (P u + Q u) / 2 ≤ Q u - -W u := by
  nlinarith

theorem width_mono (hP : IsImg W P) (hQ : IsImg (fun s => -W s) Q) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : P s + Q s ≤ P t + Q t :=
  add_le_add (hP.mono hs (hs.trans hst) hst) (hQ.mono hs (hs.trans hst) hst)

/-- **The far image moves little** while the near gap is small. -/
theorem slope (hP : IsImg W P) (hQ : IsImg (fun s => -W s) Q) (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hs : 0 < s₀) (hst : s₀ ≤ t) (hG : 0 < P s₀ + Q s₀)
    (h : ∀ u ∈ Icc s₀ t, P u - W u ≤ ε * (P u + Q u)) :
    Q t - Q s₀ ≤ 2 * ε * (P t - P s₀) := by
  have hGu : ∀ u ∈ Icc s₀ t, P s₀ + Q s₀ ≤ P u + Q u := fun u hu =>
    width_mono hP hQ hs.le hu.1
  have hc : ∀ u ∈ Icc s₀ t, (P s₀ + Q s₀) / 4 < Q u - -W u := fun u hu => by
    have := opp_gap hε' (hG.trans_le (hGu u hu)) (h u hu)
    linarith [hGu u hu]
  rw [hQ.int_eq s₀ t _ hs hst (by linarith) hc]
  calc ∫ s in s₀..t, 2 / (Q s - -W s) ≤ ∫ s in s₀..t, 2 * ε * (2 / (P s - W s)) := by
        refine intervalIntegral.integral_mono_ae_restrict hst (hQ.int _ _ hs.le hst)
          ((hP.int _ _ hs.le hst).const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hP.null] with u hu hn
        have hu0 : 0 ≤ u := hs.le.trans hu.1
        have hpos : 0 < P u - W u :=
          sub_pos.2 (lt_of_le_of_ne (hP.le u hu0) (hn hu0).symm)
        have hG' := hG.trans_le (hGu u hu)
        have h1 := opp_gap hε' hG' (h u hu)
        have h2 : 2 / (Q u - -W u) ≤ 2 / ((P u + Q u) / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) h1
        have h3 : 2 / (ε * (P u + Q u)) ≤ 2 / (P u - W u) :=
          div_le_div_of_nonneg_left (by norm_num) hpos (h u hu)
        have h4 : 2 / ((P u + Q u) / 2) = 2 * ε * (2 / (ε * (P u + Q u))) := by
          field_simp
        calc 2 / (Q u - -W u) ≤ 2 * ε * (2 / (ε * (P u + Q u))) := h2.trans_eq h4
          _ ≤ 2 * ε * (2 / (P u - W u)) := mul_le_mul_of_nonneg_left h3 (by linarith)
    _ = 2 * ε * ∫ s in s₀..t, 2 / (P s - W s) := intervalIntegral.integral_const_mul _ _
    _ ≤ 2 * ε * (P t - P s₀) :=
        mul_le_mul_of_nonneg_left (hP.int_le _ _ hs.le hst) (by linarith)

/-- **The window is short** compared with the square of the final width. -/
theorem time_le (hP : IsImg W P) (hQ : IsImg (fun s => -W s) Q) (hε : 0 < ε)
    (hs : 0 < s₀) (hst : s₀ ≤ t) (hG : 0 < P s₀ + Q s₀)
    (h : ∀ u ∈ Icc s₀ t, P u - W u ≤ ε * (P u + Q u)) :
    2 * (t - s₀) ≤ ε * (P t + Q t) ^ 2 := by
  have hGt : 0 < P t + Q t := hG.trans_le (width_mono hP hQ hs.le hst)
  have h1 : (t - s₀) * (2 / (ε * (P t + Q t))) ≤ P t - P s₀ := by
    refine le_trans ?_ (hP.int_le _ _ hs.le hst)
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_ae_restrict hst (by simp) (hP.int _ _ hs.le hst) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hP.null] with u hu hn
    have hu0 : 0 ≤ u := hs.le.trans hu.1
    have hpos : 0 < P u - W u := sub_pos.2 (lt_of_le_of_ne (hP.le u hu0) (hn hu0).symm)
    refine div_le_div_of_nonneg_left (by norm_num) hpos ((h u hu).trans ?_)
    exact mul_le_mul_of_nonneg_left (width_mono hP hQ hu0 hu.2) hε.le
  have hQm : Q s₀ ≤ Q t := hQ.mono hs.le (hs.le.trans hst) hst
  have h2 : (t - s₀) * (2 / (ε * (P t + Q t))) ≤ P t + Q t := by linarith
  have h3 : (t - s₀) * (2 / (ε * (P t + Q t))) = 2 * (t - s₀) / (ε * (P t + Q t)) := by ring
  rw [h3, div_le_iff₀ (by positivity)] at h2
  nlinarith

/-- **The noise is comparable with the width** while the near gap is small. -/
theorem noise_ge (hP : IsImg W P) (hQ : IsImg (fun s => -W s) Q) {l r E β : ℝ}
    (hr : -2 < r) (hε : 0 < ε) (hε1 : ε ≤ 1 / 8) (hε2 : ε * (8 * (1 + |l|)) ≤ 1 + r / 2)
    (hs : 0 < s₀) (hst : s₀ ≤ t) (hP0 : 0 ≤ P s₀) (hQ0 : 0 ≤ Q s₀) (hG : 0 < P s₀ + Q s₀)
    (h : ∀ u ∈ Icc s₀ t, P u - W u ≤ ε * (P u + Q u))
    (hβ : |β - (W t + r / 2 * P t - l / 2 * Q t)| ≤ E) :
    (1 + r / 2) / 2 * (P t + Q t) - (1 + r / 2 + |l|) * (P s₀ + Q s₀) - E ≤ β := by
  have h1 := slope hP hQ hε (by linarith) hs hst hG h
  have h2 := h t ⟨hst, le_rfl⟩
  have hPt : P s₀ ≤ P t := hP.mono hs.le (hs.le.trans hst) hst
  have hQt : Q s₀ ≤ Q t := hQ.mono hs.le (hs.le.trans hst) hst
  obtain ⟨h3, -⟩ := abs_le.1 hβ
  set p := 1 + r / 2 with hp
  have hp0 : 0 < p := by rw [hp]; linarith
  have hr' : r / 2 = p - 1 := by rw [hp]; ring
  rw [hr'] at h3
  set H := P s₀ + Q s₀ with hH
  set G := P t + Q t with hGdef
  have hGH : H ≤ G := add_le_add hPt hQt
  have hG0 : 0 < G := hG.trans_le hGH
  -- `Q t ≤ H + 2 ε G`
  have h4 : Q t ≤ H + 2 * ε * G := by
    have : 2 * ε * (P t - P s₀) ≤ 2 * ε * G :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hl : l / 2 * Q t ≤ |l| / 2 * (H + 2 * ε * G) := by
    have hl1 : l / 2 ≤ |l| / 2 := by linarith [le_abs_self l]
    exact (mul_le_mul_of_nonneg_right hl1 (hQ0.trans hQt)).trans
      (mul_le_mul_of_nonneg_left h4 (by positivity))
  have h5 : p * ((1 - 2 * ε) * G - H) ≤ p * P t := by
    refine mul_le_mul_of_nonneg_left ?_ hp0.le
    have : P t = G - Q t := by rw [hGdef]; ring
    rw [this]
    linarith
  -- the coefficient of `G`
  have h6 : p / 2 * G ≤ (p * (1 - 2 * ε) - ε - |l| * ε) * G := by
    refine mul_le_mul_of_nonneg_right ?_ hG0.le
    have : p * (2 * ε) ≤ p * (1 / 4) := mul_le_mul_of_nonneg_left (by linarith) hp0.le
    have e : ε + |l| * ε = ε * (8 * (1 + |l|)) / 8 := by ring
    linarith
  have h7 : 0 ≤ |l| / 2 * H := by positivity
  have hW : P t - ε * G ≤ W t := by linarith
  nlinarith

end IGBlueprint.Lib.N10_6Fin
