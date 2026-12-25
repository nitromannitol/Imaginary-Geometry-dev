import MoT.S03A10AK
import MoT.S03A10AL
import MoT.S03A10AM

/-!
# A10a, part N: the assembly on the space of fields
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A10A

open MoT.Anc MoT.S03A1A MoT.S03S2 MoT.Sk03

/-- Centering at most doubles the distance to a constant. -/
theorem center_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {c C : ℝ} (hC : 0 ≤ C) (hf : Measurable f)
    (h : eLpNorm (fun ω => f ω - c) 2 P ≤ ENNReal.ofReal C) : MemLp f 2 P ∧ |∫ ω, f ω ∂P - c| ≤ C ∧
      eLpNorm (fun ω => f ω - ∫ ω, f ω ∂P) 2 P ≤ ENNReal.ofReal (C + C) := by
  have m : MemLp (fun ω => f ω - c) 2 P := ⟨(hf.sub_const c).aestronglyMeasurable, h.trans_lt ENNReal.ofReal_lt_top⟩
  have mf : MemLp f 2 P := (m.add (memLp_const c)).ae_eq (Eventually.of_forall fun ω => by simp)
  have h1 : ∫ ω, f ω ∂P - c = ∫ ω, (f ω - c) ∂P := by
    rw [integral_sub (mf.integrable one_le_two) (integrable_const _), integral_const, probReal_univ, one_smul]
  have h2 : |∫ ω, f ω ∂P - c| ≤ C := by
    have := abs_mul_le (P := P) hC zero_le_one m (memLp_const (1 : ℝ)) h (by rw [eLpNorm_const _ two_ne_zero (NeZero.ne P)]; simp)
    simp only [mul_one] at this
    rw [h1]; exact (norm_integral_le_integral_norm _).trans this
  refine ⟨mf, h2, ?_⟩
  have e : (fun ω => f ω - ∫ ω, f ω ∂P) = (fun ω => f ω - c) - fun _ => ∫ ω, f ω ∂P - c := by
    funext ω; simp only [Pi.sub_apply]; ring
  rw [e, ENNReal.ofReal_add hC hC]
  refine (eLpNorm_sub_le m.1 aestronglyMeasurable_const one_le_two).trans (add_le_add h ?_)
  rw [eLpNorm_const _ two_ne_zero (NeZero.ne P), measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h2

/-- The logarithm is smaller than the truncation. -/
theorem log_small (q C : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, |q * Real.log (2 * ε)| + C ≤ ε⁻¹ := by
  have h1 : Tendsto (fun ε : ℝ => |q * (Real.log 2 * ε + Real.log ε * ε)| + C * ε) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hl : Tendsto (fun ε : ℝ => Real.log ε * ε) (𝓝[>] 0) (𝓝 0) := by simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero one_pos
    have := (((hid.const_mul (Real.log 2)).add hl).const_mul q).abs.add (hid.const_mul C)
    simpa using this
  filter_upwards [h1.eventually (Iic_mem_nhds one_pos), self_mem_nhdsWithin] with ε h h0
  have h0 : 0 < ε := h0
  have h : |q * (Real.log 2 * ε + Real.log ε * ε)| + C * ε ≤ 1 := h
  rw [← one_div, le_div_iff₀ h0, Real.log_mul two_ne_zero h0.ne', add_mul]
  rwa [show q * (Real.log 2 * ε + Real.log ε * ε) = q * (Real.log 2 + Real.log ε) * ε by ring, abs_mul, abs_of_pos h0] at h

variable {γ : ℝ} {z : ℂ} {r : ℝ}

theorem meas_int {U : Window} {f : Fld U × ℂ → ℝ} (hf : Measurable f) : Measurable fun h : Fld U => ∫ w, f (h, w) :=
  (hf.stronglyMeasurable.integral_prod_right').measurable

theorem meas_test {U : Window} (φ : Test U) : Measurable fun p : Fld U × ℂ => φ p.2 := φ.contDiff.continuous.measurable.comp measurable_snd

theorem main (hγ : γ ∈ Ioo 0 2) {P : Measure (Fld (ballW z r))} (hZ : GFF P (fun h => h) fun _ => 0) (φ : Test (ballW z r)) :
    Tendsto (fun ε => eLpNorm (fun h : Fld (ballW z r) => (∫ w, φ w * (lg γ ε h w - eT γ P ε w)) - h φ) 2 P) (𝓝[>] 0) (𝓝 0) := by
  have hP := hZ.1
  set K := tsupport (φ : ℂ → ℝ) with hKdef
  have hK : IsCompact K := φ.hasCompactSupport
  have hKU : K ⊆ Metric.ball z r := φ.tsupport_subset
  obtain ⟨C, ε₀, hC, hε₀, hb⟩ := bound hγ hZ hK hKU
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open Metric.isOpen_ball hKU
  obtain ⟨ε₁, hε₁, hlog⟩ : ∃ ε₁ > 0, ∀ ε ∈ Ioo 0 ε₁, |Q γ * Real.log (2 * ε)| + C ≤ ε⁻¹ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 (log_small (Q γ) C)
  have hε₁ : 0 < ε₁ := hε₁
  set ε₂ := min ε₀ (min ε₁ δ) with hε₂
  have hε₂0 : 0 < ε₂ := lt_min hε₀ (lt_min hε₁ hδ)
  have hc := fun ε (hε : ε ∈ Ioo 0 ε₂) w (hw : w ∈ K) =>
    center_le hC (meas_Fe (V := ballW z r) γ ε w) (hb ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ w hw).2
  -- the mean of `Fe` is the mean of the logarithm
  have hmean : ∀ ε ∈ Ioo 0 ε₂, ∀ w ∈ K, ∫ h, Fe γ ε h w ∂P = E0 γ P ε w := fun ε hε w hw => by
    have hx : Metric.closedBall w (Real.exp (-(-Real.log ε))) ⊆ points (ballW z r) := by
      rw [exp_sl hε.1]
      exact fun x hx => hδU (Metric.mem_cthickening_of_dist_le x w δ K hw ((Metric.mem_closedBall.1 hx).trans
        (hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _)))))
    have m1 : MemLp (fun h : Fld (ballW z r) => ev (ballW z r) rb ((-Real.log ε, w), h)) 2 P := by
      simp_rw [ev_eq hx]; exact (gau_zb hZ).memLp (ker_zb z r) trivial
    have m2 : ∫ h : Fld (ballW z r), ev (ballW z r) rb ((-Real.log ε, w), h) ∂P = 0 := by
      simp_rw [ev_eq hx]; exact (gau_zb hZ).mean (ker_zb z r) trivial
    have m3 : MemLp (fun h : Fld (ballW z r) => lg γ ε h w) 2 P :=
      ((hc ε hε w hw).1.add m1).ae_eq (Eventually.of_forall fun h => by simp [Fe])
    unfold Fe E0
    rw [integral_sub (m3.integrable one_le_two) (m1.integrable one_le_two), m2, sub_zero]
  have heT : ∀ ε ∈ Ioo 0 ε₂, ∀ w ∈ K, eT γ P ε w = E0 γ P ε w := fun ε hε w hw => by
    refine ite_eq_left ?_
    have h1 := (hc ε hε w hw).2.1
    rw [hmean ε hε w hw] at h1
    have h2 := hlog ε ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have h3 := abs_add_le (E0 γ P ε w - Q γ * Real.log (2 * ε)) (Q γ * Real.log (2 * ε))
    rw [sub_add_cancel] at h3
    linarith
  let D : ℝ → Fld (ballW z r) × ℂ → ℝ := fun ε p => Fe γ ε p.1 p.2 - E0 γ P ε p.2
  have mD : ∀ ε, Measurable (D ε) := fun ε =>
    ((meas_lg2 γ ε _).sub (meas_ev3 _ _)).sub ((meas_E0 γ P ε).comp measurable_snd)
  obtain ⟨i1, l1⟩ := l2_zero (P := P) (φ := φ) φ.contDiff.continuous φ.hasCompactSupport (D := D) (C := C + C) hε₂0 (by positivity) mD
    (fun ε hε w hw => by
      have := (hc ε hε w hw).2.2
      rwa [hmean ε hε w hw] at this)
    (fun w hw w' hw' hne => by
      have := cov_zero hγ hZ (hKU hw) (hKU hw') hne (C := C + C) (by positivity) hε₂0
        (fun ε hε => (hb ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ w hw).1) (fun ε hε => (hc ε hε w hw).1) (fun ε hε => (hc ε hε w' hw').1)
        (fun ε hε => (hc ε hε w' hw').2.2)
      refine this.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hε₂0] with ε hε
      rw [hmean ε hε w hw, hmean ε hε w' hw'])
  obtain ⟨i2, l2⟩ := smooth_lim hZ φ
  have l3 := l1.add l2
  rw [add_zero] at l3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l3 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hε₂0, i2] with ε hε j2
  have a1 : AEStronglyMeasurable (fun h : Fld (ballW z r) => ∫ w, φ w * D ε (h, w)) P :=
    (meas_int ((meas_test φ).mul (mD ε))).aestronglyMeasurable
  have a2 : AEStronglyMeasurable (fun h : Fld (ballW z r) => (∫ w, φ w * ev (ballW z r) rb ((-Real.log ε, w), h)) - h φ) P :=
    ((meas_int ((meas_test φ).mul (meas_ev3 (-Real.log ε) _))).sub (S03F1.measurable_eval φ)).aestronglyMeasurable
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_add_le a1 a2 one_le_two)
  filter_upwards [i1 ε hε] with h j1
  have e : (fun w => φ w * (lg γ ε h w - eT γ P ε w)) = fun w => φ w * D ε (h, w) + φ w * ev (ballW z r) rb ((-Real.log ε, w), h) := by
    funext w
    by_cases h0 : φ w = 0
    · rw [h0, zero_mul, zero_mul, zero_mul, add_zero]
    · rw [heT ε hε w (subset_tsupport _ h0)]
      show _ = φ w * (Fe γ ε h w - E0 γ P ε w) + _
      unfold Fe; ring
  show (∫ w, φ w * (lg γ ε h w - eT γ P ε w)) - h φ = (∫ w, φ w * D ε (h, w)) + ((∫ w, φ w * ev (ballW z r) rb ((-Real.log ε, w), h)) - h φ)
  rw [e, integral_add j1 (j2 h)]; ring

end MoT.S03A10A
