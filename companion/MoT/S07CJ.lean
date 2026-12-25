import MoT.S07CI

/-!
# 7.3, part J: the martingale identity for a drift of bounded mass, from the abstract Itô engine
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.Ito
open scoped NNReal

namespace MoT.S07C

section Path

variable {γ r δ : ℝ} {W ζ : ℝ → ℝ} {φ : ℂ → ℝ}

theorem AA_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ AA W δ φ t :=
  intervalIntegral.integral_nonneg ht fun _ _ => by positivity

theorem AA_le (hW : Continuous W) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ) {t : ℝ} (ht : 0 ≤ t) :
    AA W δ φ t ≤ 4 * (tot φ * δ⁻¹) ^ 2 * t := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun s => 4 * h1 W δ φ s ^ 2) (C := 4 * (tot φ * δ⁻¹) ^ 2) fun s _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (h1_le hW hδ hφ hc s) 2) (by norm_num)
  rw [sub_zero, abs_of_nonneg ht] at h
  exact (le_abs_self _).trans h

theorem EE_norm (t : ℝ) : ‖EE γ r W ζ δ φ t‖ = Real.exp (AA W δ φ t / 2) := by
  rw [EE, Complex.norm_exp]
  congr 1
  simp

theorem EE_cont (hW : Continuous W) (hδ : 0 < δ) (hφ : Continuous φ) (hc : HasCompactSupport φ) (hζ : Integrable ζ) :
    Continuous (EE γ r W ζ δ φ) := by
  have h1 : Continuous (NN γ r W ζ δ φ) := ((h0_cont hW hδ hφ hc).const_mul _).add
    (intervalIntegral.continuous_primitive (fun _ _ => dens_ii hW hδ hφ hc hζ _ _) 0)
  have h2 : Continuous (AA W δ φ) :=
    intervalIntegral.continuous_primitive (fun _ _ => (h1sq_cont hW hδ hφ hc).intervalIntegrable _ _) 0
  exact Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp h1)).add
    ((Complex.continuous_ofReal.comp h2).div_const _))

theorem EE_mul (a b : ℝ) : EE γ r W ζ δ φ b = EE γ r W ζ δ φ a *
    Complex.exp (Complex.I * ((NN γ r W ζ δ φ b - NN γ r W ζ δ φ a : ℝ) : ℂ) + ((AA W δ φ b - AA W δ φ a : ℝ) : ℂ) / 2) := by
  rw [EE, EE, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- The defect is a linear function of the complex defect. -/
theorem defect_eq (L : ℂ →L[ℝ] ℝ) (E F c1 c2 : ℂ) (q Δ : ℝ) :
    L (E * F) - L E - L (E * c1) * q - 1 / 2 * L (E * c2) * (q ^ 2 - Δ) =
      L (E * (F - 1 - (c1 * q + c2 / 2 * ((q : ℂ) ^ 2 - Δ)))) := by
  have e : E * (F - 1 - (c1 * q + c2 / 2 * ((q : ℂ) ^ 2 - Δ))) =
      E * F - E - q • (E * c1) - (1 / 2 * (q ^ 2 - Δ)) • (E * c2) := by
    simp only [Complex.real_smul]; push_cast; ring
  rw [e, map_sub, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

end Path

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ → ℝ} {γ δ : ℝ} {φ : ℂ → ℝ}

namespace Dat

theorem meas (D : Dat 𝓕 P B ζ) (r : ℝ) (hδ : 0 < δ) (hφ : Continuous φ) (t : ℝ≥0) :
    (Measurable[𝓕 t] fun ω => EE γ r (drv γ r (pth B ω) (ζ ω)) (ζ ω) δ φ t) ∧
    (Measurable[𝓕 t] fun ω => h1 (drv γ r (pth B ω) (ζ ω)) δ φ t) ∧
    (Measurable[𝓕 t] fun ω => h2 (drv γ r (pth B ω) (ζ ω)) δ φ t) :=
  @adap Ω (𝓕 t) B ζ γ r δ φ t (fun s hs => (D.bm.2.1 s).mono (𝓕.mono hs) le_rfl) D.cont (D.prog t) D.int hδ hφ

theorem dc (D : Dat 𝓕 P B ζ) (r : ℝ) (ω : Ω) : Continuous (drv γ r (pth B ω) (ζ ω)) :=
  drv_cont (pth_cont D.cont ω) (D.int ω)

/-- One real component of the martingale identity. -/
theorem comp_identity (D : Dat 𝓕 P B ζ) {K : ℝ} (hK : ∀ ω, ∫ x, |ζ ω x| ≤ K) (hγ : 0 < γ) (r : ℝ) (hδ : 0 < δ)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {s t : ℝ≥0} (hst : s ≤ t) (L : ℂ →L[ℝ] ℝ)
    (hL : ∀ z, |L z| ≤ ‖z‖) {ξ : Ω → ℝ} (hξ : Measurable[𝓕 s] ξ) (hξb : ∀ ω, |ξ ω| ≤ 1) :
    ∫ ω, ξ ω * (L (EE γ r (drv γ r (pth B ω) (ζ ω)) (ζ ω) δ φ t) -
      L (EE γ r (drv γ r (pth B ω) (ζ ω)) (ζ ω) δ φ s)) ∂P = 0 := by
  have hP := D.bm.isProbabilityMeasure'
  obtain ⟨ω₀⟩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact one_ne_zero (hP.measure_univ.symm.trans (by rw [Set.univ_eq_empty_iff.2 h, measure_empty]))
  have hK0 : 0 ≤ K := (integral_nonneg fun _ => abs_nonneg _).trans (hK ω₀)
  have hM : 0 ≤ (t : ℝ) + K := add_nonneg t.coe_nonneg hK0
  obtain ⟨C, hC, hstep⟩ := EE_step (φ := φ) hγ hδ hM hφ hc r
  have hκ : 0 < δ⁻¹ := inv_pos.2 hδ
  have hm := tot0 φ
  let W : Ω → ℝ → ℝ := fun ω => drv γ r (pth B ω) (ζ ω)
  let E : ℝ≥0 → Ω → ℂ := fun q ω => EE γ r (W ω) (ζ ω) δ φ q
  let d1 : ℝ≥0 → Ω → ℂ := fun q ω => Complex.I * ((-2 * h1 (W ω) δ φ q : ℝ) : ℂ)
  let d2 : ℝ≥0 → Ω → ℂ := fun q ω => Complex.I * ((-2 * γ * h2 (W ω) δ φ q : ℝ) : ℂ) - ((-2 * h1 (W ω) δ φ q : ℝ) : ℂ) ^ 2
  set Eb := Real.exp (4 * (tot φ * δ⁻¹) ^ 2 * t / 2) with hEb
  have hEb0 : 0 < Eb := Real.exp_pos _
  have hE : ∀ q : ℝ≥0, q ≤ t → ∀ ω, ‖E q ω‖ ≤ Eb := fun q hq ω => by
    rw [EE_norm]
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ zero_le_two)
    exact (AA_le (D.dc r ω) hδ hφ hc q.coe_nonneg).trans
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hq) (by positivity))
  set D1 := 2 * (tot φ * δ⁻¹) with hD1
  set D2 := 2 * γ * (tot φ * (δ⁻¹) ^ 2) + D1 ^ 2 with hD2
  have hd1 : ∀ q ω, ‖d1 q ω‖ ≤ D1 := fun q ω => by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_two]
    exact mul_le_mul_of_nonneg_left (h1_le (D.dc r ω) hδ hφ hc q) zero_le_two
  have hd2 : ∀ q ω, ‖d2 q ω‖ ≤ D2 := fun q ω => by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_two,
        abs_of_pos hγ]
      exact mul_le_mul_of_nonneg_left (h2_le (D.dc r ω) hδ hφ hc q) (by positivity)
    · have := hd1 q ω
      rw [norm_mul, Complex.norm_I, one_mul] at this
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) this 2
  set C' := Eb * C + Eb * D1 + Eb * D2 with hC'
  have hD20 : 0 ≤ D2 := by positivity
  have hD10 : 0 ≤ D1 := by positivity
  have hC'0 : 0 ≤ C' := by positivity
  have hmE : ∀ q, Measurable[𝓕 q] (E q) := fun q => (D.meas r hδ hφ q).1
  have hm1 : ∀ q, Measurable[𝓕 q] (d1 q) := fun q =>
    (Complex.measurable_ofReal.comp ((D.meas r hδ hφ q).2.1.const_mul (-2))).const_mul _
  have hm2 : ∀ q, Measurable[𝓕 q] (d2 q) := fun q =>
    ((Complex.measurable_ofReal.comp ((D.meas r hδ hφ q).2.2.const_mul (-2 * γ))).const_mul _).sub
      ((Complex.measurable_ofReal.comp ((D.meas r hδ hφ q).2.1.const_mul (-2))).pow_const 2)
  have hLm : Measurable L := L.continuous.measurable
  have hmX : ∀ q, Measurable (fun ω => L (E q ω)) := fun q => hLm.comp ((hmE q).mono (𝓕.le q) le_rfl)
  have hbnd : ∀ (G : ℝ≥0 → Ω → ℂ) (g : ℝ), (∀ q ω, ‖G q ω‖ ≤ g) → Eb * g ≤ C' → ∀ q : ℝ≥0, s ≤ q → q ≤ t → ∀ ω,
      |L (E q ω * G q ω)| ≤ C' := fun G g hG hg q _ hq ω => by
    refine (hL _).trans ((norm_mul _ _).trans_le (le_trans ?_ hg))
    exact mul_le_mul (hE q hq ω) (hG q ω) (norm_nonneg _) hEb0.le
  have hdef : ∀ (n k : ℕ) (ω : Ω), itoDefect (fun q ω => L (E q ω)) (fun q ω => L (E q ω * d1 q ω))
      (fun q ω => L (E q ω * d2 q ω)) B (unifGrid s t n k) (unifGrid s t n (k + 1)) ω =
      L (E (unifGrid s t n k) ω * (Complex.exp (Complex.I *
        ((NN γ r (W ω) (ζ ω) δ φ (unifGrid s t n (k + 1)) - NN γ r (W ω) (ζ ω) δ φ (unifGrid s t n k) : ℝ) : ℂ) +
        ((AA (W ω) δ φ (unifGrid s t n (k + 1)) - AA (W ω) δ φ (unifGrid s t n k) : ℝ) : ℂ) / 2) - 1 -
        (d1 (unifGrid s t n k) ω * ((B (unifGrid s t n (k + 1)) ω - B (unifGrid s t n k) ω : ℝ) : ℂ) +
          d2 (unifGrid s t n k) ω / 2 * (((B (unifGrid s t n (k + 1)) ω - B (unifGrid s t n k) ω : ℝ) : ℂ) ^ 2 -
            (((unifGrid s t n (k + 1) : ℝ) - unifGrid s t n k : ℝ) : ℂ))))) := by
    intro n k ω
    rw [← defect_eq, itoDefect]
    congr 3
    show L (EE γ r (W ω) (ζ ω) δ φ _) = _
    rw [EE_mul (unifGrid s t n k : ℝ)]
  have hpath := fun ω => path_excess (β := pth B ω) (ζ := ζ ω) (s := s) (t := t) (C := C')
    (ρ := fun n k => itoDefect (fun q ω => L (E q ω)) (fun q ω => L (E q ω * d1 q ω))
      (fun q ω => L (E q ω * d2 q ω)) B (unifGrid s t n k) (unifGrid s t n (k + 1)) ω)
    (pth_cont D.cont ω) (D.int ω) (hK ω) hst hC'0 fun n k hn hk o ho => by
      have hgt : (unifGrid s t n (k + 1) : ℝ) ≤ t := NNReal.coe_le_coe.2 (unifGrid_le hst hn hk)
      have hgs : (unifGrid s t n k : ℝ) ≤ unifGrid s t n (k + 1) := NNReal.coe_le_coe.2 (unifGrid_le_succ hst n k)
      have c := cell_of (γ := γ) (r := r) (pth_cont D.cont ω) (D.int ω) (unifGrid s t n k).coe_nonneg hgs ho
        (wt_le (D.int ω) (hK ω) (unifGrid s t n k).coe_nonneg hgs hgt)
      have h := hstep _ _ _ _ _ _ c (D.int ω)
      simp only [pth, Real.toNNReal_coe] at h
      simp only [hdef]
      refine (hL _).trans ((norm_mul _ _).trans_le ?_)
      refine (mul_le_mul (hE _ (unifGrid_le hst hn hk.le) ω) h (norm_nonneg _) hEb0.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [hC']; nlinarith [mul_nonneg hEb0.le hD10, mul_nonneg hEb0.le hD20]) c.err0
  simp only [pth, Real.toNNReal_coe] at hpath
  refine integral_mul_sub_eq_zero_of_defectExcess (X := fun q ω => L (E q ω)) (c1 := fun q ω => L (E q ω * d1 q ω))
    (c2 := fun q ω => L (E q ω * d2 q ω)) (C := C') (K := C' * (t + K)) D.bm hst (fun q _ _ => hmX q) (fun q _ hq => ?_)
    (fun q _ _ => hLm.comp ((hmE q).mul (hm1 q))) (fun q _ _ => hLm.comp ((hmE q).mul (hm2 q)))
    (hbnd d1 D1 hd1 ?_) (hbnd d2 D2 hd2 ?_) (fun n hn ω => (hpath ω).1 n hn) (fun ω => (hpath ω).2) hξ hξb
  · exact Integrable.of_bound (hmX q).aestronglyMeasurable Eb (Eventually.of_forall fun ω => (hL _).trans (hE q hq ω))
  · rw [hC']; nlinarith [mul_nonneg hEb0.le hC, mul_nonneg hEb0.le hD20]
  · rw [hC']; nlinarith [mul_nonneg hEb0.le hC, mul_nonneg hEb0.le hD10]

end Dat

end MoT.S07C
