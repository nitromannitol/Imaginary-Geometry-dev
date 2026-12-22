import IGBlueprint.Lib.N21_2FinWP
import IGBlueprint.Lib.N21_2FinKnown

/-! # Node 21.2: a field is a Borel function of its Gaussian characters and variances -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

theorem cis_ratio {x y : ℝ} (h : ∀ N : ℕ, cis (((N : ℝ) + 1)⁻¹ * x) = cis (((N : ℝ) + 1)⁻¹ * y)) : x = y := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|x - y| / π)
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 := h N
  unfold cis at h1
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 : ((N : ℝ) + 1)⁻¹ * x = ((N : ℝ) + 1)⁻¹ * y + m * (2 * π) := by
    have h3 : (((((N : ℝ) + 1)⁻¹ * x : ℝ) : ℂ)) * Complex.I =
        (((((N : ℝ) + 1)⁻¹ * y + m * (2 * π) : ℝ) : ℂ)) * Complex.I := by
      rw [hm]; push_cast; ring
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h3)
  have h4 : x - y = ((N : ℝ) + 1) * (m * (2 * π)) := by
    field_simp at h2
    linarith
  have h5 : |x - y| < ((N : ℝ) + 1) * π := by
    rw [div_lt_iff₀ Real.pi_pos] at hN
    nlinarith [Real.pi_pos]
  have h6 : m = 0 := by
    by_contra hne
    have h7 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [h4, abs_mul, abs_mul, abs_of_pos hN1, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h5
    have := lt_of_mul_lt_mul_left h5 hN1.le
    nlinarith [Real.pi_pos]
  rw [h6] at h4
  simp only [Int.cast_zero, zero_mul, mul_zero] at h4
  linarith

/-- Countably many tests which determine a field through its characters. -/
abbrev CodeIx := LQGMetric.CoordJ × ℕ

def codeTest (W : Window) (i : CodeIx) : Test W := ((i.2 : ℝ) + 1)⁻¹ • LQGMetric.comb W i.1

theorem codeTest_apply {W : Window} (m : Fld W) (i : CodeIx) :
    m (codeTest W i) = ((i.2 : ℝ) + 1)⁻¹ * m (LQGMetric.comb W i.1) := by
  unfold codeTest
  rw [map_smul]; rfl

/-- The characters and the variances. -/
def codeMap (W : Window) (x : Fld W × (CodeIx → ℝ)) : (CodeIx → ℂ) × (CodeIx → ℝ) :=
  (fun i => charGaussian (x.1 (codeTest W i)) (x.2 i), x.2)

theorem measurable_codeMap (W : Window) : Measurable (codeMap W) := by
  refine (Measurable.of_eval fun i => ?_).prodMk measurable_snd
  exact N21_2FinK.continuous_charGaussian.measurable.comp
    (((LQGMetric.measurable_distOn_apply (codeTest W i)).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

theorem charGaussian_inj {a b v : ℝ} (h : charGaussian a v = charGaussian b v) : cis a = cis b := by
  have h1 : ∀ x : ℝ, charGaussian x v = cis x * charGaussian 0 v := fun x => by
    rw [cis_charGaussian, zero_add]
  rw [h1 a, h1 b] at h
  refine mul_right_cancel₀ ?_ h
  intro h0
  have := norm_charGaussian 0 v
  rw [h0, norm_zero] at this
  exact (Real.exp_pos _).ne this

theorem injective_codeMap (W : Window) : Function.Injective (codeMap W) := by
  rintro ⟨m, v⟩ ⟨m', v'⟩ h
  have hv : v = v' := congrArg Prod.snd h
  subst hv
  refine Prod.ext (LQGMetric.injective_pairJ W (funext fun c => ?_)) rfl
  refine cis_ratio fun N => ?_
  have h1 : charGaussian (m (codeTest W (c, N))) (v (c, N)) = charGaussian (m' (codeTest W (c, N))) (v (c, N)) :=
    congrFun (congrArg Prod.fst h) (c, N)
  rw [codeTest_apply, codeTest_apply] at h1
  exact charGaussian_inj h1

/-- **The field recovered from the characters and the variances.** -/
theorem exists_decode (W : Window) : ∃ D : (CodeIx → ℂ) × (CodeIx → ℝ) → Fld W, Measurable D ∧
    ∀ m v, D (codeMap W (m, v)) = m := by
  have : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W
  have hE := (measurable_codeMap W).measurableEmbedding (injective_codeMap W)
  obtain ⟨D, hD, hDe⟩ := hE.exists_measurable_extend (g := Prod.fst) measurable_fst fun _ => ⟨(0 : Fld W)⟩
  exact ⟨D, hD, fun m v => congrFun hDe (m, v)⟩

end IGBlueprint.Lib.N21_2Fin
