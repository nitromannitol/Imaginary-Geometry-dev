import IGBlueprint.Lib.PrintedR4ACells
import IGBlueprint.Lib.PrintedR4AGoField
import InteractingSLE.Spec.Exist.StagedLaw2Flow

/-!
# A field does not charge a set which is hit slowly

`h` is a zero boundary field plus a continuous function, `A` a random set, possibly depending on
`h`. If `(n + 1) · P(A is within 5 · 2⁻ⁿ of x) → 0`, then `h φ` is the limit in `L¹` of `h` on the
cuts of `φ` away from `A`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Pointwise
open scoped NNReal ENNReal ContDiff Distributions
open QuantumZipper InteractingSLE IGBlueprint.PrintedIV LQGMetric
open InteractingSLE.Ito InteractingSLE.Coupling

namespace IGBlueprint.PrintedIV.R4A

/-! ### The energy of a function on a small square -/

theorem integrableOn_log_norm_ball :
    IntegrableOn (fun w : ℂ => Real.log ‖w‖) (Metric.closedBall 0 1) volume := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have h := QuantumZipper.K3.integrable_log_norm_sub_mul_K3 b.continuous b.hasCompactSupport (0 : ℂ)
  refine (h.integrableOn (s := Metric.closedBall 0 1)).congr_fun (fun w hw => ?_)
    measurableSet_closedBall
  simp only [sub_zero]
  rw [b.one_of_mem_closedBall hw, mul_one]

/-- The constant of the logarithmic potential of the unit disk. -/
noncomputable def logBallConst : ℝ := ∫ w in Metric.closedBall (0 : ℂ) 1, |Real.log ‖w‖|

theorem logBallConst_nonneg : 0 ≤ logBallConst := integral_nonneg fun _ => abs_nonneg _

theorem integrableOn_abs_log_div {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun w : ℂ => |Real.log (‖w‖ / ρ)|) (Metric.closedBall 0 ρ) volume ∧
      ∫ w in Metric.closedBall (0 : ℂ) ρ, |Real.log (‖w‖ / ρ)| = ρ ^ 2 * logBallConst := by
  have hρ' : (0 : ℝ) < ρ⁻¹ := inv_pos.2 hρ
  have e : (fun w : ℂ => |Real.log (‖w‖ / ρ)|) = fun w => (fun v : ℂ => |Real.log ‖v‖|) (ρ⁻¹ • w) := by
    funext w
    simp only [norm_smul, Real.norm_of_nonneg hρ'.le]
    rw [div_eq_inv_mul]
  have es : ρ⁻¹ • Metric.closedBall (0 : ℂ) ρ = Metric.closedBall 0 1 := by
    rw [smul_closedBall' hρ'.ne', smul_zero, Real.norm_of_nonneg hρ'.le, inv_mul_cancel₀ hρ.ne']
  constructor
  · rw [e]
    have h1 : IntegrableOn (fun v : ℂ => |Real.log ‖v‖|) (Metric.closedBall 0 1) volume :=
      integrableOn_log_norm_ball.abs
    rw [← es] at h1
    rw [← integrable_indicator_iff measurableSet_closedBall]
    have h2 := (integrable_indicator_iff (measurableSet_closedBall.const_smul₀ ρ⁻¹)).2 h1
    refine (h2.comp_smul hρ'.ne').congr (Eventually.of_forall fun w => ?_)
    dsimp only
    by_cases hw : w ∈ Metric.closedBall (0 : ℂ) ρ
    · rw [indicator_of_mem hw, indicator_of_mem (smul_mem_smul_set hw)]
    · rw [indicator_of_notMem hw,
        indicator_of_notMem (mt (smul_mem_smul_set_iff₀ hρ'.ne' _ _).1 hw)]
  · have h := Measure.setIntegral_comp_smul_of_pos volume (fun v : ℂ => |Real.log ‖v‖|)
      (Metric.closedBall 0 ρ) hρ'
    rw [es, Complex.finrank_real_complex, smul_eq_mul, inv_pow, inv_inv] at h
    rw [e]
    exact h

/-- The energy at time zero of a function carried by a small set. -/
theorem loewnerGreenEnergy_zero_le {χ : ℂ → ℝ} {S : Set ℂ} {M ρ R : ℝ} (hS : IsCompact S)
    (hM : ∀ y, |χ y| ≤ M) (hsup : ∀ y, χ y ≠ 0 → y ∈ S) (hSH : S ⊆ H)
    (hSR : ∀ y ∈ S, ‖y‖ ≤ R) (hSρ : ∀ y ∈ S, ∀ z ∈ S, dist y z ≤ ρ) (hρ : 0 < ρ)
    (hρR : ρ ≤ 2 * R) :
    loewnerGreenEnergy (rpath (0 : ℝ≥0 → ℝ)) (0 : ℝ≥0) χ
      ≤ M ^ 2 * volume.real S * (ρ ^ 2 * (π * Real.log (2 * R / ρ) + logBallConst)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h2R : 1 ≤ 2 * R / ρ := (one_le_div hρ).2 hρR
  have hL : 0 ≤ Real.log (2 * R / ρ) := Real.log_nonneg h2R
  have e0 : loewnerGreenEnergy (rpath (0 : ℝ≥0 → ℝ)) (0 : ℝ≥0) χ
      = ∫ y, ∫ z, χ y * greenH y z * χ z := by
    unfold loewnerGreenEnergy
    have h0 : rpath (0 : ℝ≥0 → ℝ) = fun _ => (0 : ℝ) := rfl
    simp only [NNReal.coe_zero, h0,
      InteractingSLE.Exist.StagedLaw.fwdMap_zero_time (W := fun _ => (0 : ℝ)) rfl]
  set K : ℝ := M * (ρ ^ 2 * (π * Real.log (2 * R / ρ) + logBallConst)) with hK
  have hK0 : 0 ≤ K := by
    have := logBallConst_nonneg
    have := Real.pi_pos.le
    positivity
  have inner : ∀ y ∈ S, ‖∫ z, χ y * greenH y z * χ z‖ ≤ M * K := by
    intro y hy
    set g : ℂ → ℝ := fun z => (Metric.closedBall y ρ).indicator
      (fun z => M * M * (Real.log (2 * R / ρ) + |Real.log (‖z - y‖ / ρ)|)) z with hg
    have hball : ∀ z, z ∈ Metric.closedBall y ρ ↔ z - y ∈ Metric.closedBall (0 : ℂ) ρ := by
      intro z
      simp [dist_eq_norm]
    have eg : g = fun z => (fun w => (Metric.closedBall (0 : ℂ) ρ).indicator
        (fun w => M * M * (Real.log (2 * R / ρ) + |Real.log (‖w‖ / ρ)|)) w) (z - y) := by
      funext z
      simp only [hg]
      by_cases h : z ∈ Metric.closedBall y ρ
      · rw [indicator_of_mem h, indicator_of_mem ((hball z).1 h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt (hball z).2 h)]
    have hint0 : IntegrableOn (fun w : ℂ => M * M * (Real.log (2 * R / ρ)
        + |Real.log (‖w‖ / ρ)|)) (Metric.closedBall 0 ρ) volume :=
      ((integrableOn_const measure_closedBall_lt_top.ne).add
        (integrableOn_abs_log_div hρ).1).const_mul _
    have hint : Integrable g := by
      rw [eg]
      exact ((integrable_indicator_iff measurableSet_closedBall).2 hint0).comp_sub_right y
    have hg_int : ∫ z, g z = M * K := by
      rw [eg, integral_sub_right_eq_self (fun w => (Metric.closedBall (0 : ℂ) ρ).indicator
        (fun w => M * M * (Real.log (2 * R / ρ) + |Real.log (‖w‖ / ρ)|)) w),
        integral_indicator measurableSet_closedBall, integral_const_mul,
        integral_add (integrableOn_const (C := Real.log (2 * R / ρ))
          measure_closedBall_lt_top.ne) (integrableOn_abs_log_div hρ).1, setIntegral_const, (integrableOn_abs_log_div hρ).2,
        hK, smul_eq_mul]
      have hv : volume.real (Metric.closedBall (0 : ℂ) ρ) = π * ρ ^ 2 := by
        rw [measureReal_def, Complex.volume_closedBall]
        simp [ENNReal.toReal_ofReal hρ.le, mul_comm]
      rw [hv]
      ring
    rw [← hg_int]
    refine norm_integral_le_of_norm_le hint ?_
    have hne : ∀ᵐ z : ℂ, z ≠ y := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hne] with z hz
    by_cases hχ : χ z = 0
    · rw [hχ, mul_zero, norm_zero]
      refine indicator_nonneg (fun w _ => ?_) z
      positivity
    have hzS := hsup z hχ
    have hyz : ‖z - y‖ ≤ ρ := by
      rw [← dist_eq_norm]
      exact hSρ z hzS y hy
    have hzy : 0 < ‖z - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    have hmem : z ∈ Metric.closedBall y ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hyz
    simp only [hg, indicator_of_mem hmem]
    have hyH := hSH hy
    have hzH := hSH hzS
    have hyim : 0 < y.im := hyH
    have hzim : 0 < z.im := hzH
    have hconj : 0 < ‖y - (starRingEnd ℂ) z‖ := by
      refine norm_pos_iff.2 fun h => ?_
      have := congrArg Complex.im (sub_eq_zero.1 h)
      rw [Complex.conj_im] at this
      linarith
    have hle : ‖y - (starRingEnd ℂ) z‖ ≤ 2 * R := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_conj]
      linarith [hSR y hy, hSR z hzS]
    have hge : ‖y - z‖ ≤ ‖y - (starRingEnd ℂ) z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
      nlinarith [mul_pos hyim hzim]
    have hyz0 : 0 < ‖y - z‖ := by rwa [norm_sub_rev]
    have hG0 : 0 ≤ greenH y z := by
      unfold greenH
      exact sub_nonneg.2 (Real.log_le_log hyz0 hge)
    have hG1 : greenH y z ≤ Real.log (2 * R / ρ) + |Real.log (‖z - y‖ / ρ)| := by
      unfold greenH
      have h1 := Real.log_le_log hconj hle
      have h2 : Real.log (2 * R / ρ) = Real.log (2 * R) - Real.log ρ :=
        Real.log_div (by linarith) hρ.ne'
      have h3 : Real.log (‖z - y‖ / ρ) = Real.log ‖z - y‖ - Real.log ρ :=
        Real.log_div hzy.ne' hρ.ne'
      have h4 := neg_le_abs (Real.log (‖z - y‖ / ρ))
      rw [norm_sub_rev y z]
      linarith
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hG0]
    calc |χ y| * greenH y z * |χ z|
        ≤ M * (Real.log (2 * R / ρ) + |Real.log (‖z - y‖ / ρ)|) * M :=
          mul_le_mul (mul_le_mul (hM y) hG1 hG0 hM0) (hM z) (abs_nonneg _)
            (mul_nonneg hM0 (add_nonneg hL (abs_nonneg _)))
      _ = M * M * (Real.log (2 * R / ρ) + |Real.log (‖z - y‖ / ρ)|) := by ring
  have outer : ‖∫ y, ∫ z, χ y * greenH y z * χ z‖ ≤ M * K * volume.real S := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun y hy => ?_)]
    · exact norm_setIntegral_le_of_norm_le_const hS.measure_lt_top inner
    · have : χ y = 0 := by
        by_contra h
        exact hy (hsup y h)
      simp [this]
  rw [e0]
  refine (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ outer).trans_eq ?_)
  rw [hK]
  ring

/-! ### The cells -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- The cells which meet the support of `φ`. -/
noncomputable def cellsOf (φ : ℂ → ℝ) (n N : ℕ) : Finset (ℤ × ℤ) :=
  open Classical in (cellIndex n N).filter fun k => (cellBox n k ∩ tsupport φ).Nonempty

/-- `A` comes within `2⁻ⁿ` of the part of the support of `φ` in the cell `k`. -/
def badCell (A : Ω → Set ℂ) (φ : ℂ → ℝ) (n : ℕ) (k : ℤ × ℤ) : Set Ω :=
  {o | ∃ y ∈ cellBox n k ∩ tsupport φ, ∃ a ∈ A o, dist y a ≤ (2 ^ n)⁻¹}

/-- The cells which meet the support of `φ` and stay away from `A o`. -/
noncomputable def goodCells (A : Ω → Set ℂ) (φ : ℂ → ℝ) (n N : ℕ) (o : Ω) : Finset (ℤ × ℤ) :=
  open Classical in (cellsOf φ n N).filter fun k => o ∉ badCell A φ n k

variable {U : TopologicalSpace.Opens ℂ}

theorem cutOn_good_ne {A : Ω → Set ℂ} {φ : TestOn U} {n N : ℕ} {o : Ω} {y : ℂ}
    (hy : cutOn φ n (goodCells A φ n N o) y ≠ 0) :
    y ∈ tsupport φ ∧ ∃ k ∈ goodCells A φ n N o, y ∈ cellBox n k := by
  rw [cutOn_apply] at hy
  refine ⟨subset_tsupport _ (left_ne_zero_of_mul hy), ?_⟩
  obtain ⟨k, hk, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hy)
  exact ⟨k, hk, mem_cellBox_of_ne h⟩

/-- The cut of `φ` is supported away from `A`. -/
theorem disjoint_tsupport_cutOn_good (A : Ω → Set ℂ) (φ : TestOn U) (n N : ℕ) (o : Ω) :
    Disjoint (tsupport (cutOn φ n (goodCells A φ n N o))) (A o) := by
  have hcl : IsClosed (⋃ k ∈ goodCells A φ n N o, cellBox n k ∩ tsupport φ) :=
    isClosed_biUnion_finset fun k _ => (isClosed_cellBox n k).inter (isClosed_tsupport _)
  have hsub : tsupport (cutOn φ n (goodCells A φ n N o))
      ⊆ ⋃ k ∈ goodCells A φ n N o, cellBox n k ∩ tsupport φ := by
    refine closure_minimal (fun y hy => ?_) hcl
    obtain ⟨h1, k, hk, h2⟩ := cutOn_good_ne (Function.mem_support.1 hy)
    exact mem_biUnion hk ⟨h2, h1⟩
  refine Set.disjoint_left.2 fun y hy hA => ?_
  obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 (hsub hy)
  classical
  refine (Finset.mem_filter.1 hk).2 ⟨y, hyk, y, hA, ?_⟩
  rw [dist_self]
  positivity

theorem tsupport_cutOn_subset (φ : TestOn U) (n : ℕ) (S : Finset (ℤ × ℤ)) :
    tsupport (cutOn φ n S) ⊆ tsupport φ :=
  tsupport_mul_subset_left (f := (φ : ℂ → ℝ)) (g := fun y => ∑ k ∈ S, cellFn n k y)

theorem sum_cellFn_cellsOf {φ : ℂ → ℝ} {n N : ℕ} {y : ℂ} (hN : ‖y‖ ≤ N) (hy : y ∈ tsupport φ) :
    ∑ k ∈ cellsOf φ n N, cellFn n k y = 1 := by
  classical
  rw [cellsOf, Finset.sum_filter_of_ne, sum_cellFn hN]
  exact fun k _ h => ⟨y, mem_cellBox_of_ne h, hy⟩

/-- Away from `A` the cut of `φ` is `φ`. -/
theorem cutOn_good_eq {A : Ω → Set ℂ} {φ : TestOn U} {n N : ℕ} {o : Ω} {y : ℂ}
    (hN : ∀ x ∈ tsupport φ, ‖x‖ ≤ N) (hfar : ∀ a ∈ A o, 5 * (2 ^ n)⁻¹ < dist y a) :
    cutOn φ n (goodCells A φ n N o) y = φ y := by
  by_cases hy : y ∈ tsupport φ
  · classical
    rw [cutOn_apply, goodCells, Finset.sum_filter_of_ne, sum_cellFn_cellsOf (hN y hy) hy, mul_one]
    rintro k - h ⟨x, ⟨hx, -⟩, a, ha, hxa⟩
    have h1 := dist_le_of_mem_cellBox (mem_cellBox_of_ne h) hx
    have h2 := dist_triangle y x a
    exact absurd (hfar a ha) (not_lt.2 (by linarith))
  · rw [cutOn_apply, image_eq_zero_of_notMem_tsupport hy, zero_mul]

/-- What `φ` loses by the cut is the sum over the bad cells. -/
theorem apply_sub_cutOn_good (T : DistOn U) {A : Ω → Set ℂ} {φ : TestOn U} {n N : ℕ} (o : Ω)
    (hN : ∀ x ∈ tsupport φ, ‖x‖ ≤ N) :
    T φ - T (cutOn φ n (goodCells A φ n N o))
      = ∑ k ∈ cellsOf φ n N, (badCell A φ n k).indicator (fun _ => T (cutOn φ n {k})) o := by
  classical
  have e : cutOn φ n (cellsOf φ n N) = φ := by
    ext y
    by_cases hy : y ∈ tsupport φ
    · rw [cutOn_apply, sum_cellFn_cellsOf (hN y hy) hy, mul_one]
    · rw [cutOn_apply, image_eq_zero_of_notMem_tsupport hy, zero_mul]
  conv_lhs => rw [← congrArg T e]
  rw [apply_cutOn T φ n (cellsOf φ n N), apply_cutOn T φ n (goodCells A φ n N o), goodCells,
    ← Finset.sum_filter_add_sum_filter_not (cellsOf φ n N) (fun k => o ∉ badCell A φ n k),
    add_sub_cancel_left, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : o ∈ badCell A φ n k
  · rw [if_pos (not_not.2 h), indicator_of_mem h]
  · rw [if_neg (not_not.2 h), indicator_of_notMem h]

end IGBlueprint.PrintedIV.R4A
