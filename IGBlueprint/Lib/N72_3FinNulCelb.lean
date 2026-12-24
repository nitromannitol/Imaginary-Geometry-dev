import IGBlueprint.Lib.N72_3FinNulCell

/-!
# Node 72.3, `NullStep`: the mean over one cell

`cell_est`: the mean of `Gc` is at most `M^(2+α+γ)`, up to a factor.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper QuantumZipper.RS
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint.Lib.GapPath

variable {ε η κ M : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

omit mΩ in
theorem wm_cont (hBc : ∀ ω, Continuous (B · ω)) (ω : Ω) : Continuous (wm κ B ω) := continuous_const.mul ((hBc ω).comp continuous_real_toNNReal)

omit mΩ in
theorem wp_cont (hBc : ∀ ω, Continuous (B · ω)) (ω : Ω) : Continuous (wp κ B ω) := continuous_const.mul ((hBc ω).comp continuous_real_toNNReal)

theorem meas_ω (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (hε : 0 < ε) (hεπ : ε < π) (x : ℝ) (t : ℝ≥0) :
    Measurable fun ω => nuU ε x M (wm κ B ω) (wp κ B ω) t := by
  obtain ⟨L, hb⟩ := lip_nuB hε hεπ
  obtain ⟨Mb, hbM⟩ := bdd_nuB hε hεπ
  have hU : ∀ ω (t : ℝ≥0), nuU ε x M (wm κ B ω) (wp κ B ω) t = (x, M, 0) + (∫ r in (0 : ℝ)..t, nuB ε (nuU ε x M (wm κ B ω) (wp κ B ω) (r.toNNReal : ℝ))) +
      B t ω • nuE κ := fun ω t => nuU_eq hε hεπ x M (hBc ω) t
  have h := Dynkin.measurable_of_integralEq (U := fun (t : ℝ≥0) ω => nuU ε x M (wm κ B ω) (wp κ B ω) t) (NonSwallow.bmFilt hBm)
    (NonSwallow.bmFilt_adapted hBm) hBc hb hbM hU (Dynkin.continuous_of_integralEq hBc hb.continuous hbM hU) t
  exact h.mono ((NonSwallow.bmFilt hBm).le _) le_rfl

theorem meas_xω (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (hε : 0 < ε) (hεπ : ε < π) (t : ℝ≥0) :
    Measurable fun z : ℝ × Ω => nuU ε z.1 M (wm κ B z.2) (wp κ B z.2) t :=
  measurable_uncurry_of_continuous_of_measurable (u := fun x ω => nuU ε x M (wm κ B ω) (wp κ B ω) t)
    (fun ω => cont_x hε hεπ (wm_cont hBc ω) M _ t.2) fun x => meas_ω hBm hBc hε hεπ x t

theorem meas_int (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (hε : 0 < ε) (hεπ : ε < π) (T : ℝ≥0) :
    Measurable fun z : ℝ × Ω => {x | Stay ε η x M (wm κ B z.2) (wp κ B z.2) T}.indicator (fun x => ENNReal.ofReal (Real.exp (Dl ε x (wm κ B z.2) T))) z.1 := by
  have h1 := meas_stay (η := η) (ξ := fun z : ℝ × Ω => z.1) (u := fun z => wm κ B z.2) (u' := fun z => wp κ B z.2) hε hεπ
    (fun z => wm_cont hBc z.2) (fun z => wp_cont hBc z.2) (fun t => meas_xω (M := M) hBm hBc hε hεπ t) T
  have h2 : Measurable fun z : ℝ × Ω => ENNReal.ofReal (Real.exp (Dl ε z.1 (wm κ B z.2) T)) :=
    ((meas_xω (M := M) hBm hBc hε hεπ T).snd.snd.exp).ennreal_ofReal
  exact h2.indicator h1

theorem meas_Gc [SFinite P] (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (hε : 0 < ε) (hεπ : ε < π) (T : ℝ≥0) :
    Measurable fun ω => Gc ε η M (wm κ B ω) (wp κ B ω) T :=
  (meas_int hBm hBc hε hεπ T).lintegral_prod_left' (μ := volume.restrict (Ioc 0 M))

/-- The exponent. -/
def nθ (κ : ℝ) : ℝ := 2 + nα κ + nγ κ

theorem nuF_up (hκ : 4 < κ) (hM : 0 < M) (hM1 : M ≤ 1) {x : ℝ} (hx : x ∈ Ioc 0 M) : nuF κ (x, M, 0) ≤ M ^ (1 + nα κ + nγ κ) := by
  have hpi := Real.pi_gt_three
  have hv : ((x, M, 0) : ℝ × ℝ × ℝ) ∈ nuO := ⟨hx.1, hM, show x + M < _ by linarith [hx.2]⟩
  obtain ⟨s1, s2, s3⟩ := nuO_sin hv
  simp only at s1 s2 s3
  have k : ∀ y, 0 < Real.sin (y / 2) → 0 < y → y ≤ 2 * M → Real.log (Real.sin (y / 2)) ≤ Real.log M := fun y h h0 h1 =>
    Real.log_le_log h ((Real.sin_le (by linarith)).trans (by linarith))
  have k1 := k x s1 hx.1 (by linarith [hx.2])
  have k2 := mul_le_mul_of_nonneg_left (k M s2 hM (by linarith)) (nα_pos hκ).le
  have k3 := mul_le_mul_of_nonneg_left (k (x + M) s3 (by linarith [hx.1]) (by linarith [hx.2])) (nγ_pos hκ).le
  rw [Real.rpow_def_of_pos hM]
  refine Real.exp_le_exp.2 ?_
  unfold nuL
  simp only
  linarith

/-- **The mean over one cell.** -/
theorem cell_est (hB : IsPreBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0)
    (hκ : 4 < κ) (hε : 0 < ε) (hεπ : ε < π) (hη : 0 < η) (hηπ : η ≤ π) (hM : 0 < M) (hM1 : M ≤ 1) (T : ℝ≥0) :
    ∫⁻ ω, Gc ε η M (wm κ B ω) (wp κ B ω) T ∂P ≤ ENNReal.ofReal (M ^ nθ κ / nuc κ η) := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hc0 : 0 < nuc κ η := Real.exp_pos _
  have hsw := lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Ioc 0 M))
    (f := fun ω x => {x | Stay ε η x M (wm κ B ω) (wp κ B ω) T}.indicator (fun x => ENNReal.ofReal (Real.exp (Dl ε x (wm κ B ω) T))) x)
    ((meas_int (η := η) (M := M) (κ := κ) hBm hBc hε hεπ T).comp measurable_swap).aemeasurable
  unfold Gc
  refine (le_of_eq hsw).trans ?_
  have h1 : ∀ x ∈ Ioc 0 M, ∫⁻ ω, {x | Stay ε η x M (wm κ B ω) (wp κ B ω) T}.indicator (fun x => ENNReal.ofReal (Real.exp (Dl ε x (wm κ B ω) T))) x ∂P ≤
      ENNReal.ofReal (M ^ (1 + nα κ + nγ κ) / nuc κ η) := fun x hx =>
    (nu_est hB hBm hBc hB0 hκ hε hεπ hη hηπ T).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (nuF_up hκ hM hM1 hx) hc0.le))
  refine (setLIntegral_mono' measurableSet_Ioc h1).trans ?_
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq (congrArg _ ?_)
  have : M ^ nθ κ = M ^ (1 + nα κ + nγ κ) * M := by
    rw [show nθ κ = 1 + nα κ + nγ κ + 1 by unfold nθ; ring, Real.rpow_add hM, Real.rpow_one]
  rw [this]; ring

end IGBlueprint.Lib.N72_3Fin
