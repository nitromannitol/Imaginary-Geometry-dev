import IGBlueprint.Lib.N21_1PairPicardSolve

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- Recover the original radial equations from the one-sided construction on
any interval during which the second gap stays in the chosen compact interior
window. The driver is read by a linear cancellation of the first singular
gap equation and is therefore continuous and adapted. -/
theorem exists_pair_on_one_sided_window {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {q μ l r ε : ℝ}
    (hq : 0 < q) (hr : -2 < r) (hε : 0 < ε) (hεπ : ε < π)
    {Zₓ Zᵧ Zᵥ : Ω → ℝ}
    (hZₓm : Measurable[F 0] Zₓ) (hZᵧm : Measurable[F 0] Zᵧ) (hZᵥm : Measurable[F 0] Zᵥ)
    (hZₓ : ∀ ω, Zₓ ω ∈ Icc 0 (2 * π))
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0) (T : ℝ≥0) :
    ∃ X Y W : ℝ≥0 → Ω → ℝ,
      (∀ t, Measurable[F t] (X t)) ∧ (∀ t, Measurable[F t] (Y t)) ∧ (∀ t, Measurable[F t] (W t)) ∧
      (∀ ω, Continuous (X · ω)) ∧ (∀ ω, Continuous (Y · ω)) ∧ (∀ ω, Continuous (W · ω)) ∧
      (∀ ω t, X t ω ∈ Icc 0 (2 * π)) ∧
      (∀ ω, X 0 ω = Zₓ ω) ∧ (∀ ω, Y 0 ω = Zᵧ ω) ∧ (∀ ω, W 0 ω = Zᵥ ω) ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, (∀ u ≤ t, Y u ω ∈ Icc ε (2*π-ε)) →
        noCollisionTime (fun u => X u ω) t ∧ noCollisionTime (fun u => Y u ω) t ∧
        X t ω = Zₓ ω - Real.sqrt q * B t ω + ∫ u in (0 : ℝ)..t, twoDx q μ l r (X u.toNNReal ω) (Y u.toNNReal ω) ∧
        Y t ω = Zᵧ ω + Real.sqrt q * B t ω + ∫ u in (0 : ℝ)..t, twoDy q μ l r (X u.toNNReal ω) (Y u.toNNReal ω) ∧
        W t ω = Zᵥ ω - Real.sqrt q * B t ω + ∫ u in (0 : ℝ)..t, twoDW q μ l r (X u.toNNReal ω) (Y u.toNNReal ω) := by
  let c (y : ℝ) := Real.cot (GapPath.clampE ε y/2)
  let L := 1 / (2 * Real.sin (ε / 2)^2)
  have hc : Continuous c := by
    have he : c = GapPath.gDrift 1 0 ε := by funext y; simp [c,GapPath.gDrift]
    rw [he]
    exact GapPath.continuous_gDrift (by norm_num) hε hεπ
  have hM (y : ℝ) : |c y| ≤ Real.cot (ε / 2) :=
    GapPath.abs_cot_half_le_of_mem hε hεπ (GapPath.clampE_mem hεπ.le y)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLip (y z : ℝ) : |c y-c z| ≤ L* |y-z| := by
    have h := (GapPath.lipschitzWith_gDrift (a := 1) (m := 0) (by norm_num) hε hεπ).dist_le_mul y z
    rw [Real.coe_toNNReal _ (by positivity)] at h
    simpa only [GapPath.gDrift,c,L,Real.dist_eq,one_mul,sub_zero] using h
  obtain ⟨X,Y,hXm,hYm,hXc,hYc,hXI,hX₀,hY₀,hEq⟩ :=
    exists_one_sided_pair (μ := μ) (l := l) hq hr hZₓm hZᵧm hZₓ hnull hB hBc hB₀ hc hM hL hLip T
  let α := r/(r+2)
  let W (t : ℝ≥0) (ω : Ω) := Zᵥ ω + α*(X t ω-Zₓ ω) - (1-α)*Real.sqrt q*B t ω +
    (1-α)*q*μ*t - (1-α)*(l/2)*(∫ u in (0 : ℝ)..t, c (Y u.toNNReal ω))
  have hWm (t : ℝ≥0) : Measurable[F t] (W t) := by
    exact ((((hZᵥm.mono (F.mono zero_le) le_rfl).add
      (measurable_const.mul ((hXm t).sub (hZₓm.mono (F.mono zero_le) le_rfl)))).sub
        (measurable_const.mul (hB.2.1 t))).add measurable_const).sub
      (measurable_const.mul (measurable_adapted_integral hYm hYc hc t))
  have hWc (ω : Ω) : Continuous (W · ω) := by
    exact (((continuous_const.add (continuous_const.mul ((hXc ω).sub continuous_const))).sub
        (continuous_const.mul (hBc ω))).add (continuous_const.mul NNReal.continuous_coe)).sub
      (continuous_const.mul (continuous_adapted_integral hYc hc ω))
  have hW₀ (ω : Ω) : W 0 ω = Zᵥ ω := by
    simp [W,hX₀,hB₀]
  refine ⟨X,Y,W,hXm,hYm,hWm,hXc,hYc,hWc,hXI,hX₀,hY₀,hW₀,?_⟩
  filter_upwards [hEq] with ω hw t ht hY
  have hY' : ∀ u ∈ Icc 0 (t : ℝ), Y u.toNNReal ω ∈ Icc ε (2*π-ε) := fun u hu =>
    hY u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
  have hYInt : IntervalIntegrable (fun u : ℝ => Real.cot (Y u.toNNReal ω/2)) volume 0 t := by
    refine ((GapPath.lipschitzOnWith_cot_half hε hεπ).continuousOn.comp
      ((hYc ω).comp continuous_real_toNNReal).continuousOn hY').intervalIntegrable_of_Icc t.2
  have hYn : noCollisionTime (fun u => Y u ω) t := by
    refine ⟨?_,?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact ⟨hε.trans_le (hY' u hu).1,by linarith [(hY' u hu).2]⟩
    · have hh : ContinuousOn (fun u : ℝ => (Y u.toNNReal ω)⁻¹) (Icc 0 (t : ℝ)) :=
        ((hYc ω).comp continuous_real_toNNReal).continuousOn.inv₀
          (fun u hu => (hε.trans_le (hY' u hu).1).ne')
      exact hh.intervalIntegrable_of_Icc t.2
    · have hh : ContinuousOn (fun u : ℝ => (2*π-Y u.toNNReal ω)⁻¹) (Icc 0 (t : ℝ)) := by
        apply ContinuousOn.inv₀
        · exact continuousOn_const.sub ((hYc ω).comp continuous_real_toNNReal).continuousOn
        · intro u hu
          change 2*π - Y u.toNNReal ω ≠ 0
          linarith [(hY' u hu).2]
      exact hh.intervalIntegrable_of_Icc t.2
  have hI : (∫ u in (0 : ℝ)..t, c (Y u.toNNReal ω)) = cotInt (fun u => Y u ω) t := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hu
    exact congrArg (fun z => Real.cot (z/2)) (GapPath.clampE_of_mem (hY' u hu))
  obtain ⟨hxeq,hyeq⟩ := hw.2 t ht
  rw [hI] at hxeq hyeq
  have hXInt := GapContraction.intervalIntegrable_cot (hXc ω) (hw.1 t)
  have hdx : (∫ u in (0 : ℝ)..t, twoDx q μ l r (X u.toNNReal ω) (Y u.toNNReal ω)) =
      q*μ*t+(1+r/2)*cotInt (fun u => X u ω) t-l/2*cotInt (fun u => Y u ω) t := by
    unfold twoDx cotInt
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.add (hXInt.const_mul _)) (hYInt.const_mul _),
      intervalIntegral.integral_add intervalIntegrable_const (hXInt.const_mul _),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    simp [mul_comm]
  have hdy : (∫ u in (0 : ℝ)..t, twoDy q μ l r (X u.toNNReal ω) (Y u.toNNReal ω)) =
      -(q*μ*t)+(1+l/2)*cotInt (fun u => Y u ω) t-r/2*cotInt (fun u => X u ω) t := by
    unfold twoDy cotInt
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.add (hYInt.const_mul _)) (hXInt.const_mul _),
      intervalIntegral.integral_add intervalIntegrable_const (hYInt.const_mul _),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    simp [mul_comm] <;> ring
  have hdw : (∫ u in (0 : ℝ)..t, twoDW q μ l r (X u.toNNReal ω) (Y u.toNNReal ω)) =
      q*μ*t+r/2*cotInt (fun u => X u ω) t-l/2*cotInt (fun u => Y u ω) t := by
    unfold twoDW cotInt
    rw [intervalIntegral.integral_add (intervalIntegrable_const.sub (hYInt.const_mul _)) (hXInt.const_mul _),
      intervalIntegral.integral_sub intervalIntegrable_const (hYInt.const_mul _),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    simp [mul_comm] <;> ring
  refine ⟨hw.1 t,hYn,by rw [hxeq,hdx]; ring,by rw [hyeq,hdy]; ring,?_⟩
  unfold W
  rw [hI,hxeq,hdw]
  have ha : α*(1+r/2) = r/2 := by
    dsimp [α]
    have h : r+2 ≠ 0 := by linarith
    field_simp
    ring
  linear_combination cotInt (fun u => X u ω) t * ha

end IGBlueprint.Lib.N21_1Pair
