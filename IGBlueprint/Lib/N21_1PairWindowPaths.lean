import IGBlueprint.Lib.N21_1PairWindow

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW

/-- Apply the one-sided comparison to the actual integrated radial pair
processes. The individual singular cotangent difference is integrable because
the large gap stays in a fixed compact interior interval and the driver
equation gives the other drift. -/
theorem PairPaths.compare_one_sided {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {q μ l r : ℝ}
    {M x₁ x₂ y₁ y₂ W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hp : PairPaths q μ l r P 𝓕 M x₁ x₂ y₁ y₂ W₁ W₂)
    (hr : -2 < r) {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) (ω : Ω) (T : ℝ≥0)
    (hx : ∀ t ≤ T, x₁ t ω < 2 * π ∧ x₂ t ω < 2 * π)
    (hy : ∀ t ≤ T, y₁ t ω ∈ Icc ε (2 * π - ε) ∧ y₂ t ω ∈ Icc ε (2 * π - ε)) :
    ∃ K > 0, ∀ t ≤ T,
      |x₁ t ω - x₂ t ω| + |y₁ t ω - y₂ t ω + r / (r + 2) * (x₁ t ω - x₂ t ω)| ≤
        (|x₁ 0 ω - x₂ 0 ω| + |y₁ 0 ω - y₂ 0 ω + r / (r + 2) * (x₁ 0 ω - x₂ 0 ω)|) *
          Real.exp (K * (t : ℝ)) := by
  let X₁ := rp x₁ ω
  let X₂ := rp x₂ ω
  let Y₁ := rp y₁ ω
  let Y₂ := rp y₂ ω
  have hx₁c : Continuous X₁ := (hp.cont ω).2.1.comp continuous_real_toNNReal
  have hx₂c : Continuous X₂ := (hp.cont ω).2.2.1.comp continuous_real_toNNReal
  have hy₁c : Continuous Y₁ := (hp.cont ω).2.2.2.1.comp continuous_real_toNNReal
  have hy₂c : Continuous Y₂ := (hp.cont ω).2.2.2.2.1.comp continuous_real_toNNReal
  have hy' (t : ℝ) (ht : t ∈ Icc 0 (T : ℝ)) : Y₁ t ∈ Icc ε (2 * π - ε) ∧ Y₂ t ∈ Icc ε (2 * π - ε) :=
    hy t.toNNReal (Real.toNNReal_le_iff_le_coe.2 ht.2)
  have hx' : ∀ᵐ t ∂volume, t ∈ Icc 0 (T : ℝ) → X₁ t ∈ Ioo 0 (2 * π) ∧ X₂ t ∈ Ioo 0 (2 * π) := by
    have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hp.occ ω, h0] with t ho hne ht
    have hpos := lt_of_le_of_ne ht.1 (Ne.symm hne)
    obtain ⟨hn₁, hn₂, -, -⟩ := ho hpos
    obtain ⟨h₁,h₂,-,-⟩ := hp.nonneg t.toNNReal ω
    obtain ⟨h₁',h₂'⟩ := hx t.toNNReal (Real.toNNReal_le_iff_le_coe.2 ht.2)
    exact ⟨⟨lt_of_le_of_ne h₁ (Ne.symm hn₁), h₁'⟩, ⟨lt_of_le_of_ne h₂ (Ne.symm hn₂), h₂'⟩⟩
  let I (t : ℝ) := Real.cot (X₁ t / 2) - Real.cot (X₂ t / 2)
  let J (t : ℝ) := Real.cot (Y₁ t / 2) - Real.cot (Y₂ t / 2)
  have hLip := GapPath.lipschitzOnWith_cot_half hε hεπ
  have hJc : ContinuousOn J (Icc 0 (T : ℝ)) :=
    (hLip.continuousOn.comp hy₁c.continuousOn (fun t ht => (hy' t ht).1)).sub
      (hLip.continuousOn.comp hy₂c.continuousOn (fun t ht => (hy' t ht).2))
  have hJ : IntervalIntegrable J volume 0 T := hJc.intervalIntegrable_of_Icc T.2
  have hF : IntervalIntegrable (fun u => twoDx q μ l r (X₁ u) (Y₁ u) -
      twoDx q μ l r (X₂ u) (Y₂ u)) volume 0 T :=
    (hp.int ω T T.2).1.sub (hp.int ω T T.2).2.1
  have hp' : 1 + r / 2 ≠ 0 := by linarith
  have hI : IntervalIntegrable I volume 0 T := by
    have heq : I = fun u => (twoDx q μ l r (X₁ u) (Y₁ u) - twoDx q μ l r (X₂ u) (Y₂ u) +
        l / 2 * J u) / (1 + r / 2) := by
      funext u
      apply (eq_div_iff hp').2
      dsimp [I,J,twoDx]
      ring
    rw [heq]
    exact (hF.add (hJ.const_mul _)).div_const _
  have hdx (t : ℝ) (ht : t ∈ Icc 0 (T : ℝ)) :
      X₁ t - X₂ t = X₁ 0 - X₂ 0 + ∫ u in (0 : ℝ)..t, ((1 + r / 2) * I u - l / 2 * J u) := by
    simp only [X₁,X₂,rp,Real.toNNReal_zero]
    rw [hp.x₁_eq, hp.x₂_eq, Real.coe_toNNReal _ ht.1]
    have h1 := (hp.int ω t ht.1).1
    have h2 := (hp.int ω t ht.1).2.1
    have hh : (∫ u in (0 : ℝ)..t, ((1 + r / 2) * I u - l / 2 * J u)) =
        (∫ u in (0 : ℝ)..t, twoDx q μ l r (X₁ u) (Y₁ u)) -
          ∫ u in (0 : ℝ)..t, twoDx q μ l r (X₂ u) (Y₂ u) := by
      rw [← intervalIntegral.integral_sub h1 h2]
      apply intervalIntegral.integral_congr
      intro u _
      dsimp [I,J,twoDx]
      ring
    rw [hh]
    ring
  have hdy (t : ℝ) (ht : t ∈ Icc 0 (T : ℝ)) :
      Y₁ t - Y₂ t = Y₁ 0 - Y₂ 0 + ∫ u in (0 : ℝ)..t, ((1 + l / 2) * J u - r / 2 * I u) := by
    simp only [Y₁,Y₂,rp,Real.toNNReal_zero]
    rw [hp.y₁_eq, hp.y₂_eq, Real.coe_toNNReal _ ht.1]
    have h1 := (hp.int ω t ht.1).2.2.1
    have h2 := (hp.int ω t ht.1).2.2.2.1
    have hh : (∫ u in (0 : ℝ)..t, ((1 + l / 2) * J u - r / 2 * I u)) =
        (∫ u in (0 : ℝ)..t, twoDy q μ l r (X₁ u) (Y₁ u)) -
          ∫ u in (0 : ℝ)..t, twoDy q μ l r (X₂ u) (Y₂ u) := by
      rw [← intervalIntegral.integral_sub h1 h2]
      apply intervalIntegral.integral_congr
      intro u _
      dsimp [I,J,twoDy]
      ring
    rw [hh]
    ring
  obtain ⟨K,hK,hcomp⟩ := compare_one_sided_window T.2 hε hεπ hr hx₁c hx₂c hy₁c hy₂c hx' hy' hI hJ hdx hdy
  refine ⟨K,hK,fun t ht => ?_⟩
  simpa only [X₁, X₂, Y₁, Y₂, rp, Real.toNNReal_coe, Real.toNNReal_zero] using
    hcomp t ⟨t.2, NNReal.coe_le_coe.2 ht⟩

end IGBlueprint.Lib.N21_1Pair
