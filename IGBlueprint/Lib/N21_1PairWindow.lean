import IGBlueprint.Lib.N21_1PairCompare

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- If both larger gaps stay in a compact interior interval, the two solutions
have a locally Lipschitz dependence on their initial state in the original
clock. The smaller gap may reach an admissible collision. The corrected second
difference cancels the singular cotangent of the smaller gap. -/
theorem compare_one_sided_window {T ε l r : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) (hεπ : ε < π)
    (hr : -2 < r) {x₁ x₂ y₁ y₂ : ℝ → ℝ}
    (hxc₁ : Continuous x₁) (hxc₂ : Continuous x₂) (hyc₁ : Continuous y₁) (hyc₂ : Continuous y₂)
    (hx : ∀ᵐ t ∂volume, t ∈ Icc 0 T → x₁ t ∈ Ioo 0 (2 * π) ∧ x₂ t ∈ Ioo 0 (2 * π))
    (hy : ∀ t ∈ Icc 0 T, y₁ t ∈ Icc ε (2 * π - ε) ∧ y₂ t ∈ Icc ε (2 * π - ε))
    (hI : IntervalIntegrable (fun t => Real.cot (x₁ t / 2) - Real.cot (x₂ t / 2)) volume 0 T)
    (hJ : IntervalIntegrable (fun t => Real.cot (y₁ t / 2) - Real.cot (y₂ t / 2)) volume 0 T)
    (hDx : ∀ t ∈ Icc 0 T, x₁ t - x₂ t = x₁ 0 - x₂ 0 +
      ∫ u in (0 : ℝ)..t, ((1 + r / 2) * (Real.cot (x₁ u / 2) - Real.cot (x₂ u / 2)) -
        l / 2 * (Real.cot (y₁ u / 2) - Real.cot (y₂ u / 2))))
    (hDy : ∀ t ∈ Icc 0 T, y₁ t - y₂ t = y₁ 0 - y₂ 0 +
      ∫ u in (0 : ℝ)..t, ((1 + l / 2) * (Real.cot (y₁ u / 2) - Real.cot (y₂ u / 2)) -
        r / 2 * (Real.cot (x₁ u / 2) - Real.cot (x₂ u / 2)))) :
    ∃ K > 0, ∀ t ∈ Icc 0 T,
      |x₁ t - x₂ t| + |y₁ t - y₂ t + r / (r + 2) * (x₁ t - x₂ t)| ≤
        (|x₁ 0 - x₂ 0| + |y₁ 0 - y₂ 0 + r / (r + 2) * (x₁ 0 - x₂ 0)|) * Real.exp (K * t) := by
  let α := r / (r + 2)
  let p := 1 + r / 2
  let β := 1 + l / 2 - α * (l / 2)
  let C := 1 / (2 * Real.sin (ε / 2) ^ 2)
  let K := (1 + |l / 2| + |β|) * (1 + C) * (1 + |α|)
  let I (u : ℝ) := Real.cot (x₁ u / 2) - Real.cot (x₂ u / 2)
  let J (u : ℝ) := Real.cot (y₁ u / 2) - Real.cot (y₂ u / 2)
  let d := x₁ - x₂
  let e (u : ℝ) := y₁ u - y₂ u + α * d u
  let f (u : ℝ) := p * I u
  let g (u : ℝ) := -(l / 2) * J u
  let k (u : ℝ) := β * J u
  have hp : 0 < p := by dsimp [p]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hd : Continuous d := hxc₁.sub hxc₂
  have he : Continuous e := (hyc₁.sub hyc₂).add (continuous_const.mul hd)
  have hf : IntervalIntegrable f volume 0 T := hI.const_mul _
  have hg : IntervalIntegrable g volume 0 T := hJ.const_mul _
  have hk : IntervalIntegrable k volume 0 T := hJ.const_mul _
  have hsub : ∀ t ∈ Icc 0 T, ∀ F : ℝ → ℝ, IntervalIntegrable F volume 0 T → IntervalIntegrable F volume 0 t :=
    fun t ht F hF => hF.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have hdx (t : ℝ) (ht : t ∈ Icc 0 T) : d t = d 0 + ∫ u in (0 : ℝ)..t, (f u + g u) := by
    change x₁ t - x₂ t = x₁ 0 - x₂ 0 + _
    rw [hDx t ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro u _
    dsimp [f,g,I,J,p]
    ring
  have hα : α * p = r / 2 := by
    dsimp [α,p]
    have h : r + 2 ≠ 0 := by linarith
    field_simp
    ring
  have heq (t : ℝ) (ht : t ∈ Icc 0 T) : e t = e 0 + ∫ u in (0 : ℝ)..t, k u := by
    dsimp only [e]
    rw [hDy t ht, hdx t ht]
    have h1 : (∫ u in (0 : ℝ)..t, ((1 + l / 2) * J u - r / 2 * I u)) =
        (1 + l / 2) * (∫ u in (0 : ℝ)..t, J u) - r / 2 * ∫ u in (0 : ℝ)..t, I u := by
      rw [intervalIntegral.integral_sub ((hsub t ht _ hJ).const_mul _) ((hsub t ht _ hI).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change y₁ 0 - y₂ 0 + (∫ u in (0 : ℝ)..t, ((1 + l / 2) * J u - r / 2 * I u)) +
      α * (d 0 + ∫ u in (0 : ℝ)..t, (f u + g u)) = _
    rw [h1, intervalIntegral.integral_add (hsub t ht _ hf) (hsub t ht _ hg)]
    simp only [f, g, k, intervalIntegral.integral_const_mul]
    dsimp [β]
    linear_combination (∫ u in (0 : ℝ)..t, I u) * hα
  have hsign : ∀ᵐ u ∂volume, u ∈ Icc 0 T → d u * f u ≤ 0 := hx.mono fun u hu ht => by
    obtain ⟨h1,h2⟩ := hu ht
    change (x₁ u - x₂ u) * (p * (Real.cot (x₁ u / 2) - Real.cot (x₂ u / 2))) ≤ 0
    rcases le_total (x₁ u) (x₂ u) with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h)
        (mul_nonneg hp.le (sub_nonneg.2 (GapPath.antitoneOn_cot_half' h1 h2 h)))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h)
        (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.2 (GapPath.antitoneOn_cot_half' h2 h1 h)))
  have hLip : ∀ᵐ u ∂volume, u ∈ Icc 0 T → |g u| + |k u| ≤ K * (|d u| + |e u|) := by
    refine ae_of_all _ fun u hu => ?_
    obtain ⟨h1,h2⟩ := hy u hu
    have hJb : |J u| ≤ C * |y₁ u - y₂ u| := by
      have hh := (GapPath.lipschitzOnWith_cot_half hε hεπ).dist_le_mul _ h1 _ h2
      simp only [Real.dist_eq] at hh
      change |J u| ≤ (↑C.toNNReal : ℝ) * |y₁ u - y₂ u| at hh
      rwa [Real.coe_toNNReal _ hC] at hh
    have hY : |y₁ u - y₂ u| ≤ |e u| + |α| * |d u| := by
      rw [show y₁ u - y₂ u = e u - α * d u by dsimp [e]; ring]
      exact (abs_sub _ _).trans_eq (by rw [abs_mul])
    have hD : |e u| + |α| * |d u| ≤ (1 + |α|) * (|d u| + |e u|) := by
      nlinarith [abs_nonneg (d u), abs_nonneg (e u), abs_nonneg α]
    simp only [g, k, abs_mul, abs_neg]
    calc
      _ = (|l / 2| + |β|) * |J u| := by ring
      _ ≤ (1 + |l / 2| + |β|) * ((1 + C) * ((1 + |α|) * (|d u| + |e u|))) := by
        apply mul_le_mul (by linarith) ?_ (abs_nonneg _) (by positivity)
        exact (hJb.trans (mul_le_mul_of_nonneg_left (hY.trans hD) hC)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = K * (|d u| + |e u|) := by dsimp [K]; ring
  exact ⟨K,hK,pair_window_comparison hT hK hd he hf hg hk hdx heq hsign hLip⟩

end IGBlueprint.Lib.N21_1Pair
