import IGBlueprint.Lib.N21_1PairUniformCompare
import IGBlueprint.Lib.N21_1PairPositiveWidth

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- Uniform local dependence on the initial state for any given continuous
driving path, on a fixed horizon with initial widths at least m. The
path-dependent constants are common to all such starts, since the grid
size is chosen using only the driving path's modulus of continuity. -/
theorem exists_uniform_extended_comparison {q μ l r m : ℝ} (hl : -2 < l) (hr : -2 < r)
    (hm : 0 < m) {R : ℝ → ℝ} (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRpos : ∀ x > 0, 1/x ≤ 2/x+R x) {B : ℝ≥0 → ℝ} (hBc : Continuous B) (T : ℝ≥0) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ {X₁ X₂ Y₁ Y₂ W₁ W₂ : ℝ≥0 → ℝ},
      ExtendedPairPath q μ l r R B X₁ Y₁ W₁ T →
      ExtendedPairPath q μ l r R B X₂ Y₂ W₂ T →
      Continuous X₁ → Continuous X₂ → Continuous Y₁ → Continuous Y₂ → Continuous W₁ → Continuous W₂ →
      m ≤ X₁ 0+Y₁ 0 → m ≤ X₂ 0+Y₂ 0 →
      ‖(X₁ 0,(Y₁ 0,W₁ 0))-(X₂ 0,(Y₂ 0,W₂ 0))‖ ≤ δ →
      ∀ t ≤ T, ‖(X₁ t,(Y₁ t,W₁ t))-(X₂ t,(Y₂ t,W₂ t))‖ ≤
        C*‖(X₁ 0,(Y₁ 0,W₁ 0))-(X₂ 0,(Y₂ 0,W₂ 0))‖ := by
  obtain ⟨c,hc,hcb,hce⟩ := exists_trunc_extended_cot hR hRb (show 0 < m/16 by positivity)
  let M := (2/(m/16)+5).toNNReal
  have hcb' (y : ℝ) : |c y| ≤ (M:ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity : 0 ≤ 2/(m/16)+5)]
    exact hcb y
  let A := max |r/(r+2)| |l/(l+2)|
  have hA : 0 ≤ A := (abs_nonneg _).trans (le_max_left _ _)
  let D := m/(32*(1+A))
  have hD : 0 < D := by dsimp [D]; positivity
  have hDsmall : D*(1+A) = m/32 := by
    dsimp [D]
    have hn : 1+A ≠ 0 := by linarith
    field_simp
  let h (n : ℕ) : ℝ≥0 := T/(n+1:ℕ)
  let cost (p η a : ℝ) : ℝ :=
    let M' := D+η*a
    M'+|p/(p+2)| *(M'+Real.sqrt (2*(p+2)*a))
  let K₁ := extendedDriftBound q μ l r M
  let K₂ := extendedDriftBound q (-μ) r l M
  have hcostc (p η : ℝ) : Continuous (cost p η) :=
    (continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)).add
        (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))))
  have hcost0 (p η : ℝ) (hp : |p/(p+2)| ≤ A) : cost p η 0 < m/8 := by
    have hle := mul_le_mul_of_nonneg_left (show 1+|p/(p+2)| ≤ 1+A by linarith) hD.le
    simp only [cost,mul_zero,add_zero,Real.sqrt_zero]
    rw [← show D*(1+|p/(p+2)|) = D+|p/(p+2)| *D by ring]
    linarith
  have hlim : Tendsto (fun n => (h n:ℝ)) atTop (𝓝 0) := by
    refine ((tendsto_const_div_atTop_nhds_zero_nat (T:ℝ)).comp (tendsto_add_atTop_nat 1)).congr (fun n => ?_)
    change (T:ℝ)/((n+1:ℕ):ℝ) = (h n:ℝ)
    simp only [h,NNReal.coe_div,NNReal.coe_natCast]
  have hev : ∀ᶠ n in atTop, cost r K₁ (h n) < m/8 ∧ cost l K₂ (h n) < m/8 :=
    (((hcostc r K₁).continuousAt.tendsto.comp hlim).eventually_lt_const (hcost0 r K₁ (le_max_left _ _))).and
      (((hcostc l K₂).continuousAt.tendsto.comp hlim).eventually_lt_const (hcost0 l K₂ (le_max_right _ _)))
  have hnoise := eventual_grid_noise (B := fun t => Real.sqrt q*B t) (continuous_const.mul hBc) hD T
  obtain ⟨n,hn,hn'⟩ := (hev.and hnoise).exists
  have hgrid : ((n+1:ℕ):ℝ≥0)*h n = T := mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)
  obtain ⟨C,δ,hC,hδ,hcmp⟩ := uniform_extended_comparison_grid hl hr hm hD.le hR hRb hRpos hc hcb' hce
    (h n) (n+1) hn.1 hn.2
  refine ⟨C,δ,hC,hδ,?_⟩
  intro X₁ X₂ Y₁ Y₂ W₁ W₂ hp₁ hp₂ hx₁ hx₂ hy₁ hy₂ hw₁ hw₂ hm₁ hm₂ hd t ht
  have hnoise' (j : ℕ) (hj : j < n+1) (s : ℝ≥0) (hs : s ≤ h n) :
      |Real.sqrt q*(B ((j:ℝ≥0)*h n+s)-B ((j:ℝ≥0)*h n))| ≤ D := by
    simpa only [← mul_sub,h] using hn' j hj s hs
  exact hcmp hnoise' (hgrid ▸ hp₁) (hgrid ▸ hp₂) hx₁ hx₂ hy₁ hy₂ hw₁ hw₂ hm₁ hm₂ hd t (hgrid ▸ ht)

end IGBlueprint.Lib.N21_1Pair
