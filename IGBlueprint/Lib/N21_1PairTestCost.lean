import IGBlueprint.Lib.N21_1PairCostBounds

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW

/-- A bounded Lipschitz test supported at bounded widths is Lipschitz for
the weighted comparison cost uniformly over all positive widths. Large
width costs cannot be small if one of the two states is in the support. -/
theorem test_difference_le_cost {l r : ℝ} (hl : -2 < l) (hr : -2 < r) (w : Wts r l)
    {ψ : ℝ × (ℝ × ℝ) → ℝ} {Lip : ℝ≥0} (hψ : LipschitzWith Lip ψ)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 1 ≤ A)
    (hψb : ∀ v, |ψ v| ≤ M)
    (hψsupp : ∀ v : ℝ × (ℝ × ℝ), A < v.1+v.2.1 → ψ v = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x₁ x₂ y₁ y₂ W₁ W₂ : ℝ, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y₁ → 0 ≤ y₂ →
      0 < pS x₁ x₂ y₁ y₂ →
      |ψ (x₁,(y₁,W₁))-ψ (x₂,(y₂,W₂))| ≤ C * w.D (pS x₁ x₂ y₁ y₂)
        (((x₁+x₂)/2)/pS x₁ x₂ y₁ y₂) |x₁-x₂| |y₁-y₂| |W₁-W₂| := by
  let c := min w.mw w.η
  let K := max ((Lip:ℝ)*(2*A)^w.α) (2*M)
  have hc : 0 < c := lt_min (w.mw_pos hr hl) w.hη
  have hα : 0 < w.α := by linarith [w.hc,w.hcα]
  have hK₂ : 2*M ≤ K := le_max_right _ _
  have hK : 0 ≤ K := (mul_nonneg (by norm_num) hM).trans (le_max_right _ _)
  refine ⟨K/c,div_nonneg hK hc.le,fun x₁ x₂ y₁ y₂ W₁ W₂ hx₁ hx₂ hy₁ hy₂ hS => ?_⟩
  let S := pS x₁ x₂ y₁ y₂
  let d := |x₁-x₂|+|y₁-y₂|+|W₁-W₂|
  let v := (x₁,(y₁,W₁))
  let v' := (x₂,(y₂,W₂))
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hu : ((x₁+x₂)/2)/S ∈ Icc 0 1 := by
    refine ⟨div_nonneg (by positivity) hS.le,(div_le_one hS).2 ?_⟩
    dsimp [S,pS]
    linarith
  have hcD := (weighted_cost_bounds hl hr w hS hu (abs_nonneg (x₁-x₂))
    (abs_nonneg (y₁-y₂)) (abs_nonneg (W₁-W₂))).1
  have hψD : |ψ v-ψ v'| ≤ K*S^(-w.α)*d := by
    by_cases hS' : S ≤ 2*A
    · have hLip := hψ.dist_le_mul v v'
      have hdist : ‖v-v'‖ ≤ d := by
        rw [Prod.norm_def,Prod.norm_def]
        dsimp [v,v',d]
        simp only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff]
        constructor
        · linarith [abs_nonneg (y₁-y₂),abs_nonneg (W₁-W₂)]
        · constructor <;> linarith [abs_nonneg (x₁-x₂),abs_nonneg (y₁-y₂),abs_nonneg (W₁-W₂)]
      have hlip' : |ψ v-ψ v'| ≤ (Lip:ℝ)*‖v-v'‖ := by simpa only [dist_eq_norm,Real.norm_eq_abs] using hLip
      have hLip' := hlip'.trans (mul_le_mul_of_nonneg_left hdist Lip.2)
      have hpow : S^w.α ≤ (2*A)^w.α := Real.rpow_le_rpow hS.le hS' hα.le
      have hSp : 0 < S^w.α := Real.rpow_pos_of_pos hS _
      have hK' : (Lip:ℝ)*S^w.α ≤ K :=
        (mul_le_mul_of_nonneg_left hpow Lip.2).trans (le_max_left _ _)
      have hcoef : (Lip:ℝ) ≤ K*S^(-w.α) := by
        rw [Real.rpow_neg hS.le,← div_eq_mul_inv]
        exact (le_div_iff₀ hSp).2 hK'
      exact hLip'.trans (mul_le_mul_of_nonneg_right hcoef hd)
    · have hlarge : 2*A < S := lt_of_not_ge hS'
      have hS1 : 1 ≤ S := by linarith
      by_cases h₁ : A < x₁+y₁
      · by_cases h₂ : A < x₂+y₂
        · rw [hψsupp v h₁,hψsupp v' h₂,sub_self,abs_zero]
          positivity
        · have hwidth : S ≤ d := by
            dsimp [S,pS,d] at *
            have hx := le_abs_self (x₁-x₂)
            have hy := le_abs_self (y₁-y₂)
            linarith [abs_nonneg (W₁-W₂),le_of_not_gt h₂,hlarge]
          have hpow : 1 ≤ S^(1-w.α) := by
            calc
              _ = (1:ℝ)^(1-w.α) := (Real.one_rpow _).symm
              _ ≤ _ := Real.rpow_le_rpow zero_le_one hS1 (sub_nonneg.2 w.hα1.le)
          have hsd : 1 ≤ S^(-w.α)*d := by
            have he : S^(-w.α)*S = S^(1-w.α) := by
              calc
                _ = S^(-w.α)*S^(1:ℝ) := by rw [Real.rpow_one]
                _ = _ := by rw [← Real.rpow_add hS] <;> congr 1 <;> ring
            exact hpow.trans ((congrArg (fun x => x) he.symm).le.trans
              (mul_le_mul_of_nonneg_left hwidth (Real.rpow_nonneg hS.le _)))
          have htest := (abs_sub (ψ v) (ψ v')).trans (add_le_add (hψb v) (hψb v'))
          exact (htest.trans (by linarith [hK₂] : M+M ≤ K)).trans (by nlinarith [mul_le_mul_of_nonneg_left hsd hK])
      · have hwidth : S ≤ d := by
          dsimp [S,pS,d] at *
          have hx := neg_abs_le (x₁-x₂)
          have hy := neg_abs_le (y₁-y₂)
          linarith [abs_nonneg (W₁-W₂),le_of_not_gt h₁,hlarge]
        have hpow : 1 ≤ S^(1-w.α) := by
          calc
            _ = (1:ℝ)^(1-w.α) := (Real.one_rpow _).symm
            _ ≤ _ := Real.rpow_le_rpow zero_le_one hS1 (sub_nonneg.2 w.hα1.le)
        have hsd : 1 ≤ S^(-w.α)*d := by
          have he : S^(-w.α)*S = S^(1-w.α) := by
            calc
              _ = S^(-w.α)*S^(1:ℝ) := by rw [Real.rpow_one]
              _ = _ := by rw [← Real.rpow_add hS] <;> congr 1 <;> ring
          rw [← he] at hpow
          exact hpow.trans (mul_le_mul_of_nonneg_left hwidth (Real.rpow_nonneg hS.le _))
        have htest := (abs_sub (ψ v) (ψ v')).trans (add_le_add (hψb v) (hψb v'))
        exact (htest.trans (by linarith [hK₂] : M+M ≤ K)).trans
          (by nlinarith [mul_le_mul_of_nonneg_left hsd hK])
  have he : K*S^(-w.α)*d = (K/c)*(c*S^(-w.α)*d) := by field_simp [hc.ne'] <;> ring
  rw [he] at hψD
  exact hψD.trans (mul_le_mul_of_nonneg_left hcD (div_nonneg hK hc.le))

end IGBlueprint.Lib.N21_1Pair
