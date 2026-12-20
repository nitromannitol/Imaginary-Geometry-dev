import IGBlueprint.Lib.N21_1PairMarkedExpectation
import IGBlueprint.Lib.N21_1PairTestCost

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW

variable {ι : Type*} [Fintype ι]

/-- The full angle distance is bounded by the finite-dimensional state norm
times the number of angle coordinates. -/
theorem markedLz_le_norm (v w : MarkedPairState ι) :
    markedLz v w ≤ (1+(Fintype.card ι:ℝ))*‖v-w‖ := by
  classical
  have hW : |v.2.2.1-w.2.2.1| ≤ ‖v-w‖ := by
    have h := (norm_prod_le_iff.1 (le_refl ‖v-w‖)).2
    have h' := (norm_prod_le_iff.1 h).2
    exact (norm_prod_le_iff.1 h').1
  have hZ (i : ι) : |v.2.2.2 i-w.2.2.2 i| ≤ ‖v-w‖ := by
    have h := (norm_prod_le_iff.1 (le_refl ‖v-w‖)).2
    have h' := (norm_prod_le_iff.1 h).2
    have h'' := (norm_prod_le_iff.1 h').2
    have hd : |v.2.2.2 i-w.2.2.2 i| ≤ ‖v.2.2.2-w.2.2.2‖ := by
      simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (v.2.2.2-w.2.2.2) i
    exact hd.trans h''
  have hsum : (∑ i, |v.2.2.2 i-w.2.2.2 i|) ≤ (Fintype.card ι:ℝ)*‖v-w‖ := by
    calc
      _ ≤ ∑ _i : ι, ‖v-w‖ := Finset.sum_le_sum fun i _ => hZ i
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold markedLz
  linarith

theorem markedDistance_le_norm (v w : MarkedPairState ι) :
    markedDistance v w ≤ (3+(Fintype.card ι:ℝ))*‖v-w‖ := by
  have hx : |v.1-w.1| ≤ ‖v-w‖ := (norm_prod_le_iff.1 (le_refl ‖v-w‖)).1
  have hy : |v.2.1-w.2.1| ≤ ‖v-w‖ := (norm_prod_le_iff.1 (norm_prod_le_iff.1 (le_refl ‖v-w‖)).2).1
  change markedLx v w+markedLy v w+markedLz v w ≤ _
  unfold markedLx markedLy
  linarith [markedLz_le_norm v w]

theorem markedMean_div_mem {v w : MarkedPairState ι} (hv : 0 ≤ v.1 ∧ 0 ≤ v.2.1)
    (hw : 0 ≤ w.1 ∧ 0 ≤ w.2.1) (hS : 0 < markedWidth v w) :
    markedMean v w/markedWidth v w ∈ Icc 0 1 := by
  refine ⟨div_nonneg (div_nonneg (add_nonneg hv.1 hw.1) (by norm_num)) hS.le,(div_le_one hS).2 ?_⟩
  unfold markedMean markedWidth pS
  linarith [hv.2,hw.2]

theorem marked_cost_bounds {l r : ℝ} (hl : -2 < l) (hr : -2 < r) (w : Wts r l)
    {v v' : MarkedPairState ι} (hv : 0 ≤ v.1 ∧ 0 ≤ v.2.1) (hv' : 0 ≤ v'.1 ∧ 0 ≤ v'.2.1)
    (hS : 0 < markedWidth v v') :
    min w.mw w.η * (markedWidth v v')^(-w.α)*markedDistance v v' ≤ markedCost w v v' ∧
    markedCost w v v' ≤ max w.Mw w.η * (markedWidth v v')^(-w.α)*markedDistance v v' :=
  weighted_cost_bounds hl hr w hS (markedMean_div_mem hv hv' hS) (abs_nonneg _) (abs_nonneg _) (markedLz_nonneg _ _)

/-- Bounded Lipschitz tests supported at bounded widths obey a common
weighted-cost bound in the full marked state. -/
theorem marked_test_difference_le_cost {l r : ℝ} (hl : -2 < l) (hr : -2 < r) (w : Wts r l)
    {ψ : MarkedPairState ι → ℝ} {Lip : ℝ≥0} (hψ : LipschitzWith Lip ψ)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 1 ≤ A) (hψb : ∀ v, |ψ v| ≤ M)
    (hψsupp : ∀ v, A < v.1+v.2.1 → ψ v=0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v v' : MarkedPairState ι, 0 ≤ v.1 → 0 ≤ v'.1 → 0 ≤ v.2.1 → 0 ≤ v'.2.1 →
      0 < markedWidth v v' → |ψ v-ψ v'| ≤ C*markedCost w v v' := by
  let c := min w.mw w.η
  let K := max ((Lip:ℝ)*(2*A)^w.α) (2*M)
  have hc : 0 < c := lt_min (w.mw_pos hr hl) w.hη
  have hα : 0 < w.α := by linarith [w.hc,w.hcα]
  have hK : 0 ≤ K := (mul_nonneg (by norm_num) hM).trans (le_max_right _ _)
  refine ⟨K/c,div_nonneg hK hc.le,fun v v' hx hx' hy hy' hS => ?_⟩
  let S := markedWidth v v'
  let d := markedDistance v v'
  have hd : 0 ≤ d := markedDistance_nonneg _ _
  have hcost := (marked_cost_bounds hl hr w ⟨hx,hy⟩ ⟨hx',hy'⟩ hS).1
  have ht : |ψ v-ψ v'| ≤ K*S^(-w.α)*d := by
    by_cases hsmall : S ≤ 2*A
    · have hL : |ψ v-ψ v'| ≤ (Lip:ℝ)*‖v-v'‖ := by simpa only [dist_eq_norm,Real.norm_eq_abs] using hψ.dist_le_mul v v'
      have hpow : S^w.α ≤ (2*A)^w.α := Real.rpow_le_rpow hS.le hsmall hα.le
      have hK' : (Lip:ℝ)*S^w.α ≤ K := (mul_le_mul_of_nonneg_left hpow Lip.2).trans (le_max_left _ _)
      have hcoef : (Lip:ℝ) ≤ K*S^(-w.α) := by
        rw [Real.rpow_neg hS.le,← div_eq_mul_inv]
        exact (le_div_iff₀ (Real.rpow_pos_of_pos hS _)).2 hK'
      exact (hL.trans (mul_le_mul_of_nonneg_left (norm_sub_le_markedDistance _ _) Lip.2)).trans (mul_le_mul_of_nonneg_right hcoef hd)
    · have hlarge : 2*A < S := lt_of_not_ge hsmall
      have hS1 : 1 ≤ S := by linarith
      by_cases hboth : A < v.1+v.2.1 ∧ A < v'.1+v'.2.1
      · rw [hψsupp v hboth.1,hψsupp v' hboth.2,sub_self,abs_zero]
        positivity
      · push_neg at hboth
        have hsD : S ≤ d := by
          have hdiff₁ := le_abs_self (v.1-v'.1)
          have hdiff₂ := le_abs_self (v.2.1-v'.2.1)
          have hdiff₃ := neg_abs_le (v.1-v'.1)
          have hdiff₄ := neg_abs_le (v.2.1-v'.2.1)
          have hZ := markedLz_nonneg v v'
          change S ≤ markedLx v v'+markedLy v v'+markedLz v v'
          unfold markedLx markedLy
          dsimp [S,markedWidth,pS] at hlarge ⊢
          by_cases hh : A < v.1+v.2.1
          · linarith [hboth hh]
          · linarith [le_of_not_gt hh]
        have hp : 1 ≤ S^(1-w.α) := by
          calc
            _ = (1:ℝ)^(1-w.α) := (Real.one_rpow _).symm
            _ ≤ _ := Real.rpow_le_rpow zero_le_one hS1 (sub_nonneg.2 w.hα1.le)
        have he : S^(-w.α)*S=S^(1-w.α) := by
          calc
            _ = S^(-w.α)*S^(1:ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hS] <;> congr 1 <;> ring
        have hsd : 1 ≤ S^(-w.α)*d := hp.trans (he.symm.le.trans (mul_le_mul_of_nonneg_left hsD (Real.rpow_nonneg hS.le _)))
        exact ((abs_sub _ _).trans (add_le_add (hψb v) (hψb v'))).trans
          ((show M+M ≤ K by linarith [le_max_right ((Lip:ℝ)*(2*A)^w.α) (2*M)]).trans
            (by nlinarith [mul_le_mul_of_nonneg_left hsd hK]))
  have he : K*S^(-w.α)*d=(K/c)*(c*S^(-w.α)*d) := by field_simp [hc.ne'] <;> ring
  rw [he] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hcost (div_nonneg hK hc.le))

end IGBlueprint.Lib.N21_1Pair
