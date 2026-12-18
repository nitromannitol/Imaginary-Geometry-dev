import IGBlueprint.Lib.N21_1PairActualWindow
import IGBlueprint.Lib.N21_1PairAgreement
import IGBlueprint.Lib.N21_1PairGridStep

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

theorem norm_reflectPair_sub (v w : ℝ × (ℝ × ℝ)) :
    ‖reflectPair v-reflectPair w‖ = ‖v-w‖ := by
  simp only [reflectPair,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,
    neg_sub_neg,abs_sub_comm w.2.2 v.2.2]
  ac_rfl

/-- For two positive-width extended solutions, one sufficiently fine
common time grid gives a uniform bound on their distance throughout the
whole horizon. The cutoff and the constants do not depend on the
individual initial states, provided their width is at least m and their
initial distance is sufficiently small. -/
theorem uniform_extended_comparison_grid {q μ l r m D : ℝ} (hl : -2 < l) (hr : -2 < r)
    (hm : 0 < m) (hD : 0 ≤ D)
    {R c : ℝ → ℝ} {L M : ℝ≥0}
    (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5) (hRpos : ∀ x > 0, 1/x ≤ 2/x+R x)
    (hc : LipschitzWith L c) (hcb : ∀ y, |c y| ≤ (M:ℝ))
    (hce : ∀ y ≥ m/16, c y = 2/y+R y)
    (h : ℝ≥0) (N : ℕ)
    (hsmall₁ : let A := D+extendedDriftBound q μ l r M*h
      A+|r/(r+2)| *(A+Real.sqrt (2*(r+2)*(h:ℝ))) < m/8)
    (hsmall₂ : let A := D+extendedDriftBound q (-μ) r l M*h
      A+|l/(l+2)| *(A+Real.sqrt (2*(l+2)*(h:ℝ))) < m/8) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ {B X₁ X₂ Y₁ Y₂ W₁ W₂ : ℝ≥0 → ℝ},
      (∀ n < N, ∀ s ≤ h, |Real.sqrt q*(B ((n:ℝ≥0)*h+s)-B ((n:ℝ≥0)*h))| ≤ D) →
      ExtendedPairPath q μ l r R B X₁ Y₁ W₁ ((N:ℝ≥0)*h) →
      ExtendedPairPath q μ l r R B X₂ Y₂ W₂ ((N:ℝ≥0)*h) →
      Continuous X₁ → Continuous X₂ → Continuous Y₁ → Continuous Y₂ → Continuous W₁ → Continuous W₂ →
      m ≤ X₁ 0+Y₁ 0 → m ≤ X₂ 0+Y₂ 0 →
      ‖(X₁ 0,(Y₁ 0,W₁ 0))-(X₂ 0,(Y₂ 0,W₂ 0))‖ ≤ δ →
      ∀ t ≤ (N:ℝ≥0)*h, ‖(X₁ t,(Y₁ t,W₁ t))-(X₂ t,(Y₂ t,W₂ t))‖ ≤
        C*‖(X₁ 0,(Y₁ 0,W₁ 0))-(X₂ 0,(Y₂ 0,W₂ 0))‖ := by
  obtain ⟨C₁,K₁,hC₁,hK₁,hcmp₁⟩ := extended_left_comparison (q := q) (μ := μ) (l := l) hr hR hc hce
  obtain ⟨C₂,K₂,hC₂,hK₂,hcmp₂⟩ := extended_left_comparison (q := q) (μ := -μ) (l := r) hl hR hc hce
  let A := max 1 (max (C₁*Real.exp (K₁*h)) (C₂*Real.exp (K₂*h)))
  have hA : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := zero_lt_one.trans_le hA
  let C := A^N
  let δ := m/(4*C)
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨C,δ,hC,hδ,?_⟩
  intro B X₁ X₂ Y₁ Y₂ W₁ W₂ hnoise hp₁ hp₂ hx₁ hx₂ hy₁ hy₂ hw₁ hw₂ hm₁ hm₂ hd₀
  let V₁ (t : ℝ≥0) := (X₁ t,(Y₁ t,W₁ t))
  let V₂ (t : ℝ≥0) := (X₂ t,(Y₂ t,W₂ t))
  let d (t : ℝ≥0) := ‖V₁ t-V₂ t‖
  have hd (t : ℝ≥0) : 0 ≤ d t := norm_nonneg _
  have hwmin (t : ℝ≥0) (ht : t ≤ (N:ℝ≥0)*h) : m ≤ X₁ t+Y₁ t :=
    hm₁.trans (hp₁.width_growth hx₁ hy₁ hR.continuous hRpos t ht).2
  have hstep (n : ℕ) (hn : n < N) (hnear : d ((n:ℝ≥0)*h) ≤ m/4) :
      ∀ s ≤ h, d ((n:ℝ≥0)*h+s) ≤ A*d ((n:ℝ≥0)*h) := by
    let a : ℝ≥0 := (n:ℝ≥0)*h
    have hgrid : a+h ≤ (N:ℝ≥0)*h := by
      rw [show a+h = ((n+1:ℕ):ℝ≥0)*h by simp [a,Nat.cast_add,add_mul]]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.succ_le_of_lt hn)) zero_le
    have ha : a ≤ (N:ℝ≥0)*h := (le_self_add : a ≤ a+h).trans hgrid
    have hp₁' := hp₁.shift hgrid hx₁ hy₁ hR.continuous
    have hp₂' := hp₂.shift hgrid hx₂ hy₂ hR.continuous
    have hnear' : |X₁ a-X₂ a| ≤ m/4 ∧ |Y₁ a-Y₂ a| ≤ m/4 := by
      change ‖V₁ a-V₂ a‖ ≤ m/4 at hnear
      have hh := norm_prod_le_iff.1 hnear
      exact ⟨hh.1,(norm_prod_le_iff.1 hh.2).1⟩
    have hwidth := hwmin a ha
    by_cases hy : m/2 ≤ Y₁ a
    · have hY₁ : (m/2)/2 ≤ Y₁ (a+0) := by simpa only [add_zero] using (show (m/2)/2 ≤ Y₁ a by linarith)
      have hY₂ : (m/2)/2 ≤ Y₂ (a+0) := by simp only [add_zero]; linarith [(abs_le.1 hnear'.2).2]
      have hce' : ∀ y ≥ (m/2)/8, c y = 2/y+R y := fun y hy => hce y (by linarith)
      have hsmall₁' : let A := D+extendedDriftBound q μ l r M*h
        A+|r/(r+2)| *(A+Real.sqrt (2*(r+2)*(h:ℝ))) < (m/2)/4 := by simpa only [div_div,show (2:ℝ)*4 = 8 by norm_num] using hsmall₁
      have hY₁' := hp₁'.left_window hr (show 0 < m/2 by positivity) M.2 hD hR.continuous hc.continuous hRb hcb hce'
        (hx₁.comp (continuous_const.add continuous_id)) (hy₁.comp (continuous_const.add continuous_id)) hY₁ (hnoise n hn) hsmall₁'
      have hY₂' := hp₂'.left_window hr (show 0 < m/2 by positivity) M.2 hD hR.continuous hc.continuous hRb hcb hce'
        (hx₂.comp (continuous_const.add continuous_id)) (hy₂.comp (continuous_const.add continuous_id)) hY₂ (hnoise n hn) hsmall₁'
      intro s hs
      have hh := hcmp₁ hp₁' hp₂' (hx₁.comp (continuous_const.add continuous_id)) (hx₂.comp (continuous_const.add continuous_id))
        (hy₁.comp (continuous_const.add continuous_id)) (hy₂.comp (continuous_const.add continuous_id))
        (hw₁.comp (continuous_const.add continuous_id)) (hw₂.comp (continuous_const.add continuous_id))
        (fun t ht => by linarith [hY₁' t ht]) (fun t ht => by linarith [hY₂' t ht]) s hs
      change d (a+s) ≤ C₁*d (a+0)*Real.exp (K₁*s) at hh
      rw [add_zero] at hh
      have hcoef : C₁*Real.exp (K₁*s) ≤ A := ((mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs) hK₁.le)) hC₁.le).trans
        (le_max_left _ _)).trans (le_max_right _ _)
      exact hh.trans (by rw [mul_comm C₁ (d a),mul_assoc,mul_comm (d a)]; exact mul_le_mul_of_nonneg_right hcoef (hd a))
    · have hX₁ : (m/2)/2 ≤ X₁ (a+0) := by simp only [add_zero]; linarith [le_of_not_ge hy]
      have hX₂ : (m/2)/2 ≤ X₂ (a+0) := by simp only [add_zero]; linarith [le_of_not_ge hy,(abs_le.1 hnear'.1).2]
      have hce' : ∀ y ≥ (m/2)/8, c y = 2/y+R y := fun y hy => hce y (by linarith)
      have hsmall₂' : let A := D+extendedDriftBound q (-μ) r l M*h
        A+|l/(l+2)| *(A+Real.sqrt (2*(l+2)*(h:ℝ))) < (m/2)/4 := by simpa only [div_div,show (2:ℝ)*4 = 8 by norm_num] using hsmall₂
      have hnoise' (s : ℝ≥0) (hs : s ≤ h) : |Real.sqrt q*(-(B (a+s)-B a))| ≤ D := by
        simpa only [mul_neg,abs_neg,a] using hnoise n hn s hs
      have hX₁' := hp₁'.reflect.left_window hl (show 0 < m/2 by positivity) M.2 hD hR.continuous hc.continuous hRb hcb hce'
        (hy₁.comp (continuous_const.add continuous_id)) (hx₁.comp (continuous_const.add continuous_id)) hX₁ hnoise' hsmall₂'
      have hX₂' := hp₂'.reflect.left_window hl (show 0 < m/2 by positivity) M.2 hD hR.continuous hc.continuous hRb hcb hce'
        (hy₂.comp (continuous_const.add continuous_id)) (hx₂.comp (continuous_const.add continuous_id)) hX₂ hnoise' hsmall₂'
      intro s hs
      have hh := hcmp₂ hp₁'.reflect hp₂'.reflect (hy₁.comp (continuous_const.add continuous_id)) (hy₂.comp (continuous_const.add continuous_id))
        (hx₁.comp (continuous_const.add continuous_id)) (hx₂.comp (continuous_const.add continuous_id))
        (hw₁.comp (continuous_const.add continuous_id)).neg (hw₂.comp (continuous_const.add continuous_id)).neg
        (fun t ht => by linarith [hX₁' t ht]) (fun t ht => by linarith [hX₂' t ht]) s hs
      change ‖reflectPair (V₁ (a+s))-reflectPair (V₂ (a+s))‖ ≤ C₂*‖reflectPair (V₁ (a+0))-reflectPair (V₂ (a+0))‖*Real.exp (K₂*s) at hh
      rw [norm_reflectPair_sub,norm_reflectPair_sub,add_zero] at hh
      change d (a+s) ≤ C₂*d a*Real.exp (K₂*s) at hh
      have hcoef : C₂*Real.exp (K₂*s) ≤ A := ((mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs) hK₂.le)) hC₂.le).trans
        (le_max_right _ _)).trans (le_max_right _ _)
      exact hh.trans (by rw [mul_comm C₂ (d a),mul_assoc,mul_comm (d a)]; exact mul_le_mul_of_nonneg_right hcoef (hd a))
  have hind (n : ℕ) (hn : n ≤ N) : ∀ t ≤ (n:ℝ≥0)*h, d t ≤ A^n*d 0 := by
    induction n with
    | zero =>
      intro t ht
      have ht0 : t = 0 := le_antisymm (by simpa using ht) zero_le
      simp [ht0]
    | succ n ih =>
      let a : ℝ≥0 := (n:ℝ≥0)*h
      have hprev := ih (Nat.le_of_succ_le hn)
      intro t ht
      have hAmono : A^n ≤ A^(n+1) := pow_le_pow_right₀ hA (Nat.le_succ n)
      by_cases hta : t ≤ a
      · exact (hprev t hta).trans (mul_le_mul_of_nonneg_right hAmono (hd 0))
      · have hat := le_of_not_ge hta
        have hth : t-a ≤ h := tsub_le_iff_right.2 (by simpa [a,Nat.cast_succ,add_mul,one_mul,add_comm] using ht)
        have hnear := hprev a le_rfl
        have hCmono : A^n ≤ C := pow_le_pow_right₀ hA (Nat.le_of_succ_le hn)
        have hnear' : d a ≤ m/4 := by
          have hh := hnear.trans (mul_le_mul_of_nonneg_right hCmono (hd 0))
          have hδ' : C*δ = m/4 := by dsimp [δ]; field_simp <;> ring
          exact hh.trans ((mul_le_mul_of_nonneg_left hd₀ hC.le).trans_eq hδ')
        have hh := hstep n (Nat.lt_of_succ_le hn) hnear' (t-a) hth
        rw [add_tsub_cancel_of_le hat] at hh
        refine hh.trans ((mul_le_mul_of_nonneg_left hnear hApos.le).trans_eq ?_)
        rw [pow_succ]
        ring
  exact hind N le_rfl

end IGBlueprint.Lib.N21_1Pair
