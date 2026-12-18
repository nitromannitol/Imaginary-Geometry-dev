import IGBlueprint.Lib.N21_1PairMarkedValidity
import IGBlueprint.Lib.N21_1PairMarkedReflect

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- For two positive-width extended solutions, one sufficiently fine
common time grid gives a uniform bound on their distance throughout the
whole horizon. The cutoff and the constants do not depend on the
individual initial states, provided their width is at least m and their
initial distance is sufficiently small. -/
theorem uniform_marked_comparison_grid {ι : Type*} [Fintype ι] {q μ l r m D : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r)
    (hm : 0 < m) (hD : 0 ≤ D)
    {R c : ℝ → ℝ} {L M : ℝ≥0} (dr : MarkedPairDrifts ι)
    (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5) (hRpos : ∀ x > 0, 1/x ≤ 2/x+R x)
    (hc : LipschitzWith L c) (hcb : ∀ y, |c y| ≤ (M:ℝ))
    (hce : ∀ y ≥ m/16, c y = 2/y+R y)
    (h : ℝ≥0) (N : ℕ)
    (hsmall₁ : let A := D+markedDriftBound dr q μ l r M*h
      A+|r/(r+2)| *(A+Real.sqrt (2*(r+2)*(h:ℝ))) < m/8)
    (hsmall₂ : let A := D+markedDriftBound dr.reflect q (-μ) r l M*h
      A+|l/(l+2)| *(A+Real.sqrt (2*(l+2)*(h:ℝ))) < m/8) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ {B : Angle} {V₁ V₂ : ℝ≥0 → MarkedPairState ι},
      (∀ n < N, ∀ s ≤ h, |Real.sqrt q*(B ((n:ℝ≥0)*h+s)-B ((n:ℝ≥0)*h))| ≤ D) →
      MarkedPairPath q μ l r R dr B V₁ ((N:ℝ≥0)*h) →
      MarkedPairPath q μ l r R dr B V₂ ((N:ℝ≥0)*h) →
      Continuous V₁ → Continuous V₂ →
      m ≤ (V₁ 0).1+(V₁ 0).2.1 → m ≤ (V₂ 0).1+(V₂ 0).2.1 →
      ‖V₁ 0-V₂ 0‖ ≤ δ →
      ∀ t ≤ (N:ℝ≥0)*h, ‖V₁ t-V₂ t‖ ≤ C*‖V₁ 0-V₂ 0‖ := by
  obtain ⟨C₁,hC₁,hcmp₁⟩ := marked_left_comparison (q := q) (μ := μ) (l := l) (dr := dr) hr hR hRb hc hcb hce h
  obtain ⟨C₂,hC₂,hcmp₂⟩ := marked_left_comparison (q := q) (μ := -μ) (l := r) (dr := dr.reflect) hl hR hRb hc hcb hce h
  let A := max 1 (max C₁ C₂)
  have hA : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := zero_lt_one.trans_le hA
  let C := A^N
  let δ := m/(4*C)
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨C,δ,hC,hδ,?_⟩
  intro B V₁ V₂ hnoise hp₁ hp₂ hv₁ hv₂ hm₁ hm₂ hd₀
  let X₁ (t : ℝ≥0) := (V₁ t).1
  let X₂ (t : ℝ≥0) := (V₂ t).1
  let Y₁ (t : ℝ≥0) := (V₁ t).2.1
  let Y₂ (t : ℝ≥0) := (V₂ t).2.1
  let d (t : ℝ≥0) := ‖V₁ t-V₂ t‖
  have hd (t : ℝ≥0) : 0 ≤ d t := norm_nonneg _
  have hwmin (t : ℝ≥0) (ht : t ≤ (N:ℝ≥0)*h) : m ≤ X₁ t+Y₁ t :=
    hm₁.trans (hp₁.width_growth hq hv₁ hR.continuous hRpos t ht).2
  have hstep (n : ℕ) (hn : n < N) (hnear : d ((n:ℝ≥0)*h) ≤ m/4) :
      ∀ s ≤ h, d ((n:ℝ≥0)*h+s) ≤ A*d ((n:ℝ≥0)*h) := by
    let a : ℝ≥0 := (n:ℝ≥0)*h
    have hgrid : a+h ≤ (N:ℝ≥0)*h := by
      rw [show a+h = ((n+1:ℕ):ℝ≥0)*h by simp [a,Nat.cast_add,add_mul]]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.succ_le_of_lt hn)) zero_le
    have ha : a ≤ (N:ℝ≥0)*h := (le_self_add : a ≤ a+h).trans hgrid
    have hp₁' := hp₁.shift hq hgrid hv₁ hR.continuous
    have hp₂' := hp₂.shift hq hgrid hv₂ hR.continuous
    have hnear' : |X₁ a-X₂ a| ≤ m/4 ∧ |Y₁ a-Y₂ a| ≤ m/4 := by
      change ‖V₁ a-V₂ a‖ ≤ m/4 at hnear
      have hh := norm_prod_le_iff.1 hnear
      exact ⟨hh.1,(norm_prod_le_iff.1 hh.2).1⟩
    have hwidth := hwmin a ha
    by_cases hy : m/2 ≤ Y₁ a
    · have hY₁ : (m/2)/2 ≤ Y₁ (a+0) := by simpa only [add_zero] using (show (m/2)/2 ≤ Y₁ a by linarith)
      have hY₂ : (m/2)/2 ≤ Y₂ (a+0) := by simp only [add_zero]; linarith [(abs_le.1 hnear'.2).2]
      have hce' : ∀ y ≥ (m/2)/8, c y = 2/y+R y := fun y hy => hce y (by linarith)
      have hsmall₁' : let A := D+markedDriftBound dr q μ l r M*h
        A+|r/(r+2)| *(A+Real.sqrt (2*(r+2)*(h:ℝ))) < (m/2)/4 := by simpa only [div_div,show (2:ℝ)*4 = 8 by norm_num] using hsmall₁
      have hY₁' := hp₁'.left_window hq hr (show 0 < m/2 by positivity) M.2 hD hR.continuous hc.continuous hRb hcb hce'
        (hv₁.comp (continuous_const.add continuous_id)) hY₁ (hnoise n hn) hsmall₁'
      have hY₂' := hp₂'.left_window hq hr (show 0 < m/2 by positivity) M.2 hD hR.continuous hc.continuous hRb hcb hce'
        (hv₂.comp (continuous_const.add continuous_id)) hY₂ (hnoise n hn) hsmall₁'
      intro s hs
      have hh := hcmp₁ hp₁' hp₂' (hv₁.comp (continuous_const.add continuous_id)) (hv₂.comp (continuous_const.add continuous_id))
        (fun t ht => by linarith [hY₁' t ht]) (fun t ht => by linarith [hY₂' t ht]) s hs
      change d (a+s) ≤ C₁*d (a+0) at hh
      rw [add_zero] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right ((le_max_left C₁ C₂).trans (le_max_right 1 _)) (hd a))
    · have hX₁ : (m/2)/2 ≤ X₁ (a+0) := by simp only [add_zero]; linarith [le_of_not_ge hy]
      have hX₂ : (m/2)/2 ≤ X₂ (a+0) := by simp only [add_zero]; linarith [le_of_not_ge hy,(abs_le.1 hnear'.1).2]
      have hce' : ∀ y ≥ (m/2)/8, c y = 2/y+R y := fun y hy => hce y (by linarith)
      have hsmall₂' : let A := D+markedDriftBound dr.reflect q (-μ) r l M*h
        A+|l/(l+2)| *(A+Real.sqrt (2*(l+2)*(h:ℝ))) < (m/2)/4 := by simpa only [div_div,show (2:ℝ)*4 = 8 by norm_num] using hsmall₂
      have hnoise' (s : ℝ≥0) (hs : s ≤ h) : |Real.sqrt q*(-(B (a+s)-B a))| ≤ D := by
        simpa only [mul_neg,abs_neg,a] using hnoise n hn s hs
      have hX₁' := hp₁'.reflect.left_window hq hl (show 0 < m/2 by positivity) M.2 hD hR.continuous hc.continuous hRb hcb hce'
        (continuous_markedReflectState.comp (hv₁.comp (continuous_const.add continuous_id))) hX₁ hnoise' hsmall₂'
      have hX₂' := hp₂'.reflect.left_window hq hl (show 0 < m/2 by positivity) M.2 hD hR.continuous hc.continuous hRb hcb hce'
        (continuous_markedReflectState.comp (hv₂.comp (continuous_const.add continuous_id))) hX₂ hnoise' hsmall₂'
      intro s hs
      have hh := hcmp₂ hp₁'.reflect hp₂'.reflect
        (continuous_markedReflectState.comp (hv₁.comp (continuous_const.add continuous_id)))
        (continuous_markedReflectState.comp (hv₂.comp (continuous_const.add continuous_id)))
        (fun t ht => by linarith [hX₁' t ht]) (fun t ht => by linarith [hX₂' t ht]) s hs
      change ‖markedReflectState (V₁ (a+s))-markedReflectState (V₂ (a+s))‖ ≤
        C₂*‖markedReflectState (V₁ (a+0))-markedReflectState (V₂ (a+0))‖ at hh
      rw [markedReflectState_norm_sub,markedReflectState_norm_sub,add_zero] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right ((le_max_right C₁ C₂).trans (le_max_right 1 _)) (hd a))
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
