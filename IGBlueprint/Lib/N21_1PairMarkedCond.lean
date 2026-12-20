import IGBlueprint.Lib.N21_1PairPerturbCond

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW

/-- Two adjacent gaps, the driver, and a finite family of further lifted
force angles. -/
abbrev MarkedPairState (ι : Type*) := ℝ × (ℝ × (ℝ × (ι → ℝ)))

/-- The total ordinary coordinate distance used by the weighted estimate. -/
def markedDistance {ι : Type*} [Fintype ι] (v w : MarkedPairState ι) : ℝ :=
  |v.1-w.1|+|v.2.1-w.2.1|+(|v.2.2.1-w.2.2.1|+∑ i, |v.2.2.2 i-w.2.2.2 i|)

theorem markedDistance_nonneg {ι : Type*} [Fintype ι] (v w : MarkedPairState ι) : 0 ≤ markedDistance v w := by
  unfold markedDistance
  exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))

theorem norm_sub_le_markedDistance {ι : Type*} [Fintype ι] (v w : MarkedPairState ι) :
    ‖v-w‖ ≤ markedDistance v w := by
  classical
  have h0 : 0 ≤ ∑ i, |v.2.2.2 i-w.2.2.2 i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h : ‖v.2.2.2-w.2.2.2‖ ≤ ∑ i, |v.2.2.2 i-w.2.2.2 i| := by
    apply (pi_norm_le_iff_of_nonneg h0).2
    intro i
    simp only [Real.norm_eq_abs,Pi.sub_apply]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (v.2.2.2 j-w.2.2.2 j)) (Finset.mem_univ i)
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff,markedDistance]
  exact ⟨by linarith [abs_nonneg (v.2.1-w.2.1),abs_nonneg (v.2.2.1-w.2.2.1),h0],
    by linarith [abs_nonneg (v.1-w.1),abs_nonneg (v.2.2.1-w.2.2.1),h0],
    by linarith [abs_nonneg (v.1-w.1),abs_nonneg (v.2.1-w.2.1),h0],
    h.trans (by linarith [abs_nonneg (v.1-w.1),abs_nonneg (v.2.1-w.2.1),abs_nonneg (v.2.2.1-w.2.2.1)])⟩

/-- The full weighted generator condition for two adjacent singular
forces with an arbitrary finite family of other coordinates. The other
forces contribute a bounded Lipschitz additional driver drift F and a
Lipschitz vector drift G. Only the driver coordinate of the vector
retains the two singular terms. -/
theorem cond_extended_marked_pair {ι : Type*} [Fintype ι] {q μ l r : ℝ} (w : Wts r l)
    {R : ℝ → ℝ} (hRb : ∀ x, |R x| ≤ 5) (hR : LipschitzWith 51 R)
    {F : MarkedPairState ι → ℝ} {G : MarkedPairState ι → (ι → ℝ)}
    {LF LG : ℝ≥0} (hF : LipschitzWith LF F) (hG : LipschitzWith LG G)
    {M : ℝ} (hM : 0 ≤ M) (hFb : ∀ v, |F v| ≤ M) : ∃ δ > 0,
    ∀ v v' : MarkedPairState ι, 0 < v.1 → 0 < v'.1 → 0 < v.2.1 → 0 < v'.2.1 →
      |v.1-v'.1|+|v.2.1-v'.2.1| ≤ δ*pS v.1 v'.1 v.2.1 v'.2.1 →
      w.Cond (extendedK q μ l r+(LF:ℝ)+(Fintype.card ι:ℝ)*(LG:ℝ)+M)
        (pS v.1 v'.1 v.2.1 v'.2.1) (extendedσ q μ l r R v.1 v'.1 v.2.1 v'.2.1)
        ((v.1+v'.1)/2) (extendedμ q μ l r R v.1 v'.1 v.2.1 v'.2.1+(F v+F v')/2)
        |v.1-v'.1| |v.2.1-v'.2.1| (|v.2.2.1-v'.2.2.1|+∑ i, |v.2.2.2 i-v'.2.2.2 i|)
        (sgnDens (v.1-v'.1) (extendedDx q μ l r R v.1 v.2.1-extendedDx q μ l r R v'.1 v'.2.1+(F v-F v')))
        (sgnDens (v.2.1-v'.2.1) (extendedDy q μ l r R v.1 v.2.1-extendedDy q μ l r R v'.1 v'.2.1-(F v-F v')))
        (sgnDens (v.2.2.1-v'.2.2.1) (extendedDW q μ l r R v.1 v.2.1-extendedDW q μ l r R v'.1 v'.2.1+(F v-F v'))+
          ∑ i, sgnDens (v.2.2.2 i-v'.2.2.2 i) (G v i-G v' i))
        (1/(v.1*v'.1)) (1/(v.2.1*v'.2.1)) := by
  classical
  obtain ⟨δ,hδ,hcond⟩ := cond_extended_pair (q := q) (μ := μ) w hRb hR
  refine ⟨δ,hδ,fun v v' hx hx' hy hy' hsep => ?_⟩
  let C := (LF:ℝ)+(Fintype.card ι:ℝ)*(LG:ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD := norm_sub_le_markedDistance v v'
  have hD₀ := markedDistance_nonneg v v'
  have hFD : |F v-F v'| ≤ (LF:ℝ)*markedDistance v v' := by
    have hh := hF.dist_le_mul v v'
    simp only [dist_eq_norm,Real.norm_eq_abs] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hD LF.2)
  have hGD (i : ι) : |G v i-G v' i| ≤ (LG:ℝ)*markedDistance v v' := by
    have hh := hG.dist_le_mul v v'
    simp only [dist_eq_norm] at hh
    have hpi : |G v i-G v' i| ≤ ‖G v-G v'‖ := by
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (G v-G v') i
    exact hpi.trans (hh.trans (mul_le_mul_of_nonneg_left hD LG.2))
  have hGsum : (∑ i, sgnDens (v.2.2.2 i-v'.2.2.2 i) (G v i-G v' i)) ≤
      (Fintype.card ι:ℝ)*(LG:ℝ)*markedDistance v v' := by
    have hh : (∑ i, sgnDens (v.2.2.2 i-v'.2.2.2 i) (G v i-G v' i)) ≤
        ∑ _i : ι, (LG:ℝ)*markedDistance v v' := Finset.sum_le_sum fun i _ => (sd_le_abs _ _).trans (hGD i)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    exact hh.trans_eq (by ring)
  have hLz : |v.2.2.1-v'.2.2.1| ≤ |v.2.2.1-v'.2.2.1|+∑ i, |v.2.2.2 i-v'.2.2.2 i| :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hμ : |(F v+F v')/2| ≤ M := by
    rw [abs_div,abs_two,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (abs_add_le _ _).trans (by linarith [hFb v,hFb v'])
  have hCdom : (LF:ℝ) ≤ C := le_add_of_nonneg_right (by positivity)
  have hFC : |F v-F v'| ≤ C*markedDistance v v' := hFD.trans (mul_le_mul_of_nonneg_right hCdom hD₀)
  have ha := hcond v.1 v'.1 v.2.1 v'.2.1 v.2.2.1 v'.2.2.1 hx hx' hy hy' hsep
  have hℓx := (signed_density_add_le (v.1-v'.1)
    (extendedDx q μ l r R v.1 v.2.1-extendedDx q μ l r R v'.1 v'.2.1) (F v-F v')).trans
      (add_le_add (le_refl _) hFC)
  have hℓy : sgnDens (v.2.1-v'.2.1)
      (extendedDy q μ l r R v.1 v.2.1-extendedDy q μ l r R v'.1 v'.2.1-(F v-F v')) ≤
      sgnDens (v.2.1-v'.2.1) (extendedDy q μ l r R v.1 v.2.1-extendedDy q μ l r R v'.1 v'.2.1)+C*markedDistance v v' := by
    rw [sub_eq_add_neg]
    refine (signed_density_add_le _ _ _).trans ?_
    rw [abs_neg]
    exact add_le_add (le_refl _) hFC
  have hℓz : sgnDens (v.2.2.1-v'.2.2.1)
      (extendedDW q μ l r R v.1 v.2.1-extendedDW q μ l r R v'.1 v'.2.1+(F v-F v'))+
      (∑ i, sgnDens (v.2.2.2 i-v'.2.2.2 i) (G v i-G v' i)) ≤
      sgnDens (v.2.2.1-v'.2.2.1) (extendedDW q μ l r R v.1 v.2.1-extendedDW q μ l r R v'.1 v'.2.1)+C*markedDistance v v' := by
    have hh := add_le_add ((signed_density_add_le (v.2.2.1-v'.2.2.1)
      (extendedDW q μ l r R v.1 v.2.1-extendedDW q μ l r R v'.1 v'.2.1) (F v-F v')).trans
        (add_le_add (le_refl _) hFD)) hGsum
    exact hh.trans_eq (by dsimp [C]; ring)
  have hc := cond_add_bounded_drift w ha (extendedK_nonneg q μ l r) hC hM hLz hℓx hℓy hℓz hμ
  convert hc using 1 <;> dsimp [C] <;> ring

end IGBlueprint.Lib.N21_1Pair
