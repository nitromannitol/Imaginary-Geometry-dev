import IGBlueprint.Lib.N21_1PairMarkedRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW

variable {ι : Type*} [Fintype ι]

/-- Generator constant enlarged by the bounded Lipschitz regular terms. -/
def markedK (q μ l r : ℝ) (dr : MarkedPairDrifts ι) : ℝ :=
  extendedK q μ l r+(dr.Ldriver:ℝ)+(Fintype.card ι:ℝ)*(dr.Lmarks:ℝ)+(dr.Mdriver:ℝ)

def markedPcB (q μ l r : ℝ) (dr : MarkedPairDrifts ι) : ℝ :=
  extendedPcB q μ l r+7*(dr.Mdriver:ℝ)+2*(Fintype.card ι:ℝ)*(dr.Mmarks:ℝ)

theorem markedK_nonneg (q μ l r : ℝ) (dr : MarkedPairDrifts ι) : 0 ≤ markedK q μ l r dr := by
  unfold markedK
  have := extendedK_nonneg q μ l r
  positivity

theorem markedPcB_nonneg (q μ l r : ℝ) (dr : MarkedPairDrifts ι) : 0 ≤ markedPcB q μ l r dr := by
  unfold markedPcB
  have := extendedPcB_nonneg q μ l r
  positivity

theorem markedLz_nonneg (v w : MarkedPairState ι) : 0 ≤ markedLz v w :=
  add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem marked_cond {q μ l r : ℝ} (w : Wts r l) {R : ℝ → ℝ}
    (hRb : ∀ x, |R x| ≤ 5) (hR : LipschitzWith 51 R) (dr : MarkedPairDrifts ι) :
    ∃ δ > 0, ∀ v v' : MarkedPairState ι, 0 < v.1 → 0 < v'.1 → 0 < v.2.1 → 0 < v'.2.1 →
      |v.1-v'.1|+|v.2.1-v'.2.1| ≤ δ*pS v.1 v'.1 v.2.1 v'.2.1 →
      w.Cond (markedK q μ l r dr) (pS v.1 v'.1 v.2.1 v'.2.1) (markedWidthD q μ l r R v v')
        ((v.1+v'.1)/2) (markedMeanD q μ l r R dr v v')
        |v.1-v'.1| |v.2.1-v'.2.1| (markedLz v v')
        (sgnDens (v.1-v'.1) (markedDx q μ l r R dr v-markedDx q μ l r R dr v'))
        (sgnDens (v.2.1-v'.2.1) (markedDy q μ l r R dr v-markedDy q μ l r R dr v'))
        (markedLzD q μ l r R dr v v') (1/(v.1*v'.1)) (1/(v.2.1*v'.2.1)) := by
  obtain ⟨δ,hδ,h⟩ := cond_extended_marked_pair (q := q) (μ := μ) w hRb hR dr.driver_lip dr.marks_lip dr.Mdriver.2 dr.driver_bound
  refine ⟨δ,hδ,fun v v' hx hx' hy hy' hs => ?_⟩
  have hh := h v v' hx hx' hy hy' hs
  have hm : markedMeanD q μ l r R dr v v' = extendedμ q μ l r R v.1 v'.1 v.2.1 v'.2.1+(dr.driver v+dr.driver v')/2 := by
    unfold markedMeanD markedDx extendedμ; ring
  have hdx : markedDx q μ l r R dr v-markedDx q μ l r R dr v' =
      extendedDx q μ l r R v.1 v.2.1-extendedDx q μ l r R v'.1 v'.2.1+(dr.driver v-dr.driver v') := by
    unfold markedDx; ring
  have hdy : markedDy q μ l r R dr v-markedDy q μ l r R dr v' =
      extendedDy q μ l r R v.1 v.2.1-extendedDy q μ l r R v'.1 v'.2.1-(dr.driver v-dr.driver v') := by
    unfold markedDy; ring
  have hdw : markedDW q μ l r R dr v-markedDW q μ l r R dr v' =
      extendedDW q μ l r R v.1 v.2.1-extendedDW q μ l r R v'.1 v'.2.1+(dr.driver v-dr.driver v') := by
    unfold markedDW; ring
  rw [hm,hdx,hdy]
  unfold markedLzD
  rw [hdw]
  exact hh

/-- Variation domination for the complete marked system, with additional
bounded errors for the scalar regular drift and the finite other angles. -/
theorem marked_gs_le {q μ l r : ℝ} {R : ℝ → ℝ} (hRb : ∀ x, |R x| ≤ 5) (dr : MarkedPairDrifts ι)
    (v w : MarkedPairState ι) (hx : 0 < v.1) (hx' : 0 < w.1) (hy : 0 < v.2.1) (hy' : 0 < w.2.1) :
    |markedWidthD q μ l r R v w|+|markedMeanD q μ l r R dr v w|+
      |sgnDens (v.1-w.1) (markedDx q μ l r R dr v-markedDx q μ l r R dr w)|+
      |sgnDens (v.2.1-w.2.1) (markedDy q μ l r R dr v-markedDy q μ l r R dr w)|+
      |markedLzD q μ l r R dr v w| ≤
      pcA l r * markedWidthD q μ l r R v w+markedPcB q μ l r dr := by
  classical
  have hbase := extended_gs_le (q := q) (μ := μ) (l := l) (r := r) hRb v.2.2.1 w.2.2.1 hx hx' hy hy'
  have hF := (abs_sub (dr.driver v) (dr.driver w)).trans (add_le_add (dr.driver_bound v) (dr.driver_bound w))
  have hFmean : |(dr.driver v+dr.driver w)/2| ≤ (dr.Mdriver:ℝ) := by
    rw [abs_div,abs_two,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (abs_add_le _ _).trans (by linarith [dr.driver_bound v,dr.driver_bound w])
  have hab (d a b : ℝ) : |sgnDens d (a+b)| ≤ |sgnDens d a|+|b| := by
    have he : sgnDens d (a+b)=sgnDens d a+sgnDens d b := by unfold sgnDens; ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add (le_refl _) (abs_sgnDens_le _ _))
  have hX := hab (v.1-w.1) (extendedDx q μ l r R v.1 v.2.1-extendedDx q μ l r R w.1 w.2.1) (dr.driver v-dr.driver w)
  have hY := hab (v.2.1-w.2.1) (extendedDy q μ l r R v.1 v.2.1-extendedDy q μ l r R w.1 w.2.1) (-(dr.driver v-dr.driver w))
  rw [abs_neg] at hY
  have hW := hab (v.2.2.1-w.2.2.1) (extendedDW q μ l r R v.1 v.2.1-extendedDW q μ l r R w.1 w.2.1) (dr.driver v-dr.driver w)
  have hG (u : MarkedPairState ι) (i : ι) : |dr.marks u i| ≤ (dr.Mmarks:ℝ) := by
    have hb : |dr.marks u i| ≤ ‖dr.marks u‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (dr.marks u) i
    exact hb.trans (dr.marks_bound u)
  have hsum : |∑ i, sgnDens (v.2.2.2 i-w.2.2.2 i) (dr.marks v i-dr.marks w i)| ≤
      2*(Fintype.card ι:ℝ)*(dr.Mmarks:ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : ι, 2*(dr.Mmarks:ℝ) := Finset.sum_le_sum fun i _ =>
        (abs_sgnDens_le _ _).trans ((abs_sub _ _).trans (by linarith [hG v i,hG w i]))
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
  have hmean : |markedMeanD q μ l r R dr v w| ≤ |extendedμ q μ l r R v.1 w.1 v.2.1 w.2.1|+(dr.Mdriver:ℝ) := by
    have he : markedMeanD q μ l r R dr v w = extendedμ q μ l r R v.1 w.1 v.2.1 w.2.1+(dr.driver v+dr.driver w)/2 := by
      unfold markedMeanD markedDx extendedμ; ring
    rw [he]; exact (abs_add_le _ _).trans (add_le_add (le_refl _) hFmean)
  have heX : markedDx q μ l r R dr v-markedDx q μ l r R dr w =
      extendedDx q μ l r R v.1 v.2.1-extendedDx q μ l r R w.1 w.2.1+(dr.driver v-dr.driver w) := by unfold markedDx; ring
  have heY : markedDy q μ l r R dr v-markedDy q μ l r R dr w =
      extendedDy q μ l r R v.1 v.2.1-extendedDy q μ l r R w.1 w.2.1+(-(dr.driver v-dr.driver w)) := by unfold markedDy; ring
  have heW : markedDW q μ l r R dr v-markedDW q μ l r R dr w =
      extendedDW q μ l r R v.1 v.2.1-extendedDW q μ l r R w.1 w.2.1+(dr.driver v-dr.driver w) := by unfold markedDW; ring
  unfold markedLzD markedWidthD markedPcB
  rw [heX,heY,heW]
  have hZ := abs_add_le (sgnDens (v.2.2.1-w.2.2.1)
    (extendedDW q μ l r R v.1 v.2.1-extendedDW q μ l r R w.1 w.2.1+(dr.driver v-dr.driver w)))
    (∑ i, sgnDens (v.2.2.2 i-w.2.2.2 i) (dr.marks v i-dr.marks w i))
  linarith

end IGBlueprint.Lib.N21_1Pair
