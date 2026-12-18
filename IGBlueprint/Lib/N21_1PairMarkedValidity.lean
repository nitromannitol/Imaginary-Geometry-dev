import IGBlueprint.Lib.N21_1PairMarkedWindowConvert
import IGBlueprint.Lib.N21_1PairMarkedShift
import IGBlueprint.Lib.N21_1PairActualWindow

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Uniform bound on the regular gap drift in the marked extended
window, including the other marks' scalar contribution to the driver. -/
def markedDriftBound {ι : Type*} [Fintype ι] (dr : MarkedPairDrifts ι) (q μ l r M : ℝ) : ℝ :=
  extendedDriftBound q μ l r M+(dr.Mdriver:ℝ)

theorem markedDriftBound_nonneg {ι : Type*} [Fintype ι] (dr : MarkedPairDrifts ι) {q μ l r M : ℝ}
    (hM : 0 ≤ M) : 0 ≤ markedDriftBound dr q μ l r M := add_nonneg (extendedDriftBound_nonneg hM) dr.Mdriver.2

/-- The scalar smooth primitive enlarges the deterministic oscillation
bound by at most its uniform coefficient times the elapsed time. -/
theorem markedEffectiveInput_bound {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q)
    (dr : MarkedPairDrifts ι) {B : Angle} {V : ℝ≥0 → MarkedPairState ι} {T : ℝ≥0} {D : ℝ}
    (hB : ∀ t ≤ T, |Real.sqrt q*B t| ≤ D) :
    ∀ t ≤ T, |Real.sqrt q*markedEffectiveInput q dr B V t| ≤ D+(dr.Mdriver:ℝ)*T := by
  intro t ht
  have hi : |∫ u in (0:ℝ)..t, dr.driver (V u.toNNReal)| ≤ (dr.Mdriver:ℝ)*t := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t:ℝ))
      (f := fun u => dr.driver (V u.toNNReal)) (C := (dr.Mdriver:ℝ))
      (fun u _ => by simpa only [Real.norm_eq_abs] using dr.driver_bound (V u.toNNReal))
    simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg (show 0 ≤ (t:ℝ) from t.2)] using hh
  unfold markedEffectiveInput
  rw [mul_add,mul_div_cancel₀ _ (Real.sqrt_pos.2 hq).ne']
  exact (abs_add_le _ _).trans (add_le_add (hB t ht) (hi.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) dr.Mdriver.2)))

/-- The deterministic large-gap validity bound for a raw marked window
is precisely the existing scalar pair crossing bound with the smooth
oscillation contribution included. -/
theorem marked_left_window_valid {ι : Type*} [Fintype ι] {T : ℝ≥0} {q μ l r m M D : ℝ}
    (hq : 0 < q) (hr : -2 < r) (hm : 0 < m) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (dr : MarkedPairDrifts ι) {rem c : ℝ → ℝ} (hRc : Continuous rem) (hcc : Continuous c)
    (hRb : ∀ x, |rem x| ≤ 5) (hcb : ∀ y, |c y| ≤ M)
    {B : Angle} {V : ℝ≥0 → MarkedPairState ι} (hV : Continuous V)
    (hX₀ : 0 ≤ (V 0).1) (hY₀ : m/2 ≤ (V 0).2.1)
    (hnoise : ∀ t ≤ T, |Real.sqrt q*B t| ≤ D)
    (hXi : IntervalIntegrable (fun u : ℝ => ((V u.toNNReal).1)⁻¹) volume 0 T)
    (hXp : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)), 0 < (V u.toNNReal).1)
    (he : ∀ t ≤ T,
      (V t).1 = (V 0).1+Real.sqrt q*B t+(r+2)*(∫ u in (0:ℝ)..t, ((V u.toNNReal).1)⁻¹)+
        ∫ u in (0:ℝ)..t, markedLeftG q μ l r rem c dr (V u.toNNReal) ∧
      (V t).2 = (V 0).2+B t • markedLeftNoise ι q+
        (∫ u in (0:ℝ)..t, ((V u.toNNReal).1)⁻¹) • markedLeftSingular ι r+
        ∫ u in (0:ℝ)..t, markedLeftH q μ l r rem c dr (V u.toNNReal))
    (hsmall : let A := D+markedDriftBound dr q μ l r M*T
      A+|r/(r+2)| *(A+Real.sqrt (2*(r+2)*(T:ℝ))) < m/4) :
    ∀ t ≤ T, m/4 < (V t).2.1 := by
  let D' := D+(dr.Mdriver:ℝ)*T
  have hD' : 0 ≤ D' := by dsimp [D']; positivity
  have hsmall' : let A := D'+extendedDriftBound q μ l r M*T
      A+|r/(r+2)| *(A+Real.sqrt (2*(r+2)*(T:ℝ))) < m/4 := by
    dsimp only at hsmall ⊢
    have heq : D'+extendedDriftBound q μ l r M*T = D+markedDriftBound dr q μ l r M*T := by
      dsimp [D',markedDriftBound]; ring
    rwa [heq]
  have hEq (t : ℝ≥0) (ht : t ≤ T) :
      let I := ∫ u in (0:ℝ)..t, 2/(V u.toNNReal).1+rem (V u.toNNReal).1
      let J := ∫ u in (0:ℝ)..t, c (V u.toNNReal).2.1
      (V t).1=(V 0).1+Real.sqrt q*markedEffectiveInput q dr B V t+q*μ*t+(1+r/2)*I-l/2*J ∧
      (V t).2.1=(V 0).2.1-Real.sqrt q*markedEffectiveInput q dr B V t-q*μ*t+(1+l/2)*J-r/2*I := by
    have hi : IntervalIntegrable (fun u : ℝ => ((V u.toNNReal).1)⁻¹) volume 0 t := hXi.mono_set (by
      rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2),uIcc_of_le (show 0 ≤ (T:ℝ) from T.2)]
      exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht))
    obtain ⟨hx,hy,-⟩ := (marked_left_equations_iff dr hRc hcc hV hi (B t)).1 (he t ht)
    dsimp only at hx hy ⊢
    unfold markedEffectiveInput
    rw [mul_add,mul_div_cancel₀ _ (Real.sqrt_pos.2 hq).ne']
    exact ⟨by rw [hx]; ring,by rw [hy]; ring⟩
  exact extended_left_window_valid hr hm hM hD' hV.fst hV.snd.fst hX₀ hY₀ hRc hcc hRb hcb
    (markedEffectiveInput_bound hq dr hnoise) hXi hXp hEq hsmall'

/-- Every actual marked pair has the same crossing criterion, uniformly
over its additional coordinates. -/
theorem MarkedPairPath.left_window {ι : Type*} [Fintype ι] {q μ l r m M D : ℝ} {T : ℝ≥0}
    (hq : 0 < q) (hr : -2 < r) (hm : 0 < m) (hM : 0 ≤ M) (hD : 0 ≤ D)
    {rem c : ℝ → ℝ} {dr : MarkedPairDrifts ι} (hRc : Continuous rem) (hcc : Continuous c)
    (hRb : ∀ x, |rem x| ≤ 5) (hcb : ∀ y, |c y| ≤ M) (hce : ∀ y ≥ m/8, c y=2/y+rem y)
    {B : Angle} {V : ℝ≥0 → MarkedPairState ι} (h : MarkedPairPath q μ l r rem dr B V T)
    (hV : Continuous V) (hY₀ : m/2 ≤ (V 0).2.1)
    (hnoise : ∀ t ≤ T, |Real.sqrt q*B t| ≤ D)
    (hsmall : let A := D+markedDriftBound dr q μ l r M*T
      A+|r/(r+2)| *(A+Real.sqrt (2*(r+2)*(T:ℝ))) < m/4) :
    ∀ t ≤ T, m/4 ≤ (V t).2.1 := by
  let D' := D+(dr.Mdriver:ℝ)*T
  have hD' : 0 ≤ D' := by dsimp [D']; positivity
  have hsmall' : let A := D'+extendedDriftBound q μ l r M*T
      A+|r/(r+2)| *(A+Real.sqrt (2*(r+2)*(T:ℝ))) < m/4 := by
    dsimp only at hsmall ⊢
    have heq : D'+extendedDriftBound q μ l r M*T = D+markedDriftBound dr q μ l r M*T := by
      dsimp [D',markedDriftBound]; ring
    rwa [heq]
  have hE : ExtendedPairPath q μ l r rem (markedEffectiveInput q dr B V)
      (fun t => (V t).1) (fun t => (V t).2.1) (fun t => (V t).2.2.1) T := h.toExtendedPairPath hq
  exact hE.left_window hr hm hM hD' hRc hcc hRb hcb hce hV.fst hV.snd.fst hY₀
    (markedEffectiveInput_bound hq dr hnoise) hsmall'

end IGBlueprint.Lib.N21_1Pair
