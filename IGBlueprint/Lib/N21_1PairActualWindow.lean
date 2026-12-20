import IGBlueprint.Lib.N21_1PairExtendedPath
import InteractingSLE.Spec.Supplement.LP4HalfBallFuture

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- The crossing criterion holds for any solution of the full extended
system, by bootstrapping through the smaller truncation threshold. Thus
the validity bound is uniform over all positive-width solutions driven by
a given path. -/
theorem ExtendedPairPath.left_window {q μ l r m M D : ℝ} {T : ℝ≥0}
    (hr : -2 < r) (hm : 0 < m) (hM : 0 ≤ M) (hD : 0 ≤ D)
    {R c : ℝ → ℝ} (hRc : Continuous R) (hcc : Continuous c)
    (hRb : ∀ x, |R x| ≤ 5) (hcb : ∀ y, |c y| ≤ M)
    (hce : ∀ y ≥ m/8, c y = 2/y+R y)
    {B X Y W : ℝ≥0 → ℝ} (h : ExtendedPairPath q μ l r R B X Y W T)
    (hXc : Continuous X) (hYc : Continuous Y) (hY0 : m/2 ≤ Y 0)
    (hnoise : ∀ t ≤ T, |Real.sqrt q*B t| ≤ D)
    (hsmall : let A := D+extendedDriftBound q μ l r M*T
      A+|r/(r+2)| *(A+Real.sqrt (2*(r+2)*(T:ℝ))) < m/4) :
    ∀ t ≤ T, m/4 ≤ Y t := by
  have hboot := LP.LP4HB.forall_le_of_bootstrap
    (g := fun u : ℝ => Y u.toNNReal) (τ := (T:ℝ)) (c := m/4) (δ := m/8)
    (hYc.comp continuous_real_toNNReal).continuousOn (by linarith)
    (by simp only [Real.toNNReal_zero]; linarith)
  have hstep (u : ℝ) (hu : u ∈ Icc 0 (T:ℝ))
      (hY : ∀ v ∈ Icc 0 u, m/8 ≤ Y v.toNNReal) : m/4 ≤ Y u.toNNReal := by
    let t := u.toNNReal
    have ht : t ≤ T := Real.toNNReal_le_iff_le_coe.2 hu.2
    have htr : (t:ℝ) = u := Real.coe_toNNReal _ hu.1
    have hY' (s : ℝ≥0) (hs : s ≤ t) : m/8 ≤ Y s := by
      have hsu : (s:ℝ) ≤ u := (NNReal.coe_le_coe.2 hs).trans_eq htr
      simpa only [Real.toNNReal_coe] using hY s ⟨s.2,hsu⟩
    have hj (s : ℝ≥0) (hs : s ≤ t) :
        (∫ v in (0:ℝ)..s, c (Y v.toNNReal)) = ∫ v in (0:ℝ)..s, 2/Y v.toNNReal+R (Y v.toNNReal) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (show 0 ≤ (s:ℝ) from s.2)] at hv
      exact hce _ (hY' _ ((Real.toNNReal_le_iff_le_coe.2 hv.2).trans hs))
    have ht' := h.restrict ht
    have he (s : ℝ≥0) (hs : s ≤ t) :
        let I := ∫ v in (0:ℝ)..s, 2/X v.toNNReal+R (X v.toNNReal)
        let J := ∫ v in (0:ℝ)..s, c (Y v.toNNReal)
        X s = X 0+Real.sqrt q*B s+q*μ*s+(1+r/2)*I-l/2*J ∧
        Y s = Y 0-Real.sqrt q*B s-q*μ*s+(1+l/2)*J-r/2*I := by
      obtain ⟨hx,hy,-⟩ := ht'.eq s hs
      dsimp only at hx hy ⊢
      rw [hj s hs]
      exact ⟨hx,hy⟩
    let K := extendedDriftBound q μ l r M
    have hK : 0 ≤ K := extendedDriftBound_nonneg hM
    have hmono : D+K*t+|r/(r+2)| *((D+K*t)+Real.sqrt (2*(r+2)*(t:ℝ))) ≤
        D+K*T+|r/(r+2)| *((D+K*T)+Real.sqrt (2*(r+2)*(T:ℝ))) := by
      have hA := add_le_add_right (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) hK) D
      have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) (by linarith : 0 ≤ 2*(r+2)))
      exact add_le_add hA (mul_le_mul_of_nonneg_left (add_le_add hA hsq) (abs_nonneg _))
    exact (extended_left_window_valid hr hm hM hD hXc hYc (h.nonneg 0 bot_le).1 hY0 hRc hcc hRb hcb
      (fun s hs => hnoise s (hs.trans ht)) ht'.intX (ht'.pos.mono fun _ hv => hv.1) he (hmono.trans_lt hsmall)
      t le_rfl).le
  intro t ht
  simpa only [Real.toNNReal_coe] using hboot hstep t ⟨t.2,NNReal.coe_le_coe.2 ht⟩

end IGBlueprint.Lib.N21_1Pair
