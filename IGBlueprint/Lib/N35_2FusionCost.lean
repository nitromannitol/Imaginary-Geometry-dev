import IGBlueprint.Lib.N35_2FusionDrift
import IGBlueprint.Lib.N35_2LyapunovBound

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.LbMean

def fusionDerivativeConstant (p l : ℝ) : ℝ :=
  2*Real.exp (2*π*|l|)*(2*π)^p

def fusionCost (a : CircleWord) (p l : ℝ) : ℝ :=
  fusionDerivativeConstant p l / 2 * (∑ i : a.Idx, |a.ρ i|) * ((2*π)^(1-p)/(1-p))

/-- The perturbed last-gap generator has a uniformly bounded integrated
excess over the strictly negative one-force generator. -/
theorem integrated_fusion_generator {q μ p l ε : ℝ} {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q μ a B) (hlife : r.life = ⊤) {j : a.Idx} (hj : ∀ i, i ≤ j)
    (hq : 0 < q) (hc : -2 < a.total) (hp : 0 < p) (hp' : p < 1)
    (hl : q*l = 2*(q*μ)) (hrel : q*(-p) = -4*(1+a.total/2))
    (hε : 0 < ε) (T : ℝ≥0) (hS : ∀ t ≤ T, ε ≤ r.gap a j t) :
    (∫ u in (0:ℝ)..(T:ℝ), ψF (-l) (-p) (2*π-r.gap a j u.toNNReal)*lastGapDrift q μ a r j u+
      q/2*(-dψF (-l) (-p) (2*π-r.gap a j u.toNNReal))) ≤ -g0C q l*(T:ℝ)+fusionCost a p l := by
  let S := fun u : ℝ => r.gap a j u.toNNReal
  let h1 := fun y : ℝ => ψF (-l) (-p) (2*π-y)
  let h2 := fun y : ℝ => -dψF (-l) (-p) (2*π-y)
  let C := fusionDerivativeConstant p l
  let w := fun u : ℝ => (max ε (S u))^(-p)
  let cost := fun i u => (C/2*|a.ρ i|)*(w u*gapDecrease r a i j u)
  have hC : 0 ≤ C := by dsimp [C,fusionDerivativeConstant]; positivity
  have hL := downLy (b2 := ε) hq (by linarith : 0 ≤ 1+a.total/2) hl hrel (by linarith : -1 < -p) (by linarith : -p ≤ 1) hε
  have hSc : Continuous S := (passive_gap_of_global hs hlife j).1.comp continuous_real_toNNReal
  have hband (u : ℝ) (hu : u ∈ Icc 0 (T:ℝ)) : S u ∈ Icc ε (2*π) := by
    have h := (ordered_cut_iff a r u.toNNReal).1 (hs.2 u.toNNReal (by simp [hlife])).1
    exact ⟨hS _ (Real.toNNReal_le_iff_le_coe.2 hu.2), (h.2 j).2⟩
  have h1c : ContinuousOn h1 VR := fun y hy => (hL.hd2 y hy).continuousAt.continuousWithinAt
  have h2c : ContinuousOn h2 VR := by
    have hdiff : ContDiffOn ℝ 1 h1 VR := (contDiffOn_ψF (-l) (-p)).comp (contDiff_const.sub contDiff_id).contDiffOn (fun _ hy => hy)
    have hh := hdiff.continuousOn_deriv_of_isOpen hL.hV (by norm_num : (1:WithTop ℕ∞) ≤ 1)
    exact hh.congr (fun y hy => (hL.hd2 y hy).deriv.symm)
  have hmaps : MapsTo S (uIcc 0 (T:ℝ)) VR := fun u hu => hL.hR (hband u (by rwa [uIcc_of_le T.coe_nonneg] at hu))
  have hid := intervalIntegrable_lastGapDrift hs hlife j T
  have hi1 := hid.continuousOn_mul (h1c.comp hSc.continuousOn hmaps)
  have hi2 : IntervalIntegrable (fun u => h2 (S u)) volume 0 T := (h2c.comp hSc.continuousOn hmaps).intervalIntegrable
  have hw : Continuous w := (continuous_const.max hSc).rpow_const fun u => Or.inl (ne_of_gt (hε.trans_le (le_max_left _ _)))
  have hicost (i : a.Idx) : IntervalIntegrable (cost i) volume 0 T :=
    ((intervalIntegrable_gapDecrease hs hlife i j T).continuousOn_mul hw.continuousOn).const_mul _
  have hisum : IntervalIntegrable (fun u => ∑ i, cost i u) volume 0 T := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum univ (fun i _ => hicost i)
  have hpoint : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)),
      h1 (S u)*lastGapDrift q μ a r j u+q/2*h2 (S u) ≤ -g0C q l+∑ i, cost i u := by
    have hAE : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)), ∀ i, 0 ≤ gapDecrease r a i j u :=
      ae_all_iff.2 (fun i => ae_gapDecrease_nonneg hs hlife (hj i) T)
    filter_upwards [hAE,ae_restrict_mem measurableSet_Icc] with u hu humem
    have hb := hband u humem
    have hder := reflected_lyapunov_derivative_bound (l := l) hp (hε.trans_le hb.1) hb.2
    have hw' : w u = (S u)^(-p) := by simp [w,max_eq_right hb.1]
    have hder' : |h1 (S u)| ≤ C*w u := by rw [hw']; exact hder
    have hgen := hL.hgen _ hb
    have hvar : h1 (S u)*lastVariation a r j u ≤ ∑ i, cost i u := by
      unfold lastVariation
      rw [←mul_assoc,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      calc _ = ((h1 (S u)*a.ρ i)/2)*gapDecrease r a i j u := by ring
           _ ≤ ((C*w u*|a.ρ i|)/2)*gapDecrease r a i j u := by
             apply mul_le_mul_of_nonneg_right _ (hu i)
             apply div_le_div_of_nonneg_right _ (by norm_num)
             calc _ ≤ |h1 (S u)*a.ρ i| := le_abs_self _
                  _ = _ := abs_mul _ _
                  _ ≤ _ := mul_le_mul_of_nonneg_right hder' (abs_nonneg _)
           _ = cost i u := by dsimp [cost]; ring
    rw [lastGapDrift_eq]
    change q/2*h2 (S u)+ ((1+a.total/2)*Real.cot (S u/2)-q*μ)*h1 (S u) ≤ -g0C q l at hgen
    change h1 (S u)*((1+a.total/2)*Real.cot (S u/2)-q*μ+lastVariation a r j u)+q/2*h2 (S u) ≤ _
    linarith [mul_add (h1 (S u)) ((1+a.total/2)*Real.cot (S u/2)-q*μ) (lastVariation a r j u),mul_comm (h1 (S u)) ((1+a.total/2)*Real.cot (S u/2)-q*μ)]
  have hI := intervalIntegral.integral_mono_ae_restrict T.coe_nonneg (hi1.add (hi2.const_mul _)) (intervalIntegrable_const.add hisum) hpoint
  rw [intervalIntegral.integral_add intervalIntegrable_const hisum,intervalIntegral.integral_const,
    intervalIntegral.integral_finsetSum (fun i _ => hicost i)] at hI
  simp only [sub_zero,smul_eq_mul] at hI
  have hsum : (∑ i, ∫ u in (0:ℝ)..(T:ℝ), cost i u) ≤ fusionCost a p l := by
    unfold fusionCost
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    change (∫ u in (0:ℝ)..(T:ℝ), (C/2*|a.ρ i|)*(w u*gapDecrease r a i j u)) ≤ _
    rw [intervalIntegral.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (div_nonneg hC (by norm_num)) (abs_nonneg _))
    refine (radial_weighted_gapDecrease hs hlife (hj i) hp hp' hε T).trans ?_
    have h0 := (ordered_cut_iff a r 0).1 (hs.2 0 (by simp)).1
    apply div_le_div_of_nonneg_right _ (by linarith)
    exact Real.rpow_le_rpow (sub_nonneg.2 (h0.1 (hj i))) (by linarith [(h0.2 i).1,(h0.2 j).2]) (by linarith)
  exact hI.trans (by linarith)
end IGBlueprint.Lib.N35_2
