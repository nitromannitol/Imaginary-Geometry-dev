import IGBlueprint.Lib.N21_1PairForcedCompare
import IGBlueprint.Lib.N20_1V

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- On a one-contact window the common singular primitive is controlled by
the scalar comparison. Every other labelled gap has Lipschitz cotangent
velocity there, so the full family is pathwise unique by a Volterra
estimate. This argument includes any number of labels in the contact
group and does not impose a sign on the other mark weights. -/
theorem one_contact_family_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ≥0} {p L : ℝ} (hp : 0 < p) (hL : 0 ≤ L)
    {X Y : ι → Angle} (hX : ∀ i, Continuous (X i)) (hY : ∀ i, Continuous (Y i))
    (hnX : ∀ i, noCollisionTime (X i) T) (hnY : ∀ i, noCollisionTime (Y i) T)
    {z : ι → ℝ} {B A C : Angle} (hA : Continuous A) (hC : Continuous C)
    (k : ι) (G : Finset ι) (hk : k ∈ G)
    (hgroupX : ∀ i ∈ G, ∀ t ≤ T, X i t = X k t)
    (hgroupY : ∀ i ∈ G, ∀ t ≤ T, Y i t = Y k t)
    (heX : ∀ i t, t ≤ T → X i t = z i+B t+cotInt (X i) t+(p-1)*cotInt (X k) t+
      ∫ u in (0:ℝ)..t, A u.toNNReal)
    (heY : ∀ i t, t ≤ T → Y i t = z i+B t+cotInt (Y i) t+(p-1)*cotInt (Y k) t+
      ∫ u in (0:ℝ)..t, C u.toNNReal)
    (hforce : ∀ t ≤ T, |A t-C t| ≤ L*∑ i, |X i t-Y i t|)
    (hvel : ∀ i ∉ G, ∀ t ≤ T,
      |Real.cot (X i t/2)-Real.cot (Y i t/2)| ≤ L*∑ i, |X i t-Y i t|) :
    ∀ t ≤ T, ∀ i, X i t = Y i t := by
  let D (u : ℝ) := ∑ i, |X i u.toNNReal-Y i u.toNNReal|
  have hD : Continuous D := continuous_finset_sum _ fun i _ =>
    (((hX i).comp continuous_real_toNNReal).sub ((hY i).comp continuous_real_toNNReal)).abs
  have hD₀ (u : ℝ) : 0 ≤ D u := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let I (t : ℝ≥0) := ∫ u in (0:ℝ)..t, D u
  have hI₀ (t : ℝ≥0) : 0 ≤ I t := intervalIntegral.integral_nonneg t.2 fun u _ => hD₀ u
  have hsub (t : ℝ≥0) (ht : t ≤ T) : uIcc (0:ℝ) (t:ℝ) ⊆ uIcc 0 (T:ℝ) := by
    rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2),uIcc_of_le (show 0 ≤ (T:ℝ) from T.2)]
    exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht)
  have hAi (t : ℝ≥0) : IntervalIntegrable (fun u : ℝ => A u.toNNReal) volume 0 t :=
    (hA.comp continuous_real_toNNReal).intervalIntegrable _ _
  have hCi (t : ℝ≥0) : IntervalIntegrable (fun u : ℝ => C u.toNNReal) volume 0 t :=
    (hC.comp continuous_real_toNNReal).intervalIntegrable _ _
  have hAB (t : ℝ≥0) (ht : t ≤ T) :
      (∫ u in (0:ℝ)..t, |A u.toNNReal-C u.toNNReal|) ≤ L*I t := by
    change (∫ u in (0:ℝ)..t, |A u.toNNReal-C u.toNNReal|) ≤ L*(∫ u in (0:ℝ)..t, D u)
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on t.2 ((hAi t).sub (hCi t)).abs
      ((continuous_const.mul hD).intervalIntegrable _ _)
    intro u hu
    exact hforce u.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht)
  have hAΔ (t : ℝ≥0) (ht : t ≤ T) :
      |(∫ u in (0:ℝ)..t, A u.toNNReal)-(∫ u in (0:ℝ)..t, C u.toNNReal)| ≤ L*I t := by
    rw [← intervalIntegral.integral_sub (hAi t) (hCi t),← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm t.2).trans ?_
    change (∫ u in (0:ℝ)..t, ‖A u.toNNReal-C u.toNNReal‖) ≤ L*I t
    simpa only [Real.norm_eq_abs] using hAB t ht
  have hkX (t : ℝ≥0) (ht : t ≤ T) : X k t = z k+B t+p*cotInt (X k) t+∫ u in (0:ℝ)..t, A u.toNNReal := by
    rw [heX k t ht]; ring
  have hkY (t : ℝ≥0) (ht : t ≤ T) : Y k t = z k+B t+p*cotInt (Y k) t+∫ u in (0:ℝ)..t, C u.toNNReal := by
    rw [heY k t ht]; ring
  have hkd (t : ℝ≥0) (ht : t ≤ T) : |X k t-Y k t| ≤ L*I t := by
    have hh := forced_gap_comparison hp.le (hX k) (hY k) hA hC (hnX k) (hnY k) hkX hkY t ht
    simp only [sub_self,abs_zero,zero_add] at hh
    exact hh.trans (hAB t ht)
  have hkint (t : ℝ≥0) (ht : t ≤ T) :
      |cotInt (X k) t-cotInt (Y k) t| ≤ (2*L/p)*I t := by
    have he : p*(cotInt (X k) t-cotInt (Y k) t) = X k t-Y k t-
        ((∫ u in (0:ℝ)..t, A u.toNNReal)-(∫ u in (0:ℝ)..t, C u.toNNReal)) := by
      rw [hkX t ht,hkY t ht]; ring
    have hh : p*|cotInt (X k) t-cotInt (Y k) t| ≤ 2*L*I t := by
      calc
        p*|cotInt (X k) t-cotInt (Y k) t| = |p*(cotInt (X k) t-cotInt (Y k) t)| := by rw [abs_mul,abs_of_pos hp]
        _ ≤ 2*L*I t := by rw [he]; exact (abs_sub _ _).trans (by linarith [hkd t ht,hAΔ t ht])
    have hle : |cotInt (X k) t-cotInt (Y k) t| ≤ (2*L*I t)/p := (le_div_iff₀ hp).2 (by simpa only [mul_comm] using hh)
    exact hle.trans_eq (by ring)
  have hreg (i : ι) (hi : i ∉ G) (t : ℝ≥0) (ht : t ≤ T) :
      |cotInt (X i) t-cotInt (Y i) t| ≤ L*I t := by
    have hx := (GapContraction.intervalIntegrable_cot (hX i) (hnX i)).mono_set (hsub t ht)
    have hy := (GapContraction.intervalIntegrable_cot (hY i) (hnY i)).mono_set (hsub t ht)
    unfold cotInt
    change |(∫ u in (0:ℝ)..t, Real.cot (X i u.toNNReal/2))-(∫ u in (0:ℝ)..t, Real.cot (Y i u.toNNReal/2))| ≤ L*(∫ u in (0:ℝ)..t, D u)
    rw [← intervalIntegral.integral_sub hx hy,← Real.norm_eq_abs,← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm t.2).trans ?_
    apply intervalIntegral.integral_mono_on t.2 (hx.sub hy).norm ((continuous_const.mul hD).intervalIntegrable _ _)
    intro u hu
    rw [Real.norm_eq_abs]
    exact hvel i hi u.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht)
  let K := 2*L+|p-1| *(2*L/p)+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hbound (i : ι) (t : ℝ≥0) (ht : t ≤ T) : |X i t-Y i t| ≤ K*I t := by
    by_cases hi : i ∈ G
    · rw [hgroupX i hi t ht,hgroupY i hi t ht]
      exact (hkd t ht).trans (mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith [mul_nonneg (abs_nonneg (p-1)) (div_nonneg (by positivity : 0 ≤ 2*L) hp.le)]) (hI₀ t))
    · have he : X i t-Y i t = (cotInt (X i) t-cotInt (Y i) t)+(p-1)*(cotInt (X k) t-cotInt (Y k) t)+
          ((∫ u in (0:ℝ)..t, A u.toNNReal)-(∫ u in (0:ℝ)..t, C u.toNNReal)) := by
        rw [heX i t ht,heY i t ht]; ring
      rw [he]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (le_refl _)).trans ?_)
      rw [abs_mul]
      have hh := add_le_add (add_le_add (hreg i hi t ht) (mul_le_mul_of_nonneg_left (hkint t ht) (abs_nonneg (p-1)))) (hAΔ t ht)
      exact hh.trans (by dsimp [K]; nlinarith [hI₀ t])
  let K' := 1+(Fintype.card ι:ℝ)*K
  have hK' : 0 < K' := by dsimp [K']; positivity
  have hDle (u : ℝ) (hu : u ∈ Icc 0 (T:ℝ)) : D u ≤ 0+K' * ∫ v in (0:ℝ)..u, D v := by
    have ht := Real.toNNReal_le_iff_le_coe.2 hu.2
    have hh : D u ≤ ∑ _i : ι, K*I u.toNNReal := Finset.sum_le_sum fun i _ => hbound i u.toNNReal ht
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    refine hh.trans ?_
    change (Fintype.card ι:ℝ)*(K*(∫ v in (0:ℝ)..(u.toNNReal:ℝ), D v)) ≤ 0+(1+(Fintype.card ι:ℝ)*K)*(∫ v in (0:ℝ)..u, D v)
    rw [Real.coe_toNNReal u hu.1]
    have hI : 0 ≤ ∫ v in (0:ℝ)..u, D v := intervalIntegral.integral_nonneg hu.1 fun v _ => hD₀ v
    nlinarith
  intro t ht i
  have hle := N20_1V.gronwall_int hD hK' t.2 (fun u _ => hD₀ u)
    (fun u hu => hDle u ⟨hu.1,hu.2.trans (NNReal.coe_le_coe.2 ht)⟩)
  have hi : |X i t-Y i t| ≤ D t := by
    dsimp [D]
    rw [Real.toNNReal_coe]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (X j t-Y j t)) (Finset.mem_univ i)
  have ht0 : D t ≤ 0 := by simpa using hle
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (hi.trans ht0) (abs_nonneg _)))

end IGBlueprint.Lib.N21_1Pair
