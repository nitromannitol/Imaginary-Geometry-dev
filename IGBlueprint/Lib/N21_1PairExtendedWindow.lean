import IGBlueprint.Lib.N21_1PairVectorCompare
import IGBlueprint.Lib.N21_1PairTrunc

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

private theorem lipschitz_mul_real {A : Type*} [PseudoMetricSpace A] {L : ℝ≥0}
    {f : A → ℝ} (hf : LipschitzWith L f) (k : ℝ) :
    LipschitzWith ((|k|).toNNReal * L) (fun x => k*f x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,NNReal.coe_mul,Real.coe_toNNReal _ (abs_nonneg _),
    ← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hf.dist_le_mul x y) (abs_nonneg _)

/-- One extended cotangent is treated by the half-line Bessel equation
and the other by a bounded Lipschitz drift. This gives the full three
original-clock coordinates on a one-sided window. -/
theorem exists_extended_pair_window {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {q μ l r : ℝ}
    (hq : 0 < q) (hr : -2 < r)
    {z : Ω → ℝ × (ℝ × ℝ)} (hzm : Measurable[F 0] z) (hz : ∀ ω, 0 ≤ (z ω).1)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {R c : ℝ → ℝ} {L M : ℝ≥0}
    (hR : LipschitzWith 51 R) (hRb : ∀ h, |R h| ≤ 5)
    (hc : LipschitzWith L c) (hcb : ∀ y, |c y| ≤ (M:ℝ)) (T : ℝ≥0) :
    ∃ U : IterPaths F z, ∀ᵐ ω ∂P,
      (∀ t, 0 ≤ (U.1 t ω).1) ∧
      volume {u : ℝ | 0 ≤ u ∧ (U.1 u.toNNReal ω).1 = 0} = 0 ∧
      (∀ t : ℝ≥0, IntervalIntegrable (fun u : ℝ => ((U.1 u.toNNReal ω).1)⁻¹) volume 0 t) ∧
      ∀ t ≤ T,
      let I := ∫ u in (0 : ℝ)..t, (2/(U.1 u.toNNReal ω).1 + R (U.1 u.toNNReal ω).1)
      let J := ∫ u in (0 : ℝ)..t, c (U.1 u.toNNReal ω).2.1
      (U.1 t ω).1 = (z ω).1 + Real.sqrt q * B t ω + q*μ*t+(1+r/2)*I-l/2*J ∧
      (U.1 t ω).2.1 = (z ω).2.1 - Real.sqrt q * B t ω - q*μ*t+(1+l/2)*J-r/2*I ∧
      (U.1 t ω).2.2 = (z ω).2.2 + Real.sqrt q * B t ω + q*μ*t+r/2*I-l/2*J := by
  let p := r+2
  let α := r/p
  let G (v : ℝ × (ℝ × ℝ)) := q*μ+(1+r/2)*R v.1-l/2*c v.2.1
  let Hy (v : ℝ × (ℝ × ℝ)) := -q*μ+(1+l/2)*c v.2.1-r/2*R v.1+α*G v
  let Hw (v : ℝ × (ℝ × ℝ)) := q*μ-l/2*c v.2.1+r/2*R v.1-α*G v
  let H (v : ℝ × (ℝ × ℝ)) := (Hy v,Hw v)
  have hp : 0 < p := by dsimp [p]; linarith
  have hα : α*p = r := by dsimp [α]; exact div_mul_cancel₀ _ hp.ne'
  have hRx : LipschitzWith (51*1) (fun v : ℝ × (ℝ × ℝ) => R v.1) :=
    hR.comp LipschitzWith.prod_fst
  have hcy : LipschitzWith (L*(1*1)) (fun v : ℝ × (ℝ × ℝ) => c v.2.1) :=
    hc.comp (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd)
  have hG := ((LipschitzWith.const (q*μ)).add (lipschitz_mul_real hRx (1+r/2))).sub
    (lipschitz_mul_real hcy (l/2))
  have hG' : ∃ K, LipschitzWith K G := ⟨_,hG⟩
  obtain ⟨K₁,hGL⟩ := hG'
  have hHy := (((LipschitzWith.const (-q*μ)).add (lipschitz_mul_real hcy (1+l/2))).sub
    (lipschitz_mul_real hRx (r/2))).add (lipschitz_mul_real hGL α)
  have hHw := (((LipschitzWith.const (q*μ)).sub (lipschitz_mul_real hcy (l/2))).add
    (lipschitz_mul_real hRx (r/2))).sub (lipschitz_mul_real hGL α)
  have hH' : ∃ K, LipschitzWith K H := ⟨_,hHy.prodMk hHw⟩
  obtain ⟨K₂,hHL⟩ := hH'
  let C := |q*μ|+|1+r/2| *5+|l/2| *(M:ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hGb (v : ℝ × (ℝ × ℝ)) : |G v| ≤ C := by
    unfold G
    refine (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _ |>.trans ?_)
    rw [abs_mul (1+r/2),abs_mul (l/2)]
    exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left (hRb _) (abs_nonneg _)) _)
      (mul_le_mul_of_nonneg_left (hcb _) (abs_nonneg _))
  obtain ⟨U,hU⟩ := exists_bessel_vector_window hq hp hC hzm hz hnull hB hBc hB₀
    (-α,α) (-(1-α)*Real.sqrt q,(1-α)*Real.sqrt q) hGL hGb hHL T
  refine ⟨U,hU.mono fun ω hw => ⟨hw.1,hw.2.1,hw.2.2.1,fun t ht => ?_⟩⟩
  let X (u : ℝ) := (U.1 u.toNNReal ω).1
  let Y (u : ℝ) := (U.1 u.toNNReal ω).2.1
  let I₀ := ∫ u in (0 : ℝ)..t, (X u)⁻¹
  let I₁ := ∫ u in (0 : ℝ)..t, R (X u)
  let J := ∫ u in (0 : ℝ)..t, c (Y u)
  have hXi : IntervalIntegrable (fun u => (X u)⁻¹) volume 0 t := hw.2.2.1 t
  have hRi : IntervalIntegrable (fun u => R (X u)) volume 0 t :=
    (hR.continuous.comp (((U.2.2.1 ω).fst).comp continuous_real_toNNReal)).intervalIntegrable _ _
  have hci : IntervalIntegrable (fun u => c (Y u)) volume 0 t :=
    (hc.continuous.comp (((U.2.2.1 ω).snd.fst).comp continuous_real_toNNReal)).intervalIntegrable _ _
  have hI : (∫ u in (0 : ℝ)..t, (2/X u+R (X u))) = 2*I₀+I₁ := by
    rw [show (fun u => 2/X u+R (X u)) = fun u => 2*(X u)⁻¹+R (X u) by
      funext u; rw [div_eq_mul_inv],intervalIntegral.integral_add (hXi.const_mul _) hRi,
      intervalIntegral.integral_const_mul]
  have hGI : (∫ u in (0 : ℝ)..t, G (U.1 u.toNNReal ω)) =
      q*μ*t+(1+r/2)*I₁-l/2*J := by
    unfold G
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.add (hRi.const_mul _)) (hci.const_mul _),
      intervalIntegral.integral_add intervalIntegrable_const (hRi.const_mul _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    simp [smul_eq_mul,I₁,J] <;> ring
  have hGi : IntervalIntegrable (fun u => G (U.1 u.toNNReal ω)) volume 0 t :=
    (hGL.continuous.comp ((U.2.2.1 ω).comp continuous_real_toNNReal)).intervalIntegrable _ _
  have hHyI : (∫ u in (0 : ℝ)..t, Hy (U.1 u.toNNReal ω)) =
      -q*μ*t+(1+l/2)*J-r/2*I₁+α*(q*μ*t+(1+r/2)*I₁-l/2*J) := by
    unfold Hy
    rw [intervalIntegral.integral_add ((intervalIntegrable_const.add (hci.const_mul _)).sub (hRi.const_mul _)) (hGi.const_mul _),
      intervalIntegral.integral_sub (intervalIntegrable_const.add (hci.const_mul _)) (hRi.const_mul _),
      intervalIntegral.integral_add intervalIntegrable_const (hci.const_mul _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,hGI]
    simp [smul_eq_mul,I₁,J] <;> ring
  have hHwI : (∫ u in (0 : ℝ)..t, Hw (U.1 u.toNNReal ω)) =
      q*μ*t-l/2*J+r/2*I₁-α*(q*μ*t+(1+r/2)*I₁-l/2*J) := by
    unfold Hw
    rw [intervalIntegral.integral_sub ((intervalIntegrable_const.sub (hci.const_mul _)).add (hRi.const_mul _)) (hGi.const_mul _),
      intervalIntegral.integral_add (intervalIntegrable_const.sub (hci.const_mul _)) (hRi.const_mul _),
      intervalIntegral.integral_sub intervalIntegrable_const (hci.const_mul _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,hGI]
    simp [smul_eq_mul,I₁,J] <;> ring
  have hHI : (∫ u in (0 : ℝ)..t, H (U.1 u.toNNReal ω)) =
      ((∫ u in (0 : ℝ)..t, Hy (U.1 u.toNNReal ω)),(∫ u in (0 : ℝ)..t, Hw (U.1 u.toNNReal ω))) := by
    have hiY : IntervalIntegrable (fun u : ℝ => Hy (U.1 u.toNNReal ω)) volume 0 t :=
      (hHy.continuous.comp ((U.2.2.1 ω).comp continuous_real_toNNReal)).intervalIntegrable _ _
    have hiW : IntervalIntegrable (fun u : ℝ => Hw (U.1 u.toNNReal ω)) volume 0 t :=
      (hHw.continuous.comp ((U.2.2.1 ω).comp continuous_real_toNNReal)).intervalIntegrable _ _
    simp only [H,intervalIntegral.integral_of_le (show 0 ≤ (t:ℝ) from t.2)]
    exact integral_pair hiY.1 hiW.1
  obtain ⟨hx,hy⟩ := hw.2.2.2 t ht
  rw [hGI] at hx
  rw [hHI,hHyI,hHwI] at hy
  have hye := congrArg Prod.fst hy
  have hwe := congrArg Prod.snd hy
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hye hwe
  change (U.1 t ω).1 = (z ω).1+Real.sqrt q*B t ω+q*μ*t+(1+r/2)*(∫ u in (0 : ℝ)..t, (2/X u+R (X u)))-l/2*J ∧
    (U.1 t ω).2.1 = (z ω).2.1-Real.sqrt q*B t ω-q*μ*t+(1+l/2)*J-r/2*(∫ u in (0 : ℝ)..t, (2/X u+R (X u))) ∧
    (U.1 t ω).2.2 = (z ω).2.2+Real.sqrt q*B t ω+q*μ*t+r/2*(∫ u in (0 : ℝ)..t, (2/X u+R (X u)))-l/2*J
  rw [hI,hye,hwe,hx]
  dsimp only [p] at hα ⊢
  constructor
  · ring
  constructor
  · linear_combination -I₀*hα
  · linear_combination I₀*hα

end IGBlueprint.Lib.N21_1Pair
