import IGBlueprint.Lib.N21_1PairExtendedPath

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- The bounded drift in the singular gap equation of a left window. -/
def extendedGapDrift (q μ l r : ℝ) (R c : ℝ → ℝ) (v : ℝ × (ℝ × ℝ)) : ℝ :=
  q*μ+(1+r/2)*R v.1-l/2*c v.2.1

/-- The bounded drift in the two corrected nonsingular coordinates. -/
def extendedCorrectedDrift (q μ l r : ℝ) (c : ℝ → ℝ) (v : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  let α := r/(r+2)
  (-(1-α)*q*μ+(1+l/2-α*l/2)*c v.2.1,
    (1-α)*q*μ-(1-α)*(l/2)*c v.2.1)

private theorem lipschitz_scale_real {A : Type*} [PseudoMetricSpace A] {L : ℝ≥0}
    {f : A → ℝ} (hf : LipschitzWith L f) (k : ℝ) :
    LipschitzWith ((|k|).toNNReal*L) (fun v => k*f v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,NNReal.coe_mul,Real.coe_toNNReal _ (abs_nonneg _),← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hf.dist_le_mul x y) (abs_nonneg _)

theorem extendedDrifts_lipschitz {q μ l r : ℝ} {R c : ℝ → ℝ} {L : ℝ≥0}
    (hR : LipschitzWith 51 R) (hc : LipschitzWith L c) :
    ∃ L₁ L₂ : ℝ≥0, LipschitzWith L₁ (extendedGapDrift q μ l r R c) ∧
      LipschitzWith L₂ (extendedCorrectedDrift q μ l r c) := by
  let α := r/(r+2)
  have hRx : LipschitzWith (51*1) (fun v : ℝ × (ℝ × ℝ) => R v.1) :=
    hR.comp LipschitzWith.prod_fst
  have hcy : LipschitzWith (L*(1*1)) (fun v : ℝ × (ℝ × ℝ) => c v.2.1) :=
    hc.comp (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd)
  have hG := ((LipschitzWith.const (q*μ)).add (lipschitz_scale_real hRx (1+r/2))).sub
    (lipschitz_scale_real hcy (l/2))
  have hhy := (LipschitzWith.const (-(1-α)*q*μ)).add (lipschitz_scale_real hcy (1+l/2-α*l/2))
  have hhw := (LipschitzWith.const ((1-α)*q*μ)).sub (lipschitz_scale_real hcy ((1-α)*(l/2)))
  exact ⟨_,_,hG,hhy.prodMk hhw⟩

/-- On a left window the actual extended equations may be read in the
Bessel vector coordinates. The singular contribution to the other
coordinates is exactly the fixed multiple of the smaller gap. -/
theorem ExtendedPairPath.vector_equations {q μ l r ε : ℝ} (hr : -2 < r)
    {R c : ℝ → ℝ} {L : ℝ≥0} (hR : LipschitzWith 51 R) (hc : LipschitzWith L c)
    (hce : ∀ y ≥ ε, c y = 2/y+R y)
    {B X Y W : ℝ≥0 → ℝ} {T : ℝ≥0}
    (h : ExtendedPairPath q μ l r R B X Y W T)
    (hX : Continuous X) (hY : Continuous Y) (hW : Continuous W) (hYε : ∀ t ≤ T, ε ≤ Y t)
    (t : ℝ≥0) (ht : t ≤ T) :
    let V (u : ℝ≥0) := (X u,(Y u,W u))
    let α := r/(r+2)
    X t = X 0+Real.sqrt q*B t+(r+2)*(∫ u in (0:ℝ)..t, (X u.toNNReal)⁻¹)+
      ∫ u in (0:ℝ)..t, extendedGapDrift q μ l r R c (V u.toNNReal) ∧
    (Y t,W t) = (Y 0,W 0)+((-(1-α)*Real.sqrt q*B t),((1-α)*Real.sqrt q*B t))+
      (X t-X 0) • (-α,α)+∫ u in (0:ℝ)..t, extendedCorrectedDrift q μ l r c (V u.toNNReal) := by
  let α := r/(r+2)
  have hα : α*(r+2) = r := by dsimp [α]; apply div_mul_cancel₀; linarith
  have hRi : IntervalIntegrable (fun u : ℝ => R (X u.toNNReal)) volume 0 t :=
    (hR.continuous.comp (hX.comp continuous_real_toNNReal)).intervalIntegrable _ _
  have hci : IntervalIntegrable (fun u : ℝ => c (Y u.toNNReal)) volume 0 t :=
    (hc.continuous.comp (hY.comp continuous_real_toNNReal)).intervalIntegrable _ _
  have hXi := (h.restrict ht).intX
  let I₀ := ∫ u in (0:ℝ)..t, (X u.toNNReal)⁻¹
  let IR := ∫ u in (0:ℝ)..t, R (X u.toNNReal)
  let J := ∫ u in (0:ℝ)..t, c (Y u.toNNReal)
  have hI : (∫ u in (0:ℝ)..t, 2/X u.toNNReal+R (X u.toNNReal)) = 2*I₀+IR := by
    rw [show (fun u : ℝ => 2/X u.toNNReal+R (X u.toNNReal)) = fun u => 2*(X u.toNNReal)⁻¹+R (X u.toNNReal) by
      funext u; rw [div_eq_mul_inv],intervalIntegral.integral_add (hXi.const_mul _) hRi,intervalIntegral.integral_const_mul]
  have hJ : (∫ u in (0:ℝ)..t, 2/Y u.toNNReal+R (Y u.toNNReal)) = J := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hu
    exact (hce _ (hYε _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht))).symm
  let V (u : ℝ≥0) := (X u,(Y u,W u))
  have hGI : (∫ u in (0:ℝ)..t, extendedGapDrift q μ l r R c (V u.toNNReal)) =
      q*μ*t+(1+r/2)*IR-l/2*J := by
    unfold extendedGapDrift
    change (∫ u in (0:ℝ)..t, q*μ+(1+r/2)*R (X u.toNNReal)-l/2*c (Y u.toNNReal)) = _
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.add (hRi.const_mul _)) (hci.const_mul _),
      intervalIntegral.integral_add intervalIntegrable_const (hRi.const_mul _),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    simp [smul_eq_mul,IR,J] <;> ring
  have hH : (∫ u in (0:ℝ)..t, extendedCorrectedDrift q μ l r c (V u.toNNReal)) =
      (-(1-α)*q*μ*t+(1+l/2-α*l/2)*J,(1-α)*q*μ*t-(1-α)*(l/2)*J) := by
    unfold extendedCorrectedDrift
    change (∫ u in (0:ℝ)..t, (-(1-α)*q*μ+(1+l/2-α*l/2)*c (Y u.toNNReal),
        (1-α)*q*μ-(1-α)*(l/2)*c (Y u.toNNReal))) = _
    have h1 : IntervalIntegrable (fun u : ℝ => -(1-α)*q*μ+(1+l/2-α*l/2)*c (Y u.toNNReal)) volume 0 t :=
      intervalIntegrable_const.add (hci.const_mul _)
    have h2 : IntervalIntegrable (fun u : ℝ => (1-α)*q*μ-(1-α)*(l/2)*c (Y u.toNNReal)) volume 0 t :=
      intervalIntegrable_const.sub (hci.const_mul _)
    have hpair : (∫ u in (0:ℝ)..t, (-(1-α)*q*μ+(1+l/2-α*l/2)*c (Y u.toNNReal),
        (1-α)*q*μ-(1-α)*(l/2)*c (Y u.toNNReal))) =
        ((∫ u in (0:ℝ)..t, -(1-α)*q*μ+(1+l/2-α*l/2)*c (Y u.toNNReal)),
         (∫ u in (0:ℝ)..t, (1-α)*q*μ-(1-α)*(l/2)*c (Y u.toNNReal))) := by
      simp only [intervalIntegral.integral_of_le (show 0 ≤ (t:ℝ) from t.2)]
      exact integral_pair h1.1 h2.1
    rw [hpair,intervalIntegral.integral_add intervalIntegrable_const (hci.const_mul _),
      intervalIntegral.integral_sub intervalIntegrable_const (hci.const_mul _),
      intervalIntegral.integral_const,intervalIntegral.integral_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    simp [smul_eq_mul,J] <;> constructor <;> ring
  obtain ⟨hx,hy,hw⟩ := h.eq t ht
  rw [hI,hJ] at hx hy hw
  change X t = X 0+Real.sqrt q*B t+(r+2)*I₀+∫ u in (0:ℝ)..t, extendedGapDrift q μ l r R c (V u.toNNReal) ∧
    (Y t,W t) = (Y 0,W 0)+(-(1-α)*Real.sqrt q*B t,(1-α)*Real.sqrt q*B t)+(X t-X 0) • (-α,α)+
      ∫ u in (0:ℝ)..t, extendedCorrectedDrift q μ l r c (V u.toNNReal)
  rw [hGI,hH,hy,hw,hx]
  refine ⟨by ring,Prod.ext ?_ ?_⟩
  · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    linear_combination (I₀+IR/2)*hα
  · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    linear_combination -(I₀+IR/2)*hα

/-- Uniform original-clock comparison within a left window. Its constants
depend only on the fixed cutoff and coefficients. -/
theorem extended_left_comparison {q μ l r ε : ℝ} (hr : -2 < r)
    {R c : ℝ → ℝ} {L : ℝ≥0} (hR : LipschitzWith 51 R) (hc : LipschitzWith L c)
    (hce : ∀ y ≥ ε, c y = 2/y+R y) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ {T : ℝ≥0} {B X₁ X₂ Y₁ Y₂ W₁ W₂ : ℝ≥0 → ℝ},
      ExtendedPairPath q μ l r R B X₁ Y₁ W₁ T → ExtendedPairPath q μ l r R B X₂ Y₂ W₂ T →
      Continuous X₁ → Continuous X₂ → Continuous Y₁ → Continuous Y₂ → Continuous W₁ → Continuous W₂ →
      (∀ t ≤ T, ε ≤ Y₁ t) → (∀ t ≤ T, ε ≤ Y₂ t) →
      ∀ t ≤ T, ‖(X₁ t,(Y₁ t,W₁ t))-(X₂ t,(Y₂ t,W₂ t))‖ ≤
        C*‖(X₁ 0,(Y₁ 0,W₁ 0))-(X₂ 0,(Y₂ 0,W₂ 0))‖*Real.exp (K*t) := by
  obtain ⟨L₁,L₂,hG,hH⟩ := extendedDrifts_lipschitz (q := q) (μ := μ) (l := l) (r := r) hR hc
  let α := r/(r+2)
  let a := ((-α,α) : ℝ × ℝ)
  refine ⟨1+2*‖a‖,1+(1+‖a‖)*(L₁:ℝ)+(L₂:ℝ),by positivity,by positivity,?_⟩
  intro T B X₁ X₂ Y₁ Y₂ W₁ W₂ hp₁ hp₂ hx₁ hx₂ hy₁ hy₂ hw₁ hw₂ hY₁ hY₂ t ht
  let U (t : ℝ≥0) := (X₁ t,(Y₁ t,W₁ t))
  let V (t : ℝ≥0) := (X₂ t,(Y₂ t,W₂ t))
  have hUc : Continuous U := hx₁.prodMk (hy₁.prodMk hw₁)
  have hVc : Continuous V := hx₂.prodMk (hy₂.prodMk hw₂)
  have he₁ s hs := hp₁.vector_equations hr hR hc hce hx₁ hy₁ hw₁ hY₁ s hs
  have he₂ s hs := hp₂.vector_equations hr hR hc hce hx₂ hy₂ hw₂ hY₂ s hs
  exact bessel_vector_comparison (U := U) (V := V) (by linarith : 0 ≤ r+2) a hG hH hUc hVc
    (B := fun s => Real.sqrt q*B s) (N := fun s => (-(1-α)*Real.sqrt q*B s,(1-α)*Real.sqrt q*B s))
    hp₁.intX hp₂.intX (hp₁.pos.mono fun _ hu => hu.1) (hp₂.pos.mono fun _ hu => hu.1)
    (fun s hs => (he₁ s hs).1) (fun s hs => (he₂ s hs).1)
    (fun s hs => (he₁ s hs).2) (fun s hs => (he₂ s hs).2) t ht

end IGBlueprint.Lib.N21_1Pair
