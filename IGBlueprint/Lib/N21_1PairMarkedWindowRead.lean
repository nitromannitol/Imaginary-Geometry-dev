import IGBlueprint.Lib.N21_1PairMarkedWindow

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- The raw vector window and the angular-coordinate window are the same
integrated equation. This algebraic equivalence is used in both the
strong construction and the comparison of arbitrary actual solutions. -/
theorem marked_left_equations_iff {ι : Type*} [Fintype ι] {q μ l r : ℝ}
    {rem c : ℝ → ℝ} (dr : MarkedPairDrifts ι) (hR : Continuous rem) (hc : Continuous c)
    {V : ℝ≥0 → MarkedPairState ι} (hV : Continuous V) {t : ℝ≥0}
    (hXi : IntervalIntegrable (fun u : ℝ => ((V u.toNNReal).1)⁻¹) volume 0 t) (b : ℝ) :
    ((V t).1 = (V 0).1+Real.sqrt q*b+(r+2)*(∫ u in (0:ℝ)..t, ((V u.toNNReal).1)⁻¹)+
        ∫ u in (0:ℝ)..t, markedLeftG q μ l r rem c dr (V u.toNNReal) ∧
      (V t).2 = (V 0).2+b • markedLeftNoise ι q+
        (∫ u in (0:ℝ)..t, ((V u.toNNReal).1)⁻¹) • markedLeftSingular ι r+
        ∫ u in (0:ℝ)..t, markedLeftH q μ l r rem c dr (V u.toNNReal)) ↔
    (let I := ∫ u in (0:ℝ)..t, 2/(V u.toNNReal).1+rem (V u.toNNReal).1
     let J := ∫ u in (0:ℝ)..t, c (V u.toNNReal).2.1
     let K := ∫ u in (0:ℝ)..t, dr.driver (V u.toNNReal)
     (V t).1 = (V 0).1+Real.sqrt q*b+q*μ*t+(1+r/2)*I-l/2*J+K ∧
     (V t).2.1 = (V 0).2.1-Real.sqrt q*b-q*μ*t+(1+l/2)*J-r/2*I-K ∧
     (V t).2.2.1 = (V 0).2.2.1+Real.sqrt q*b+q*μ*t+r/2*I-l/2*J+K ∧
     (V t).2.2.2 = (V 0).2.2.2+∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal)) := by
  let I₀ := ∫ u in (0:ℝ)..t, ((V u.toNNReal).1)⁻¹
  let I₁ := ∫ u in (0:ℝ)..t, rem (V u.toNNReal).1
  let J := ∫ u in (0:ℝ)..t, c (V u.toNNReal).2.1
  let K := ∫ u in (0:ℝ)..t, dr.driver (V u.toNNReal)
  let Z := ∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal)
  let Y (v : MarkedPairState ι) := -q*μ+(1+l/2)*c v.2.1-r/2*rem v.1-dr.driver v
  let W (v : MarkedPairState ι) := q*μ+r/2*rem v.1-l/2*c v.2.1+dr.driver v
  have hRi : IntervalIntegrable (fun u : ℝ => rem (V u.toNNReal).1) volume 0 t :=
    (hR.comp (hV.fst.comp continuous_real_toNNReal)).intervalIntegrable _ _
  have hci : IntervalIntegrable (fun u : ℝ => c (V u.toNNReal).2.1) volume 0 t :=
    (hc.comp (hV.snd.fst.comp continuous_real_toNNReal)).intervalIntegrable _ _
  have hFi : IntervalIntegrable (fun u : ℝ => dr.driver (V u.toNNReal)) volume 0 t :=
    (dr.driver_lip.continuous.comp (hV.comp continuous_real_toNNReal)).intervalIntegrable _ _
  have hGi : IntervalIntegrable (fun u : ℝ => dr.marks (V u.toNNReal)) volume 0 t :=
    (dr.marks_lip.continuous.comp (hV.comp continuous_real_toNNReal)).intervalIntegrable _ _
  have hI : (∫ u in (0:ℝ)..t, 2/(V u.toNNReal).1+rem (V u.toNNReal).1) = 2*I₀+I₁ := by
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_add (hXi.const_mul _) hRi,intervalIntegral.integral_const_mul]
  have hG : (∫ u in (0:ℝ)..t, markedLeftG q μ l r rem c dr (V u.toNNReal)) =
      q*μ*t+(1+r/2)*I₁-l/2*J+K := by
    unfold markedLeftG
    rw [intervalIntegral.integral_add ((intervalIntegrable_const.add (hRi.const_mul _)).sub (hci.const_mul _)) hFi,
      intervalIntegral.integral_sub (intervalIntegrable_const.add (hRi.const_mul _)) (hci.const_mul _),
      intervalIntegral.integral_add intervalIntegrable_const (hRi.const_mul _),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    simp [smul_eq_mul,I₁,J,K] <;> ring
  have hYi : IntervalIntegrable (fun u : ℝ => Y (V u.toNNReal)) volume 0 t :=
    (((intervalIntegrable_const.add (hci.const_mul _)).sub (hRi.const_mul _)).sub hFi)
  have hWi : IntervalIntegrable (fun u : ℝ => W (V u.toNNReal)) volume 0 t :=
    (((intervalIntegrable_const.add (hRi.const_mul _)).sub (hci.const_mul _)).add hFi)
  have hY : (∫ u in (0:ℝ)..t, Y (V u.toNNReal)) = -q*μ*t+(1+l/2)*J-r/2*I₁-K := by
    unfold Y
    rw [intervalIntegral.integral_sub ((intervalIntegrable_const.add (hci.const_mul _)).sub (hRi.const_mul _)) hFi,
      intervalIntegral.integral_sub (intervalIntegrable_const.add (hci.const_mul _)) (hRi.const_mul _),
      intervalIntegral.integral_add intervalIntegrable_const (hci.const_mul _),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    simp [smul_eq_mul,I₁,J,K] <;> ring
  have hW : (∫ u in (0:ℝ)..t, W (V u.toNNReal)) = q*μ*t+r/2*I₁-l/2*J+K := by
    unfold W
    rw [intervalIntegral.integral_add ((intervalIntegrable_const.add (hRi.const_mul _)).sub (hci.const_mul _)) hFi,
      intervalIntegral.integral_sub (intervalIntegrable_const.add (hRi.const_mul _)) (hci.const_mul _),
      intervalIntegral.integral_add intervalIntegrable_const (hRi.const_mul _),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    simp [smul_eq_mul,I₁,J,K] <;> ring
  have hH : (∫ u in (0:ℝ)..t, markedLeftH q μ l r rem c dr (V u.toNNReal)) =
      ((-q*μ*t+(1+l/2)*J-r/2*I₁-K),(q*μ*t+r/2*I₁-l/2*J+K,Z)) := by
    have hWiG : IntervalIntegrable (fun u : ℝ => (W (V u.toNNReal),dr.marks (V u.toNNReal))) volume 0 t := by
      have hC : Continuous (fun u : ℝ => W (V u.toNNReal)) := by
        unfold W
        exact (((continuous_const.add (continuous_const.mul (hR.comp (hV.fst.comp continuous_real_toNNReal)))).sub
          (continuous_const.mul (hc.comp (hV.snd.fst.comp continuous_real_toNNReal)))).add
          (dr.driver_lip.continuous.comp (hV.comp continuous_real_toNNReal)))
      exact (hC.prodMk (dr.marks_lip.continuous.comp (hV.comp continuous_real_toNNReal))).intervalIntegrable _ _
    have hh : (∫ u in (0:ℝ)..t, markedLeftH q μ l r rem c dr (V u.toNNReal)) =
        ((∫ u in (0:ℝ)..t, Y (V u.toNNReal)),((∫ u in (0:ℝ)..t, W (V u.toNNReal)),Z)) := by
      change (∫ u in (0:ℝ)..t, (Y (V u.toNNReal),(W (V u.toNNReal),dr.marks (V u.toNNReal)))) = _
      simp only [Z,intervalIntegral.integral_of_le (show 0 ≤ (t:ℝ) from t.2)]
      rw [integral_pair hYi.1 hWiG.1,integral_pair hWi.1 hGi.1]
    rw [hh,hY,hW]
  change ((V t).1 = (V 0).1+Real.sqrt q*b+(r+2)*I₀+(∫ u in (0:ℝ)..t, markedLeftG q μ l r rem c dr (V u.toNNReal)) ∧
      (V t).2 = (V 0).2+b • markedLeftNoise ι q+I₀ • markedLeftSingular ι r+
        ∫ u in (0:ℝ)..t, markedLeftH q μ l r rem c dr (V u.toNNReal)) ↔ _
  rw [hG,hH]
  dsimp only [markedLeftNoise,markedLeftSingular]
  rw [hI]
  constructor
  · rintro ⟨hx,he⟩
    have hy := congrArg Prod.fst he
    have hw := congrArg (fun v => v.2.1) he
    have hz := congrArg (fun v => v.2.2) he
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_zero,add_zero] at hy hw hz
    exact ⟨by rw [hx]; ring,by rw [hy]; ring,by rw [hw]; ring,hz⟩
  · rintro ⟨hx,hy,hw,hz⟩
    refine ⟨by rw [hx]; ring,Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
      rw [hy]; ring
    · simp only [Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
      rw [hw]; ring
    · simp only [Prod.snd_add,Prod.smul_snd,smul_zero,add_zero]
      exact hz

end IGBlueprint.Lib.N21_1Pair
