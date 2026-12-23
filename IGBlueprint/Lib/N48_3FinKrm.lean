import IGBlueprint.Lib.N48_3FinKrn
import IGBlueprint.Lib.N48_2FinWrd
import IGBlueprint.Lib.N11_1RepConvHid

/-!
# Node 48.3, `KernStep`: the mean of the two new banks is a force mean

`banks_mean`: the mean of `twoNewBanks` as a sum of arguments. `force_banks`: in the chart of the half path its negative, with the turn
of the chart, is the force mean of the critical pair, with the additional mass `n (K - 4)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N11_1Rep (harm_arg tendsto_arg_left tendsto_arg_right)

variable {K L R W : ℝ}

theorem tw {f : ℂ → ℝ} {F : Filter ℂ} {l l' : ℝ} (h : Tendsto f F (𝓝 l)) (e : l = l') : Tendsto f F (𝓝 l') := e ▸ h

/-- The sum of arguments. -/
def bk (K L R W : ℝ) (n : ℤ) (z : ℂ) : ℝ := -((1 + crit K) * lam K) + π⁻¹ * ((crit K * lam K + n * period (dual K)) * (z - R).arg +
  2 * lam K * (z - W).arg + (crit K * lam K - n * period (dual K)) * (z - L).arg)

theorem banks_mean (hLW : L ≤ W) (hWR : W ≤ R) (n : ℤ) {z : ℂ} (hz : z ∈ H) : (twoNewBanks K L R W n).mean z = bk K L R W n z := by
  have hv := N48_2Fin.valid_banks K L R W n
  obtain ⟨u, hu, huu⟩ := InteractingSLE.PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hv
  rw [huu _ (N25_6Fin.mean_spec hv) hz]
  refine (huu (bk K L R W n) ⟨?_, ?_, fun x hx => ?_⟩ hz).symm
  · intro w hw
    have h1 := fun c : ℝ => harm_arg c w hw
    have h2 : ∀ (c : ℝ) {f : ℂ → ℝ}, InnerProductSpace.HarmonicAt f w → InnerProductSpace.HarmonicAt (fun z => c * f z) w :=
      fun c f hf => by simpa [Pi.smul_def, smul_eq_mul] using hf.const_smul (c := c)
    have h3 : InnerProductSpace.HarmonicAt (fun _ : ℂ => -((1 + crit K) * lam K)) w := InnerProductSpace.harmonicAt_const _
    exact h3.add (h2 _ (((h2 _ (h1 R)).add (h2 _ (h1 W))).add (h2 _ (h1 L))))
  · refine ⟨|-((1 + crit K) * lam K)| + |π⁻¹| * (|crit K * lam K + n * period (dual K)| * π + |2 * lam K| * π +
      |crit K * lam K - n * period (dual K)| * π), fun z _ => ?_⟩
    unfold bk
    have h1 : ∀ (c : ℝ) (y : ℂ), |c * y.arg| ≤ |c| * π := fun c y => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (h1 _ _) (h1 _ _))) (h1 _ _))
  · have hx' : x ≠ L ∧ x ≠ W ∧ x ≠ R := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact hx (by simp [twoNewBanks])
    have key : ∀ aR aW aL : ℝ, Tendsto (fun w : ℂ => (w - R).arg) (𝓝[H] (x : ℂ)) (𝓝 aR) → Tendsto (fun w : ℂ => (w - W).arg) (𝓝[H] (x : ℂ)) (𝓝 aW) →
        Tendsto (fun w : ℂ => (w - L).arg) (𝓝[H] (x : ℂ)) (𝓝 aL) → Tendsto (bk K L R W n) (𝓝[H] (x : ℂ)) (𝓝 (-((1 + crit K) * lam K) +
          π⁻¹ * ((crit K * lam K + n * period (dual K)) * aR + 2 * lam K * aW + (crit K * lam K - n * period (dual K)) * aL))) :=
      fun aR aW aL h1 h2 h3 => (((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).const_mul _ |>.const_add _
    have hpi := Real.pi_ne_zero
    simp only [twoNewBanks]
    rcases lt_or_gt_of_ne hx'.1 with h1 | h1
    · have := key _ _ _ (tendsto_arg_right (h1.trans_le (hLW.trans hWR))) (tendsto_arg_right (h1.trans_le hLW)) (tendsto_arg_right h1)
      rw [ite_eq_left h1]
      refine tw this ?_
      field_simp; ring
    rw [ite_eq_right h1.not_gt]
    rcases lt_or_gt_of_ne hx'.2.2 with h3 | h3
    swap
    · have := key _ _ _ (tendsto_arg_left h3) (tendsto_arg_left (hWR.trans_lt h3)) (tendsto_arg_left h1)
      rw [ite_eq_left h3]
      refine tw this ?_
      ring
    rw [ite_eq_right h3.not_gt]
    rcases lt_or_gt_of_ne hx'.2.1 with h2 | h2
    · have := key _ _ _ (tendsto_arg_right h3) (tendsto_arg_right h2) (tendsto_arg_left h1)
      rw [ite_eq_left h2]
      refine tw this ?_
      field_simp; ring
    · have := key _ _ _ (tendsto_arg_right h3) (tendsto_arg_left h2) (tendsto_arg_left h1)
      rw [ite_eq_right h2.not_gt]
      refine tw this ?_
      field_simp; ring

/-- The period in units of the height. -/
theorem period_dual (hK : 0 < K) : period (dual K) = lam K * (K - 4) := by
  have h1 : √(16 / K) = 4 / √K := by
    rw [Real.sqrt_div (by norm_num), show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : √K ≠ 0 := (Real.sqrt_pos.2 hK).ne'
  have h3 : √K * √K = K := Real.mul_self_sqrt hK.le
  unfold period chi dual lam QuantumZipper.chiC InteractingSLE.sleLambda
  rw [h1]
  field_simp
  nlinarith

theorem bb_eq : bb K = (1 + crit K) * lam K := by
  have e : ∑ i, (criticalPair K).ρR i = crit K := by
    exact Fin.sum_univ_one (fun i : Fin 1 => (criticalPair K).ρR i)
  show π * (1 + ∑ i, (criticalPair K).ρR i) / √K = _
  rw [e]
  unfold lam InteractingSLE.sleLambda
  ring

/-- **The negative of the mean of the two banks is the force mean.** -/
theorem force_banks {x : HalfPath} (hx : x.valid) (hK : 0 < K) {t : ℝ≥0} {W : ℝ} (hW : W ∈ Icc (x.edge .left t) (x.edge .right t)) (n : ℤ) {z : ℂ}
    (hz : x.g t z ∈ H) : x.forceMean K (criticalPair K) (bb K) t W (n * (K - 4)) z =
      -(twoNewBanks K (x.edge .left t) (x.edge .right t) W n).mean (x.g t z) - chi K * x.argDeriv t z := by
  rw [banks_mean hW.1 hW.2 n hz, bb_eq]
  have e1 : ∀ s : Side, x.mark s 0 t = x.edge s t := fun s => by
    unfold HalfPath.mark
    rw [ite_eq_left (by rw [abs_zero]; exact N29_4Fin.extent_nonneg hx s t)]
  have e2 : ∀ (s : Side) (y : ℂ), x.weightedArgs (criticalPair K) s t y = crit K * (y - x.edge s t).arg := fun s y => by
    rw [← e1 s]
    cases s
    · exact Fin.sum_univ_one (fun i : Fin 1 => (((criticalPair K).atSide .left).get i).2 * (y - x.mark .left (((criticalPair K).atSide .left).get i).1 t).arg)
    · exact Fin.sum_univ_one (fun i : Fin 1 => (((criticalPair K).atSide .right).get i).2 * (y - x.mark .right (((criticalPair K).atSide .right).get i).1 t).arg)
  unfold HalfPath.forceMean bk
  simp only [e2, period_dual hK]
  have h2 : π⁻¹ * lam K = (√K)⁻¹ := by
    unfold lam InteractingSLE.sleLambda
    have := Real.pi_ne_zero
    field_simp
  rw [← h2]
  ring

end IGBlueprint.Lib.N48_3Fin
