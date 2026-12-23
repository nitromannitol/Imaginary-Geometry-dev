import IGBlueprint.Lib.N72_3FinNulDefs
import IGBlueprint.Lib.N21_1RestartMeanLimit

/-!
# Node 72.8, `CarryStep`: the chart is a measurable function of the record

`meas_inv`: the inverse map of the record at a point which may depend on the record. `meas_lr`: the lifted argument of the inverse map (`logRatio`), as a limit of sums of principal
arguments along the segment from `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Wca

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_1RestartMean (recW continuous_recW measurable_recCode)
open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.RMk (Rec)

/-- The driver at the end of the record. -/
def lastW (z : Rec) : ℝ := recW z z.1

theorem meas_last : Measurable lastW := measurable_decodeAngle_eval.comp (measurable_recCode.prodMk measurable_fst)

theorem meas_inv {v : Rec → ℂ} (hv : Measurable v) (hD : ∀ z, v z ∈ D) : Measurable fun z : Rec => radialInv (recW z) z.1 (v z) := by
  have h := measurable_diskInvRead.comp (measurable_recCode.prodMk (measurable_fst.prodMk hv))
  have e : (fun z : Rec => radialInv (recW z) z.1 (v z)) = diskInvRead ∘ fun z : Rec => (InteractingSLE.Sec2.Assembly.enc z.2.1.1, z.1, v z) := funext fun z =>
    (ite_eq_left (hD z)).symm
  rw [e]; exact h

/-- The lifted argument of the inverse map of the record. -/
def lrz (z : Rec) (v : ℂ) : ℝ := (logRatio D (radialInv (recW z) z.1) (-(z.1 : ℝ)) v).im

/-- The quotient of the inverse map. -/
def quo (z : Rec) (v : ℂ) : ℂ := if v = 0 then Complex.exp (-(z.1 : ℝ) : ℝ) else radialInv (recW z) z.1 v / v

theorem quo_exp (z : Rec) {v : ℂ} (hv : v ∈ D) : quo z v = Complex.exp (logRatio D (radialInv (recW z) z.1) (-(z.1 : ℝ)) v) := by
  obtain ⟨-, h0, h1⟩ := logRatio_radialInv (RadSew.contW (continuous_recW z) z.1)
  unfold quo
  split_ifs with h
  · rw [h, h0]
  · rw [h1 v hv, ite_eq_right h]

theorem meas_quo {v : Rec → ℂ} (hv : Measurable v) (hD : ∀ z, v z ∈ D) : Measurable fun z : Rec => quo z (v z) := by
  refine Measurable.ite (hv (measurableSet_singleton 0)) ?_ ((meas_inv hv hD).div hv)
  exact Complex.measurable_exp.comp (Complex.measurable_ofReal.comp (measurable_fst.coe_nnreal_real.neg))

/-- The sums of the principal arguments. -/
def sums (z : Rec) (v : ℂ) (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, (quo z (((i + 1 : ℕ) / N : ℝ) * v) / quo z (((i : ℕ) / N : ℝ) * v)).arg

theorem seg_mem {v : ℂ} (hv : v ∈ D) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (s : ℂ) * v ∈ D := by
  have h1 := mem_ball_zero_iff.1 hv
  refine mem_ball_zero_iff.2 ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg v) hs.2).trans_lt h1

theorem sums_lim (z : Rec) {v : ℂ} (hv : v ∈ D) : Tendsto (sums z v) atTop (𝓝 (lrz z v)) := by
  obtain ⟨h2, h0, -⟩ := logRatio_radialInv (RadSew.contW (continuous_recW z) z.1)
  set L := logRatio D (radialInv (recW z) z.1) (-(z.1 : ℝ)) with hL
  set γ : ℝ → ℂ := fun s => L ((s : ℂ) * v) with hγ
  have cγ : ContinuousOn γ (Icc 0 1) := h2.continuousOn.comp (by fun_prop) fun s hs => seg_mem hv hs
  have uc := isCompact_Icc.uniformContinuousOn_of_continuous cγ
  obtain ⟨δ, hδ, h3⟩ := Metric.uniformContinuousOn_iff.1 uc π Real.pi_pos
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop M] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le M).trans_lt hN
  have m : ∀ i : ℕ, i ≤ N → (i / N : ℝ) ∈ Icc (0 : ℝ) 1 := fun i hi => ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hi)⟩
  have hstep : ∀ i ∈ Finset.range N, (quo z (((i + 1 : ℕ) / N : ℝ) * v) / quo z (((i : ℕ) / N : ℝ) * v)).arg = (γ ((i + 1 : ℕ) / N)).im - (γ ((i : ℕ) / N)).im := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    have m1 := m (i + 1) hi'
    have m2 := m i hi'.le
    rw [quo_exp z (seg_mem hv m1), quo_exp z (seg_mem hv m2), ← Complex.exp_sub]
    have h4 : dist (γ ((i + 1 : ℕ) / N)) (γ ((i : ℕ) / N)) < π := h3 _ m1 _ m2 (by
      rw [Real.dist_eq, show (((i + 1 : ℕ) : ℝ) / N - (i : ℕ) / N) = 1 / N by push_cast; ring, abs_of_pos (by positivity)]
      rw [div_lt_iff₀ hN0]
      have h5 : 1 / δ < N := hM.trans (by exact_mod_cast hN)
      rw [div_lt_iff₀ hδ] at h5; linarith)
    rw [dist_eq_norm] at h4
    have h5 := (Complex.abs_im_le_norm _).trans_lt h4
    rw [abs_lt] at h5
    rw [← Complex.log_im, Complex.log_exp h5.1 h5.2.le, Complex.sub_im]
  show _ = sums z v N
  unfold sums
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub fun i : ℕ => (γ ((i : ℕ) / N)).im]
  have e1 : γ ((N : ℕ) / N) = L v := by simp only [hγ]; rw [div_self hN0.ne', Complex.ofReal_one, one_mul]
  have e2 : γ ((0 : ℕ) / N) = L 0 := by simp [hγ]
  rw [e1, e2, h0, Complex.ofReal_im, sub_zero]; rfl

theorem meas_lr {v : Rec → ℂ} (hv : Measurable v) (hD : ∀ z, v z ∈ D) : Measurable fun z : Rec => lrz z (v z) := by
  -- the sums, with the parameters cut so that the points stay in the disk
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, Measurable fun z : Rec => quo z ((s : ℂ) * v z) := fun s hs => meas_quo (hv.const_mul _) fun z => seg_mem (hD z) hs
  refine measurable_of_tendsto_metrizable (f := fun N z => sums z (v z) N) (fun N => ?_) (tendsto_pi_nhds.2 fun z => sums_lim z (hD z))
  unfold sums
  refine Finset.measurable_sum _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le i).trans_lt hi'
  exact Complex.measurable_arg.comp ((h1 _ ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hi')⟩).div
    (h1 _ ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hi'.le)⟩))

end IGBlueprint.Lib.N72_8Fin.Wca
