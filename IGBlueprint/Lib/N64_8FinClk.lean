import IGBlueprint.Lib.N64_8FinLif

/-!
# Node 64.8: the radial time of a time of the lift

`arc_eq`: the lift up to the clock of `s` covers the arc of the radial path up to `s`. `arc_inj`: the arc determines the time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N57_2Fin (Kap liftC)

local notation "I" => unitInterval

variable {r : Radial} {κ : ℝ≥0 → ℝ} {u : ℂ}

/-- The clock of the lift, read as a change of clock of the radial path. -/
theorem kap_clk (k : Kap r κ) {s : ℝ≥0} (hs : 0 < s) : N62_7Fin.Clk fun q => (ki κ (κ s * q) : ℝ) / s := by
  have hs' : (0:ℝ) < s := hs
  have h0 := kap_nonneg k s
  have hp : 0 < κ s := by rw [← k.zero]; exact k.mono hs
  have hm : ∀ q ∈ Icc (0:ℝ) 1, κ s * q ∈ Ico (0:ℝ) 1 := fun q hq =>
    ⟨mul_nonneg h0 hq.1, (mul_le_of_le_one_right h0 hq.2).trans_lt (k.lt s)⟩
  have hmono : MonotoneOn (fun q => (ki κ (κ s * q) : ℝ) / s) (Icc 0 1) := fun p hp q hq hpq => by
    refine div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 ?_) hs'.le
    rw [← k.mono.le_iff_le, k_ki k (hm p hp), k_ki k (hm q hq)]
    exact mul_le_mul_of_nonneg_left hpq h0
  refine ⟨hmono, fun q hq => ⟨by positivity, (div_le_one hs').2 (NNReal.coe_le_coe.2 ?_)⟩, fun y hy => ?_⟩
  · rw [← k.mono.le_iff_le, k_ki k (hm q hq)]; exact mul_le_of_le_one_right h0 hq.2
  · let v : ℝ≥0 := ⟨s * y, mul_nonneg hs'.le hy.1⟩
    have hv : v ≤ s := mul_le_of_le_one_right hs'.le hy.2
    refine ⟨κ v / κ s, ⟨div_nonneg (kap_nonneg k v) h0, (div_le_one hp).2 (k.mono.monotone hv)⟩, ?_⟩
    dsimp only
    rw [mul_div_cancel₀ _ hp.ne', ki_eq k]
    exact mul_div_cancel_left₀ y hs'.ne'

/-- **The lift covers the arc.** -/
theorem arc_eq (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 2 * u.arg) (k : Kap r κ) (s : ℝ≥0) :
    ((liftC r).part 0 (κ s)).map (coverDisk u) = r.arc s := by
  have hm : ∀ q ∈ Icc (0:ℝ) 1, κ s * q ∈ Ico (0:ℝ) 1 := fun q hq =>
    ⟨mul_nonneg (kap_nonneg k s) hq.1, (mul_le_of_le_one_right (kap_nonneg k s) hq.2).trans_lt (k.lt s)⟩
  have h1 : ∀ q ∈ Icc (0:ℝ) 1, coverDisk u ((liftC r).run (0 + (κ s - 0) * q)) = pt (r.tip (ki κ (κ s * q))) := fun q hq => by
    rw [zero_add, sub_zero, ← cover_run hA h0 k, k_ki k (hm q hq)]
  have h2 : ContinuousOn (fun q => pt (r.tip (ki κ (κ s * q)))) (Icc 0 1) :=
    (OnePoint.continuous_coe.comp hw.tip_cont).comp_continuousOn ((ki_cont k).comp (by fun_prop) hm)
  have h3 : ((liftC r).part 0 (κ s)).map (coverDisk u) = Curve.ofFun fun q => coverDisk u ((liftC r).run (0 + (κ s - 0) * q)) :=
    N62_7Fin.map_ofFun (((N59_2Fin.continuous_run _).comp (by fun_prop)).continuousOn) (h2.congr h1)
  rw [h3]
  unfold Radial.arc
  rcases (zero_le : 0 ≤ s).eq_or_lt with hs | hs
  · subst hs
    refine N32_3Fin.ofFun_congr fun q hq => ?_
    rw [h1 q hq, k.zero, zero_mul]
    have : ki κ 0 = 0 := by rw [← k.zero]; exact ki_eq k 0
    rw [this, NNReal.coe_zero, zero_mul, Real.toNNReal_zero]
  · have hg : Continuous fun v : ℝ => pt (r.tip ((s:ℝ) * v).toNNReal) :=
      OnePoint.continuous_coe.comp (hw.tip_cont.comp (continuous_real_toNNReal.comp (by fun_prop)))
    refine N62_7Fin.ofFun_reparam hg.continuousOn (kap_clk k hs) fun q hq => ?_
    rw [h1 q hq]
    rw [mul_div_cancel₀ _ (NNReal.coe_pos.2 hs).ne', Real.toNNReal_coe]

/-- **The arc determines the time.** -/
theorem arc_inj (hw : Whole r) (hA : AllGen r.W) {s t : ℝ≥0} (e : r.arc s = r.arc t) : s = t := by
  have h1 := congrArg Curve.trace e
  rw [hw.arc_trace, hw.arc_trace] at h1
  exact (N51_1Fin.Tre.dom_of_tips hA hA (OnePoint.coe_injective.image_injective h1)).1

end IGBlueprint.Lib.N64_8Fin
