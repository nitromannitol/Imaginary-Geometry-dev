import IGBlueprint.Lib.N10_1Params
import InteractingSLE.Spec.Ito.Localize

/-! Smooth observable for the whole stopped interval. The generator estimate
only uses interior states after reaching the width threshold. Between time
zero and that threshold the two opening images can coincide. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N10_1

variable {nL nR : ℕ} (K : CapObs nL nR)

def liftRatio (u : ℝ) : ℝ := 1 + (u - 1) * Real.smoothTransition (u - 1)

theorem one_le_liftRatio (u : ℝ) : 1 ≤ liftRatio u := by
  unfold liftRatio
  rcases le_total u 1 with h|h
  · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),mul_zero,add_zero]
  · exact le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr h) (Real.smoothTransition.nonneg _))

theorem liftRatio_of_two {u : ℝ} (hu : 2 ≤ u) : liftRatio u = u := by
  rw [liftRatio,Real.smoothTransition.one_of_one_le (by linarith),mul_one,add_sub_cancel]

theorem contDiff_liftRatio : ContDiff ℝ 3 liftRatio :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

def liveRegion : Set (Pt nL nR) :=
  {z | 0 < cH K z ∧ 0 < c1 K z - cW K z ∧ 0 < c2 K z - c1 K z}

theorem isOpen_liveRegion : IsOpen (liveRegion K) :=
  (isOpen_lt continuous_const (contDiff_cH K (n := 0)).continuous).inter
    ((isOpen_lt continuous_const ((contDiff_c1 K (n := 0)).sub (contDiff_cW K)).continuous).inter
      (isOpen_lt continuous_const ((contDiff_c2 K (n := 0)).sub (contDiff_c1 K)).continuous))

def liveJ (z : Pt nL nR) : ℝ :=
  cY K z + (K.B / (2 * K.α * liftRatio (cA K z)) + K.b / (cN K z - 1))

def livePhi (z : Pt nL nR) : ℝ := cE K z * (1 / 4 + (liveJ K z) ^ K.α)

variable {K} {z : Pt nL nR}

theorem live_N_pos (hz : z ∈ liveRegion K) : 0 < cN K z - 1 := by
  rw [cN,div_sub_one hz.1.ne']
  apply div_pos _ hz.1
  unfold cH
  linarith [hz.2.2]

theorem liveJ_pos (hz : z ∈ liveRegion K) (hα : 0 < K.α) (hB : 0 ≤ K.B) (hb : 0 ≤ K.b) :
    0 < liveJ K z := by
  have hA : 0 < liftRatio (cA K z) := zero_lt_one.trans_le (one_le_liftRatio _)
  exact add_pos_of_pos_of_nonneg (div_pos hz.1 hz.2.1)
    (add_nonneg (div_nonneg hB (by positivity)) (div_nonneg hb (live_N_pos hz).le))

theorem livePhi_pos (hz : z ∈ liveRegion K) (hα : 0 < K.α) (hB : 0 ≤ K.B) (hb : 0 ≤ K.b) :
    0 < livePhi K z :=
  mul_pos (Real.exp_pos _) (add_pos (by norm_num) (Real.rpow_pos_of_pos (liveJ_pos hz hα hB hb) _))

theorem contDiffAt_cA (hz : z ∈ liveRegion K) : ContDiffAt ℝ 3 (cA K) z :=
  ((contDiff_cR K).sub (contDiff_cL K)).contDiffAt.div (contDiff_cH K).contDiffAt hz.1.ne'

theorem contDiffOn_livePhi (hα : 0 < K.α) (hB : 0 ≤ K.B) (hb : 0 ≤ K.b) :
    ContDiffOn ℝ 3 (livePhi K) (liveRegion K) := by
  intro p hp
  have hH := (contDiff_cH K (n := 3)).contDiffAt (x := p)
  have hY : ContDiffAt ℝ 3 (cY K) p :=
    hH.div ((contDiff_c1 K).sub (contDiff_cW K)).contDiffAt hp.2.1.ne'
  have hN : ContDiffAt ℝ 3 (fun z => cN K z - 1) p :=
    (((contDiff_c2 K).sub (contDiff_cR K)).contDiffAt.div hH hp.1.ne').sub contDiffAt_const
  have hA : 0 < liftRatio (cA K p) := zero_lt_one.trans_le (one_le_liftRatio _)
  have hJ : ContDiffAt ℝ 3 (liveJ K) p :=
    hY.add ((contDiffAt_const.div
      (contDiffAt_const.mul (contDiff_liftRatio.contDiffAt.comp p (contDiffAt_cA hp)))
        (mul_ne_zero (mul_ne_zero two_ne_zero hα.ne') hA.ne')).add
      (contDiffAt_const.div hN (live_N_pos hp).ne'))
  have hE : ContDiffAt ℝ 3 (cE K) p := by
    have h : ContDiffAt ℝ 3 (fun z : Pt nL nR => K.a * (z.1.2 - Real.log (cH K z))) p :=
      contDiffAt_const.mul (contDiff_fst.snd.contDiffAt.sub (hH.log hp.1.ne'))
    exact Real.contDiff_exp.contDiffAt.comp p h
  exact (hE.mul (contDiffAt_const.add
    (hJ.rpow_const_of_ne (liveJ_pos hp hα hB hb).ne'))).contDiffWithinAt

theorem livePhi_germ (hz : z ∈ liveRegion K) (hA : 2 < cA K z) :
    livePhi K =ᶠ[𝓝 z] phi K := by
  filter_upwards [(contDiffAt_cA hz).continuousAt.eventually (lt_mem_nhds hA)] with p hp
  unfold livePhi liveJ
  rw [liftRatio_of_two hp.le]
  rfl

theorem livePhi_gen (hz : z ∈ liveRegion K) (hA : 2 < cA K z) :
    InteractingSLE.Ito.itoGen (livePhi K) z (lamX K z) =
      InteractingSLE.Ito.itoGen (phi K) z (lamX K z) :=
  InteractingSLE.Ito.itoGen_congr (livePhi_germ hz hA) _

end IGBlueprint.Lib.N10_1
