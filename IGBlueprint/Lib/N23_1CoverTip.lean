import IGBlueprint.Lib.N23_1CoverNear
import IGBlueprint.Lib.N23_1AccessAtCut
import IGBlueprint.Lib.N29_1Near

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- The lifted tip read through the actual normalized inverse cover chart. -/
def radialCoverTip (W : Angle) (t : ℝ≥0) : ℂ := radialCoverInv W t (W t)

theorem radialCoverTip_exp {W : Angle} {t : ℝ≥0} (hW : Continuous W) (hg : diskGenerated W t) :
    Complex.exp (Complex.I*radialCoverTip W t) = radialTip W t := by
  have h := (radialCoverInv_spec hW hg).2.2.2.2.2.1 (W t : ℂ) (by simp)
  rw [show Complex.exp (Complex.I*(W t : ℂ)) = cis (W t) by unfold cis; rw [mul_comm]] at h
  exact h

/-- In a short normalized window the lifted tip is read by a single
continuous logarithm of its ratio to the instantaneous driver. -/
theorem radialCoverTip_eq_log {W : Angle} {t : ℝ≥0} (hW : Continuous W) (hg : diskGenerated W t)
    {ε : ℝ} (hε : ε ≤ 1/4) (hnear : ∀ z ∈ D, ‖radialInv W t z-z‖ ≤ ε) :
    radialTip W t / cis (W t) ∈ Complex.slitPlane ∧
    radialCoverTip W t = (W t : ℂ)-Complex.I*Complex.log (radialTip W t / cis (W t)) := by
  let z := cis (W t)
  have hz : z ∈ closure D := RadSew.mem_closure_D_cis _
  have hzne : z ≠ 0 := Complex.exp_ne_zero _
  let L := radialCoverLog W t z
  have hL := radialCoverLog_norm_le hW hg hε hnear z hz
  have hLim := (Complex.abs_im_le_norm L).trans hL
  have him : -π < L.im ∧ L.im < π := by
    obtain ⟨h1,h2⟩ := abs_le.1 hLim
    constructor <;> linarith [Real.pi_gt_three]
  have he : Complex.exp L = radialTip W t / z := by
    have he := (radialCoverLog_spec hW hg).2.2 z hz
    rw [if_neg hzne] at he
    exact he
  refine ⟨?_,?_⟩
  · change radialTip W t / z ∈ Complex.slitPlane
    rw [←he,Complex.exp_mem_slitPlane,(toIocMod_eq_self Real.two_pi_pos).2]
    · exact him.2.ne
    · constructor
      · exact him.1
      · linarith [him.2]
  · unfold radialCoverTip radialCoverInv
    rw [show Complex.exp (Complex.I*(W t : ℂ)) = z by unfold z cis; rw [mul_comm], ←he,
      Complex.log_exp him.1 him.2.le]

/-- Short-window continuity is a consequence of continuity of the
actual generated radial tip and the single normalized branch. -/
theorem continuousOn_radialCoverTip_short {W : Angle} {T : ℝ≥0} (hW : Continuous W)
    (hg : ∀ t ≤ T, diskGenerated W t) (hc : ContinuousOn (radialTip W) (Iic T))
    {κ : ℝ} (hκ : 0 < κ) (hκ80 : κ ≤ 1/80) (hT : (T : ℝ) ≤ κ^2)
    (hosc : ∀ r ≤ T, |W r-W 0| ≤ κ) : ContinuousOn (radialCoverTip W) (Iic T) := by
  have hdata (t : ℝ≥0) (ht : t ∈ Iic T) := radialCoverTip_eq_log hW (hg t ht)
    (ε := 20*κ) (by linarith) (N29_1.radialInv_near_of_osc hW hκ (by linarith)
      ((NNReal.coe_le_coe.2 ht).trans hT) (fun r hr => hosc r.toNNReal (le_trans
        (Real.toNNReal_le_iff_le_coe.2 hr.2) ht)))
  have hcis : Continuous (fun t => cis (W t)) := by
    unfold cis
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hW).mul continuous_const)
  have hratio : ContinuousOn (fun t => radialTip W t / cis (W t)) (Iic T) :=
    hc.div hcis.continuousOn (fun t _ => Complex.exp_ne_zero _)
  have hl : ContinuousOn (fun t => Complex.log (radialTip W t / cis (W t))) (Iic T) :=
    fun t ht => (hratio t ht).clog (hdata t ht).1
  have hread : ContinuousOn (fun t => (W t : ℂ)-Complex.I*Complex.log (radialTip W t / cis (W t))) (Iic T) :=
    (Complex.continuous_ofReal.comp hW).continuousOn.sub (continuousOn_const.mul hl)
  exact hread.congr fun t ht => (hdata t ht).2

/-- A uniformly small actual radial window has its entire normalized
lift contained in the corresponding cap around the initial driver. -/
theorem radialCoverTip_small {W : Angle} {t : ℝ≥0} (hW : Continuous W) (hg : diskGenerated W t)
    {κ : ℝ} (hκ : 0 < κ) (hκ80 : κ ≤ 1/80) (ht : (t : ℝ) ≤ κ^2)
    (hosc : ∀ r ≤ t, |W r-W 0| ≤ κ) :
    ‖radialCoverTip W t-(W 0 : ℂ)‖ ≤ 61*κ := by
  have hnear : ∀ z ∈ D, ‖radialInv W t z-z‖ ≤ 20*κ :=
    N29_1.radialInv_near_of_osc hW hκ (by linarith) ht (fun r hr => hosc r.toNNReal
      (Real.toNNReal_le_iff_le_coe.2 hr.2))
  have h1 := radialCoverInv_norm_sub_le hW hg (ε := 20*κ) (by linarith) hnear
    (z := (W t : ℂ)) (by simp)
  have h2 : ‖(W t : ℂ)-(W 0 : ℂ)‖ ≤ κ := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hosc t le_rfl
  have h3 := norm_sub_le_norm_sub_add_norm_sub (radialCoverTip W t) (W t : ℂ) (W 0 : ℂ)
  change ‖radialCoverTip W t-(W t : ℂ)‖ ≤ _ at h1
  linarith

/-- The lifted short window starts at the original real driver. -/
theorem radialCoverTip_zero {W : Angle} (hW : Continuous W) (hg : diskGenerated W 0) :
    radialCoverTip W 0 = (W 0 : ℂ) := by
  have hnear := N29_1.radialInv_near_of_osc hW (c := 0) (κ := 1/80)
    (by norm_num) (by norm_num) (by norm_num) (fun r hr => by
      rw [NNReal.coe_zero] at hr
      rw [le_antisymm hr.2 hr.1,Real.toNNReal_zero,sub_self,abs_zero]
      norm_num)
  have hread := (radialCoverTip_eq_log hW hg (ε := 20*(1/80)) (by norm_num) hnear).2
  rw [radialTip_at_zero hg,div_self (show cis (W 0) ≠ 0 from Complex.exp_ne_zero _),Complex.log_one,mul_zero,sub_zero] at hread
  exact hread

end IGBlueprint.Lib.N23_1
