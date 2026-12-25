import IGBlueprint.Lib.N27_5BankCross
import IGBlueprint.Lib.N27_5BankRay
import IGBlueprint.Lib.N21_2FinLocal
import IGBlueprint.Lib.N21_2FinRestart

/-! # Persistence into a pocket: the easy cases

The exterior mean at a point is left continuous in time at a time when the point is still in the
exterior. A connected chart off the trace is lost all at once. If it is not lost, or is lost
immediately after the time of the chart, the persistence of the boundary values is immediate. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_2Fin

variable {e : PlaneRay}

/-- The exterior mean at a point is continuous in time while the point is exterior. -/
theorem extMean_continuousOn (he : e.generated) (hX : Continuous e.X) {p : Seed} (hq : 0 < p.q)
    {c : ℝ} {z : ℂ} (hz : z ∈ e.exterior c) (s : ℝ) :
    ContinuousOn (fun u => e.extMean p u z) (Icc s c) := by
  obtain ⟨d, hd, hB⟩ := Metric.isOpen_iff.1 (isOpen_exterior he c) z hz
  have hcl : closedBall z (d / 2) ⊆ e.exterior c := (closedBall_subset_ball (by linarith)).trans hB
  have L : Loc p e z (d / 2) c :=
    ⟨he, hX, hq, half_pos hd, fun u hu => hcl.trans (exterior_anti e hu.le)⟩
  have hzz : z ∈ ball z (d / 2 / 2) := mem_ball_self (by linarith)
  intro v hv
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk, hbump⟩ := L.exists_bump hzz (show 0 < ε / 3 by linarith)
  set W : Window := ⟨ball z (d / 2 / 2), isOpen_ball⟩ with hWdef
  have hsc : s ≤ c := hv.1.trans hv.2
  have hT : s + (((c - s).toNNReal : ℝ≥0) : ℝ) = c := by
    rw [Real.coe_toNNReal _ (by linarith)]; ring
  have hW : points W ⊆ e.exterior (s + (((c - s).toNNReal : ℝ≥0) : ℝ)) := by
    rw [hT]
    exact ((ball_subset_ball (by linarith)).trans ball_subset_closedBall).trans hcl
  have hc := tested_cont he hX hq s (c - s).toNNReal hW (toWin (tests k) hk)
  rw [hT] at hc
  have h1 : Tendsto (fun u => ∫ x, e.extMean p u x * tests k x) (𝓝[Icc s c] v)
      (𝓝 (∫ x, e.extMean p v x * tests k x)) := (hc v hv).tendsto
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.1 h1 (ε / 3) (by linarith)] with u hu h3
  have h4 := hbump u (hcl.trans (exterior_anti e hu.2))
  have h5 := hbump v (hcl.trans (exterior_anti e hv.2))
  rw [Real.dist_eq] at h3 ⊢
  have t1 := abs_sub_le (e.extMean p u z) (∫ x, e.extMean p u x * tests k x) (e.extMean p v z)
  have t2 := abs_sub_le (∫ x, e.extMean p u x * tests k x) (∫ x, e.extMean p v x * tests k x)
    (e.extMean p v z)
  rw [abs_sub_comm (∫ x, e.extMean p v x * tests k x) (e.extMean p v z)] at t2
  linarith

/-- The exterior mean at an exterior point is left continuous in time. -/
theorem extMean_tendsto_left (he : e.generated) (hX : Continuous e.X) {p : Seed} (hq : 0 < p.q)
    {b : ℝ} {z : ℂ} (hz : z ∈ e.exterior b) :
    Tendsto (fun u => e.extMean p u z) (𝓝[<] b) (𝓝 (e.extMean p b z)) := by
  have h := extMean_continuousOn he hX hq hz (b - 1) b ⟨by linarith, le_rfl⟩
  refine h.tendsto.mono_left ?_
  rw [← nhdsWithin_Ico_eq_nhdsLT (show b - 1 < b by linarith)]
  exact nhdsWithin_mono _ Ico_subset_Icc_self

/-- A preconnected set off the trace at time `t` is, at every earlier time, inside the exterior or
disjoint from it. -/
theorem subset_exterior_of_mem {V : Set ℂ} (hV : IsPreconnected V) {s t : ℝ} (hst : s ≤ t)
    (hout : V ⊆ e.outside t) {z : ℂ} (hz : z ∈ V) (hzs : z ∈ e.exterior s) : V ⊆ e.exterior s := by
  refine exterior_connect hV ?_ hz hzs
  refine Set.disjoint_left.2 fun x hx hxs => hout hx ?_
  exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hst)) hxs

/-- The loss time is the same at all points of such a set which is lost by the time `t`. -/
theorem loss_const {V : Set ℂ} (hV : IsPreconnected V) {t : ℝ} (hout : V ⊆ e.outside t)
    (hlost : ∀ w ∈ V, w ∉ e.exterior t) {z w : ℂ} (hz : z ∈ V) (hw : w ∈ V) :
    e.loss z = e.loss w := by
  have key : ∀ x ∈ V, ∀ y ∈ V, ∀ s, x ∈ e.exterior s → y ∈ e.exterior s := by
    intro x hx y hy s hs
    rcases le_or_gt s t with hst | hst
    · exact subset_exterior_of_mem hV hst hout hx hs hy
    · exact absurd (exterior_anti e hst.le hs) (hlost x hx)
  unfold PlaneRay.loss
  congr 1
  ext s
  exact ⟨key z hz w hw s, key w hw z hz s⟩

/-- A point lost immediately after the time `b` keeps the mean it had at time `b`. -/
theorem mean_eq_of_loss_eq (he : e.generated) (hX : Continuous e.X) {p : Seed} (hq : 0 < p.q)
    {b t : ℝ} (hbank : e.hasBanks p t) {z : ℂ} (hzb : z ∈ e.exterior b) (hzt : z ∉ e.exterior t)
    (hzo : z ∈ e.outside t) (hloss : e.loss z = b) : e.mean p t z = e.mean p b z := by
  have h1 := hbank.2 z ⟨hzo, hzt⟩
  rw [hloss] at h1
  have h2 := tendsto_nhds_unique h1 (extMean_tendsto_left he hX hq hzb)
  rw [h2, PlaneRay.mean, if_pos hzb]

end IGBlueprint.PrintedIV.P8d
