import IGBlueprint.Lib.N79_1FodrLft
import IGBlueprint.Lib.N45_1Fin
import IGBlueprint.Lib.N46_3FinDrv
import IGBlueprint.Lib.N46_3FinChn
import IGBlueprint.Lib.N34_5FinSamLvl

/-!
# Node 79.1, second line: the driver of a traversal of the disc

The driver `w` of the extended traversal `lf v c` (node 45.1), read from the time `0` on, is the radial driver of `c`: at the time `0` the domain is the
disc, so the clock is `0` there and the chart is the identity (`time_zero`, `f_id`). `driven_of`: `Driven v c`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fodr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Foa (left Inner Driven)
open IGBlueprint.Lib.N45_1Fin (chart lg bd phys_time time_phys phys_mono phys_cont mem_cl_D zero_D pt_mem_cl)

/-- The identity is the normalized chart of the disc. -/
theorem id_norm : normalizedDisk (win D) 0 id := by
  have e : onSphere (win D) = disc := by
    show pt '' interior D = pt '' D
    rw [show interior D = D from (isOpen_ball : IsOpen (ball (0:ℂ) 1)).interior_eq]
  have e1 : localCoord id = id := rfl
  have hr : IsRegion disc := SphereRiemann.isRegion_disc
  refine ⟨?_, rfl, ?_⟩
  · rw [e]
    exact ⟨hr, hr, bijOn_id _, continuousOn_id, fun z _ _ => by rw [e1]; exact differentiableAt_id⟩
  · rw [e1]; simp

variable {v : ℝ} {c : ℝ → ℂ} {w : ℝ → ℝ} (H : Inner v c)
include H

theorem time_zero (hc : (lf v c).clock) : (lf v c).time 0 = 0 := by
  have h := (hc.2.2.2 ((lf v c).time 0)).1
  rw [InwardLift.regionAt, phys_time hc, In.dom_zero H] at h
  exact N34_5Fin.lvl_eq h id_norm

theorem phys_zero (hc : (lf v c).clock) : (lf v c).phys 0 = 0 := by
  have h := phys_time hc 0
  rwa [time_zero H hc] at h

/-- **The chart at the time `0` is the identity of the closed disc.** -/
theorem f_id (hc : (lf v c).clock) {z : ℂ} (hz : z ∈ closure D) : (lf v c).f 0 (pt z) = pt z := by
  have h := hc.2.2.2 0
  rw [InwardLift.regionAt, phys_zero H hc, In.dom_zero H] at h
  have h1 : EqOn (fun z => (lf v c).f 0 (pt z)) pt D := fun y hy => N46_3Fin.chart_same id_norm h.1 hy
  exact h1.of_subset_closure (h.2.comp OnePoint.continuous_coe.continuousOn fun y hy => pt_mem_cl hy) OnePoint.continuous_coe.continuousOn
    subset_closure subset_rfl hz

theorem lg_zero (hc : (lf v c).clock) {z : ℂ} (hz : z ∈ D) : lg ((lf v c).f 0) 0 z = 0 := by
  obtain ⟨h1, h2, h3⟩ := (chart hc 0).lg_spec
  have h4 : ∀ y ∈ D, localCoord ((lf v c).f 0) y = y := fun y hy => congrArg value (f_id H hc (subset_closure hy))
  have h5 : ∀ y ∈ D, Complex.exp (lg ((lf v c).f 0) 0 y) = 1 := fun y hy => by
    rw [h3 y hy]
    by_cases h0 : y = 0
    · rw [ite_eq_left h0, (chart hc 0).norm.2.2]; simp
    · rw [ite_eq_right h0, h4 y hy, div_self h0]
  rw [N29_1.eqOn_of_exp_const (convex_ball (0:ℂ) 1).isPreconnected h1.continuousOn h5 zero_D z hz, h2]; simp

/-- **The driver starts at the angle of the curve.** -/
theorem w_zero (hw : (lf v c).drives w) : w 0 = v := by
  obtain ⟨h1, h2⟩ := N46_3Fin.drv_val (s := 0) hw
  have h3 : bd ((lf v c).f 0) 0 (cis (w 0)) = 0 := by
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => (lg_zero H hw.1 (mem_ball_zero_iff.2 ?_)).symm)
    have h3 := N46_3Fin.inc_pos n
    have h4 : (N46_3Fin.inc n : ℝ) ≤ 1 := by
      unfold N46_3Fin.inc; push_cast; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  rw [h2, h3, sub_zero, InwardLift.liftAt, phys_zero H hw.1]
  show (Lv v c 0).im = v
  rw [In.L_neg H le_rfl]; simp

/-- **The driver of a traversal of the disc.** -/
theorem driven_of (hw : (lf v c).drives w) : Driven v c fun r : ℝ≥0 => w r := by
  have hc := hw.1
  have h0 := (hw.2.2 0).2.2.2
  simp only [zero_add] at h0
  have hσ0 : ∀ t : ℝ≥0, 0 ≤ (lf v c).phys t := fun t => (phys_zero H hc).symm.le.trans ((phys_mono hc).monotone t.2)
  have hW : Continuous fun r : ℝ≥0 => w r := hw.2.1.comp NNReal.continuous_coe
  have key : ∀ t : ℝ≥0, radialTip (fun r : ℝ≥0 => w r) t = c ((lf v c).phys t) := fun t => by
    have hcl : cis (w t) ∈ closure D := RadSew.mem_closure_D_cis _
    have h1 := (h0 t).2.1 _ hcl
    have h2 : (lf v c).f t (pt (cis (w t))) = pt ((lf v c).X ((lf v c).phys t)) := (hw.2.2 t).1
    rw [h2, In.X_pos H (hσ0 t), f_id H hc (RadSew.radialInv_mem_closure hW (h0 t).1.1 hcl)] at h1
    exact (OnePoint.coe_injective h1).symm
  have hσc : Continuous fun t : ℝ≥0 => (lf v c).phys t := (phys_cont hc).comp NNReal.continuous_coe
  refine ⟨hW, w_zero H hw, fun t => (h0 t).1, ?_, fun t => (lf v c).phys t, hσc, fun a b hab => phys_mono hc (NNReal.coe_lt_coe.2 hab),
    phys_zero H hc, key⟩
  rw [show radialTip (fun r : ℝ≥0 => w r) = fun t : ℝ≥0 => c ((lf v c).phys t) from funext key]
  exact H.cont.comp_continuous hσc hσ0

end IGBlueprint.Lib.N79_1Fodr
