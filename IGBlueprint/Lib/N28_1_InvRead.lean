import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.N23_1DiskAccess

/-! A joint Borel reader of a radial inverse at every closed-disk
point. Approximation by interior inputs gives the original continuous
closed chart on every generated path. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N28_1InvRead

/-- Squeeze any supplied complex point strictly into the open disk. -/
def squeeze (n : ℕ) (z : ℂ) : ℂ := ((1-1/((n:ℝ)+2))/max 1 ‖z‖) • z

theorem squeeze_mem (n : ℕ) (z : ℂ) : squeeze n z∈D := by
  have hden : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left ..)
  have hp : 0<(1:ℝ)/((n:ℝ)+2) := by positivity
  have hle : 1/((n:ℝ)+2)≤1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  rw [D,mem_ball_zero_iff,squeeze,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sub_nonneg.2 hle) hden.le)]
  calc
    _≤(1-1/((n:ℝ)+2))/max 1 ‖z‖ * max 1 ‖z‖ := mul_le_mul_of_nonneg_left (le_max_right ..) (div_nonneg (sub_nonneg.2 hle) hden.le)
    _=1-1/((n:ℝ)+2) := div_mul_cancel₀ _ hden.ne'
    _<1 := by linarith

theorem continuous_squeeze (n : ℕ) : Continuous (squeeze n) := by
  unfold squeeze
  exact (continuous_const.div (continuous_const.max continuous_norm) (fun z=>ne_of_gt (one_pos.trans_le (le_max_left 1 ‖z‖)))).smul continuous_id

theorem squeeze_tendsto {z : ℂ} (hz : z∈closure D) : Tendsto (fun n=>squeeze n z) atTop (𝓝 z) := by
  have hz' : ‖z‖≤1 := by rwa [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at hz
  have h : Tendsto (fun n : ℕ=>1/((n:ℝ)+2)) atTop (𝓝 0) := by
    convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1) using 1
    funext n
    simp [Function.comp_def]
    ring
  have h' := ((tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub h).smul_const z
  simpa [squeeze,max_eq_left hz'] using h'

theorem measurable_of_disk_reads {F : Angle → ℂ → ℂ} (hc : ∀ W,Continuous (F W))
    (hm : ∀ z,Measurable fun W=>F W z) : Measurable (fun p : Angle × ℂ=>F p.1 p.2) := by
  have h : Measurable (Function.uncurry fun (z : ℂ) (W : Angle)=>F W z) :=
    measurable_uncurry_of_continuous_of_measurable hc hm
  exact h.comp measurable_swap

theorem continuous_squeezed_read (s : ℝ≥0) (n : ℕ) (W : Angle) :
    Continuous (fun z : ℂ=>radialInv (N20_1T.toC W) s (squeeze n z)) := by
  have hd : DifferentiableOn ℂ (radialInv (N20_1T.toC W) s) D :=
    radialInv_differentiableOn (RadSew.contW (N20_1T.toC W).continuous s)
  exact hd.continuousOn.comp_continuous (continuous_squeeze n) (fun z=>squeeze_mem n z)

theorem measurable_point_read (s : ℝ≥0) {z : ℂ} (hz : ‖z‖<1) :
    Measurable (fun W : Angle=>radialInv (N20_1T.toC W) s z) := by
  have h : Measurable (fun w : C(ℝ≥0, ℝ)=>radialInv w s z) :=
    (N20_1T.continuous_radialInv_point s hz).measurable
  exact h.comp N20_1T.measurable_toC

/-- The continuous interior inverse on each of the squeezed inputs is
jointly measurable in the point and the driver. -/
theorem measurable_squeezed_inv (s : ℝ≥0) (n : ℕ) :
    Measurable (fun p : Angle × ℂ=>radialInv (N20_1T.toC p.1) s (squeeze n p.2)) :=
  measurable_of_disk_reads (F:=fun W z=>radialInv (N20_1T.toC W) s (squeeze n z))
    (continuous_squeezed_read s n)
    (fun z=>measurable_point_read s (mem_ball_zero_iff.1 (squeeze_mem n z)))

/-- Joint closed-chart readout at an arbitrary input. -/
def invRead (s : ℝ≥0) (p : Angle × ℂ) : ℂ :=
  limUnder atTop fun n : ℕ=>radialInv (N20_1T.toC p.1) s (squeeze n p.2)

theorem measurable_invRead (s : ℝ≥0) : Measurable (invRead s) :=
  (StronglyMeasurable.limUnder (l:=atTop) (f:=fun (n : ℕ) (p : Angle × ℂ)=>
    radialInv (N20_1T.toC p.1) s (squeeze n p.2))
    (fun n=>(measurable_squeezed_inv s n).stronglyMeasurable)).measurable

theorem invRead_eq {s : ℝ≥0} {W : Angle} (hW : Continuous W) (hg : diskGenerated W s)
    {z : ℂ} (hz : z∈closure D) : invRead s (W,z)=radialInv W s z := by
  unfold invRead
  rw [N20_1T.toC_of_continuous hW]
  exact ((hg.1 z hz).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨squeeze_tendsto hz,
    Eventually.of_forall fun n=>subset_closure (squeeze_mem n z)⟩)).limUnder_eq

end IGBlueprint.Lib.N28_1InvRead
