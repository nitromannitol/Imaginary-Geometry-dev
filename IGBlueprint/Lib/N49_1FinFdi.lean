import IGBlueprint.Lib.N49_1FinRml
import IGBlueprint.Lib.N49_1FinTot
import IGBlueprint.Lib.N27_1Q9

/-!
# Node 49.1: the field of the cut and the field in the disk of the new target

`hF K y`: the inverse of `diskTargetField K y`. `field_hF`: the field of the cut is `hF` of the turned field of the rest.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint.Lib.N33_1Fin (dh hd dh_mem dh_hd hd_dh sub_star_ne sub_star_ne' one_sub_ne hasDerivAt_dh points_dWin injOn_dh)
open IGBlueprint.Lib.N36_2Fin.Rad (rot bij_turn turn_mem)

variable {K : ℝ} {y : ℂ}

/-- The field in the half-plane of a field in the disk. -/
def hF (K : ℝ) (y : ℂ) (h : DiskField) : HField := pullAdd hWin (hd y) (fun z => -chi K * (-(π/2) + 2 * (1 - hd y z).arg)) h

theorem hd_mem (hy : y ∈ H) : MapsTo (hd y) H D := fun _ hz => mem_ball_zero_iff.2 (N47_2Fin.norm_hd_lt hy hz)

theorem star_ne (hy : y ∈ H) {z : ℂ} (hz : z ∈ H) : z - star y ≠ 0 := sub_star_ne' hy (subset_closure hz)

theorem hd_diff (hy : y ∈ H) : DifferentiableOn ℂ (hd y) H :=
  (differentiableOn_id.sub (differentiableOn_const _)).div (differentiableOn_id.sub (differentiableOn_const _)) fun _ hz => star_ne hy hz

theorem hd_inj (hy : y ∈ H) : InjOn (hd y) H := fun a ha b hb e => by
  rw [← dh_hd hy (star_ne hy ha), e, dh_hd hy (star_ne hy hb)]

theorem dh_diff : DifferentiableOn ℂ (dh y) D := fun _ hz => (hasDerivAt_dh (one_sub_ne hz)).differentiableAt.differentiableWithinAt

theorem lift1 (K : ℝ) : ContinuousOn (fun z : ℂ => -chi K * (π/2 - 2 * (1 - z).arg)) D :=
  continuousOn_const.mul (continuousOn_const.sub ((Cu.arg_cont continuousOn_id fun _ hz => hz).const_smul (2:ℝ)))

theorem lift2 (K : ℝ) (hy : y ∈ H) : ContinuousOn (fun z : ℂ => -chi K * (-(π/2) + 2 * (1 - hd y z).arg)) H :=
  continuousOn_const.mul (continuousOn_const.add ((Cu.arg_cont (hd_diff hy).continuousOn (hd_mem hy)).const_smul (2:ℝ)))

theorem dtf_eq (K : ℝ) (y : ℂ) (g : HField) : diskTargetField K y g = pullAdd dWin (dh y) (fun z : ℂ => -chi K * (π/2 - 2 * (1 - z).arg)) g :=
  N14_1.pullAdd_congrOn (points_dWin ▸ fun _ hz => N33_1Fin.localCoord_diskToHalf hz) (fun _ _ => rfl) g

theorem hF_dtf (K : ℝ) (hy : y ∈ H) (g : HField) : hF K y (diskTargetField K y g) = g := by
  have k := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := dWin) (W := hWin) (points_dWin ▸ dh_diff) (points_dWin ▸ injOn_dh hy)
    (points_dWin ▸ fun z hz => dh_mem hy hz) (points_dWin ▸ lift1 K) (g := hd y) (hd_diff hy) (hd_inj hy) (points_dWin ▸ hd_mem hy) (lift2 K hy) g
  unfold hF
  rw [dtf_eq, k]
  refine (N14_1.pullAdd_congrOn (fun z hz => dh_hd hy (star_ne hy hz)) (fun z _ => ?_) _).trans (N27_1Q9.pull_id g)
  ring

theorem dtf_hF (K : ℝ) (hy : y ∈ H) (h : DiskField) : diskTargetField K y (hF K y h) = h := by
  have k := N4_6FieldCompose.pullAdd_comp (U := dWin) (V := hWin) (W := dWin) (f := hd y) (g := dh y) (hd_diff hy) (hd_inj hy)
    (points_dWin ▸ hd_mem hy) (lift2 K hy) (points_dWin ▸ dh_diff) (points_dWin ▸ injOn_dh hy)
    (points_dWin ▸ fun z hz => dh_mem hy hz) (points_dWin ▸ lift1 K) h
  rw [dtf_eq]
  unfold hF
  rw [k]
  have e : ∀ z ∈ D, hd y (dh y z) = z := fun z hz => hd_dh hy (one_sub_ne hz)
  refine (N14_1.pullAdd_congrOn (points_dWin ▸ fun z hz => e z hz) (points_dWin ▸ fun z hz => ?_) _).trans (N27_1Q9.pull_id h)
  simp only [e z hz]; ring

/-- The turned field of the rest. -/
def nf (K c : ℝ) (h : DiskField) : DiskField := rot (-c) (chi K * c) h

/-- **The field of the cut.** -/
theorem field_hF {a : OneCut} (h : Cu a) (K : ℝ) (g : HField) :
    a.field K g = hF K a.v (nf K (2*π - a.V) (a.r.rechart 0 (chi K) 0 a.t (diskTargetField K a.u g))) := by
  set R := a.r.rechart 0 (chi K) 0 a.t (diskTargetField K a.u g)
  have hy := h.v_mem
  have e3 : a.field K g = pullAdd hWin (FF a) (fun z => -chi K * a.α z) R :=
    N14_1.pullAdd_congrOn (fun z hz => h.F_coord hz) (fun _ _ => rfl) _
  have k := N4_6FieldCompose.pullAdd_comp (U := dWin) (V := dWin) (W := hWin) (f := fun w => cis (-(2*π - a.V)) * w)
    (a := fun _ => chi K * (2*π - a.V)) (bij_turn _).1 (bij_turn _).2.injOn (bij_turn _).2.mapsTo continuousOn_const (g := hd a.v)
    (hd_diff hy) (hd_inj hy) (points_dWin ▸ hd_mem hy) (lift2 K hy) R
  rw [e3]
  unfold hF nf rot
  rw [k]
  refine N14_1.pullAdd_congrOn (fun z _ => ?_) (fun z hz => ?_) _
  · show cis a.V * hd a.v z = cis (-(2*π - a.V)) * hd a.v z
    rw [show -(2*π - a.V) = a.V + -(2*π) by ring, cis_add, cis_neg, cis_two_pi, inv_one, mul_one]
  · show -chi K * a.α z = _
    rw [h.α_eq hz]; unfold fullTurn; ring

/-! ### Measurability -/

/-- `hF` as one function. -/
def hFm (K : ℝ) (p : DiskField × ℂ) : HField := hF K (sn p.2) p.1

theorem meas_hFm (K : ℝ) : Measurable (hFm K) := by
  have hs : Measurable fun v => star (sn v) := Complex.continuous_conj.measurable.comp meas_sn
  have hh : ∀ z, Measurable fun v => hd (sn v) z := fun z => (measurable_const.sub meas_sn).div (measurable_const.sub hs)
  exact N29_2.measurable_pullAdd_chartFamily (Ω := ℂ) (U := dWin) (V := hWin) (fun v => hd (sn v))
    (fun v z => -chi K * (-(π/2) + 2 * (1 - hd (sn v) z).arg)) (fun v => hd_diff (sn_mem v)) (fun v => hd_inj (sn_mem v))
    (fun v => points_dWin ▸ hd_mem (sn_mem v)) (fun z _ => hh z) (fun v => lift2 K (sn_mem v))
    (fun z _ => ((Complex.measurable_arg.comp ((hh z).const_sub 1)).const_mul 2).const_add _ |>.const_mul _)

/-- `nf` as one function. -/
def nfm (K : ℝ) (p : DiskField × ℝ) : DiskField := nf K p.2 p.1

theorem meas_nfm (K : ℝ) : Measurable (nfm K) := by
  have h := (N36_2Fin.Rad.meas_rot2 K).comp ((measurable_fst.prodMk measurable_snd.neg : Measurable fun p : DiskField × ℝ => (p.1, -p.2)))
  have e : nfm K = N36_2Fin.Rad.rr K ∘ fun p : DiskField × ℝ => (p.1, -p.2) := by
    funext p
    show rot (-p.2) (chi K * p.2) p.1 = rot (-p.2) (-(chi K * -p.2)) p.1
    congr 1; ring
  rw [e]; exact h

end IGBlueprint.Lib.N49_1Fin
