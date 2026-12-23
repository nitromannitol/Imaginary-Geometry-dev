import IGBlueprint.Lib.N50_2FinCva
import IGBlueprint.Lib.N50_2FinFld
import IGBlueprint.Lib.N50_2FinSit
import IGBlueprint.Lib.N48_4FinDck
import IGBlueprint.Lib.N5_3FinDisk

/-!
# Node 50.2: the lift of the common disk of a host, in logarithmic coordinates: the upper disk

`Mh d`: the chart of the upper disk on the round disk with center at the target. It is injective on the closed disk (the host is clean), and its image
is the window of the upper disk. `Gh d`: the chart of the common disk in the logarithmic plane of the lower disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open Complex (exp)
open IGBlueprint.Lib.N5_3Fin (ofRound toRound)
open QuantumZipper.CA (cayley cayleyInv)

theorem chart_cl {l : Lens} (hv : l.valid) (hc : IsCompact (closure (points l.dom))) (z : ℂ) {x : Sph} (hx : x ∈ closure half) :
    l.chartAt z x = pt (exp (unpack (l.chart x)) + z) := by
  show translate z (expPacked (l.chart x)) = _
  rw [← (N48_4Fin.lens_point hv hc hx).1, N29_5Fin.packed_eq, N34_5FinPrj.expPacked_pk, N29_5Fin.unpack_pk]
  rfl

/-- The turn of the disk at the target. -/
def trn (d : Host) : ℂ := cis (2 * d.q.arg)

/-- The chart of the upper disk on the round disk. -/
def Mh (d : Host) (w : ℂ) : ℂ := exp (unpack (d.C.chart (diskToHalf d.q (pt (trn d * w))))) + d.z - d.u

/-- The chart of the common disk in the logarithmic plane of the lower disk. -/
def Gh (d : Host) (z : ℂ) : ℂ := unpack (d.V.chart (exchange (toV d (ofRound z))))

theorem trn_norm (d : Host) : ‖trn d‖ = 1 := N34_5FinDsk.norm_cis _
theorem trn_ne (d : Host) : trn d ≠ 0 := fun h => by have := trn_norm d; rw [h] at this; simp at this

theorem trn_ball (d : Host) {w : ℂ} (h : w ∈ ball (0:ℂ) 1) : trn d * w ∈ D := by
  show _ ∈ ball (0:ℂ) 1
  rw [mem_ball_zero_iff] at h ⊢; rw [norm_mul, trn_norm, one_mul]; exact h

theorem trn_cball (d : Host) {w : ℂ} (h : w ∈ closedBall (0:ℂ) 1) : trn d * w ∈ closure D := cD (by
  rw [mem_closedBall_zero_iff] at h ⊢; rw [norm_mul, trn_norm, one_mul]; exact h)

variable {d : Host}

theorem toHalf_cl (hq : d.q ∈ H) {w : ℂ} (h : w ∈ closedBall (0:ℂ) 1) : diskToHalf d.q (pt (trn d * w)) ∈ closure half := by
  have h1 : MapsTo (fun z : ℂ => diskToHalf d.q (pt z)) D half := fun z hz => N49_1Fin.toHalf_D hq ▸ mem_image_of_mem _ hz
  exact h1.closure ((N59_2Fin.continuous_diskToHalf _ hq).comp OnePoint.continuous_coe) (trn_cball d h)

section

variable (hc : d.clean) (S : Site d)
include hc S

theorem Mh_eq {w : ℂ} (h : w ∈ closedBall (0:ℂ) 1) : d.inC (diskToHalf d.q (pt (trn d * w))) = pt (Mh d w + d.u) := by
  rw [Host.inC, chart_cl hc.2.1.1.1 S.cptC _ (toHalf_cl S.q_mem h)]
  unfold Mh; rw [sub_add_cancel]

theorem Mh_cont : ContinuousOn (Mh d) (closedBall 0 1) := by
  have h1 : ContinuousOn (fun w : ℂ => unpack (d.C.chart (diskToHalf d.q (pt (trn d * w))))) (closedBall 0 1) :=
    (N48_4Fin.lens_cont hc.2.1.1.1 S.cptC).comp ((N59_2Fin.continuous_diskToHalf _ S.q_mem).comp
      (OnePoint.continuous_coe.comp (continuous_const.mul continuous_id))).continuousOn fun w hw => toHalf_cl S.q_mem hw
  exact ((Complex.continuous_exp.comp_continuousOn h1).add continuousOn_const).sub continuousOn_const

theorem Mh_inj : InjOn (Mh d) (closedBall 0 1) := fun x hx y hy e => by
  have h1 : d.inC (diskToHalf d.q (pt (trn d * x))) = d.inC (diskToHalf d.q (pt (trn d * y))) := by
    rw [Mh_eq hc S hx, Mh_eq hc S hy, e]
  have h2 := hc.2.2.2.1 (toHalf_cl S.q_mem hx) (toHalf_cl S.q_mem hy) h1
  exact mul_left_cancel₀ (trn_ne d) (OnePoint.coe_injective (N36_2Fin.inj_toHalf S.q_mem h2))

theorem Mh_zero : Mh d 0 = 0 := by
  have h1 := Mh_eq hc S (mem_closedBall_self zero_le_one)
  rw [mul_zero, N49_1Fin.toHalf_zero, S.q_eq] at h1
  have h2 := OnePoint.coe_injective h1
  linear_combination -h2

/-- The image is the window of the upper disk. -/
theorem Mh_img : Mh d '' ball 0 1 = {w | w + d.u ∈ points (d.C.window d.z)} := by
  have h1 := N34_5FinPrj.img_window hc.2.1.1.1 d.z
  ext w; constructor
  · rintro ⟨v, hv, rfl⟩
    have h2 : diskToHalf d.q (pt (trn d * v)) ∈ half := N49_1Fin.toHalf_D S.q_mem ▸ mem_image_of_mem _ (trn_ball d hv)
    have h3 : d.inC (diskToHalf d.q (pt (trn d * v))) ∈ pt '' points (d.C.window d.z) := h1 ▸ mem_image_of_mem _ h2
    rw [Mh_eq hc S (ball_subset_closedBall hv)] at h3
    obtain ⟨p, hp, e⟩ := h3
    show Mh d v + d.u ∈ points (d.C.window d.z)
    rw [← OnePoint.coe_injective e]; exact hp
  · intro hw
    obtain ⟨x, hx, e⟩ := h1.symm ▸ (mem_image_of_mem pt hw : pt (w + d.u) ∈ pt '' points (d.C.window d.z))
    rw [← N49_1Fin.toHalf_D S.q_mem] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    have hv' : (trn d)⁻¹ * v ∈ ball (0:ℂ) 1 := by
      have : v ∈ ball (0:ℂ) 1 := hv
      rw [mem_ball_zero_iff] at this ⊢; rw [norm_mul, norm_inv, trn_norm, inv_one, one_mul]; exact this
    refine ⟨_, hv', ?_⟩
    have h2 := Mh_eq hc S (ball_subset_closedBall hv')
    rw [mul_inv_cancel_left₀ (trn_ne d)] at h2
    exact (add_right_cancel (OnePoint.coe_injective (e.symm.trans h2))).symm

theorem Mh_open : IsOpen (Mh d '' ball 0 1) := by
  rw [Mh_img hc S]
  exact (d.C.window d.z).2.preimage (continuous_id.add continuous_const)

theorem Mh_diff : DifferentiableOn ℂ (Mh d) (ball 0 1) := by
  have h1 : ∀ w ∈ ball (0:ℂ) 1, Mh d w = d.C.project (N33_1Fin.dh d.q (trn d * w)) + d.z - d.u := fun w hw => by
    have h2 : trn d * w ≠ 1 := fun h => N33_1Fin.one_sub_ne (trn_ball d hw) (by rw [h, sub_self])
    unfold Mh; rw [N33_1Fin.diskToHalf_pt h2]; rfl
  refine DifferentiableOn.congr ?_ h1
  have h3 : DifferentiableOn ℂ (fun w => N33_1Fin.dh d.q (trn d * w)) (ball 0 1) := fun w hw => by
    unfold N33_1Fin.dh
    have := N33_1Fin.one_sub_ne (trn_ball d hw)
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.div (by fun_prop) (by fun_prop) this)
  have h4 : DifferentiableOn ℂ d.C.project H := (N34_5FinDsk.lift_conf hc.2.1.1.1).1.cexp
  exact ((h4.comp h3 fun w hw => N33_1Fin.dh_mem S.q_mem (trn_ball d hw)).add_const _).sub_const _

end

end IGBlueprint.Lib.N50_2Fin
