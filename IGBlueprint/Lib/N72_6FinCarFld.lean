import IGBlueprint.Lib.N72_6FinFibTrn
import IGBlueprint.Lib.N72_5FinFeq
import IGBlueprint.Lib.N25_6FinRed
import IGBlueprint.Lib.N66_1FinRCel

/-!
# Node 72.6, `CarryStep`: the field of the walk is the field of the cell

`outC_ech`: the outward field in the chart of a cell, from the field of the disc. `field_cell`: in a half disc along the bank the field of the walk, read through the
local inverse of the chart, is the outward field of the cell. `back_cell`: a boundary value of it is one of the outward field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Car

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N72_6Fin.Fib
open IGBlueprint.Lib.N72_5Fin (passageField)
open IGBlueprint.Lib.N46_3Fin (cy cy_bij dpts toH)

variable {p : ConeProfile} {x : DiskPair} {Z : BankPair} {C : Chamber} {d : RoundCell} {f : SphereMap} {a : ℂ → ℝ}

/-- The outward field of a cell from the field of the disc. -/
theorem outC_ech (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : Lift H (localCoord d.f) d.arg) :
    outC p d x = pullAdd hWin (ech d) (corr p d) (-x.2) := by
  have hG := gch_conf h hC hf
  rw [outC_eq h hC hf hg, toH, N4_6FieldCompose.pullAdd_comp cy_bij.1 cy_bij.2.injOn cy_maps continuousOn_const hG.hol hG.inj hG.maps (corr_cont h hC hf hg)]
  exact N21_2Fin.pullAdd_congr_window _ (fun z hz => cy_gch h hC hf hz) fun z _ => zero_add _

/-- The added function of the passage field. -/
def padd (p : ConeProfile) (f : SphereMap) (a : ℂ → ℝ) (y : ℂ) : ℝ :=
  let z := localCoord f y
  let L := coverTurn z
  period (dual p.K)/2 - chi (dual p.K)*(π/2-2*z.arg+L.im+a y) - p.circular.strength p.K*L.im + p.b*L.re

theorem passage_eq : passageField p x f a = pullAdd hWin (localCoord (coneProjection ∘ f)) (padd p f a) (-x.2) := rfl

/-- The chart of the walk, projected to the disc. -/
theorem proj_val (hp : ∀ z ∈ H, f (pt z) = pt (localCoord f z)) (hm : MapsTo (localCoord f) H H) {z : ℂ} (hz : z ∈ H) :
    localCoord (coneProjection ∘ f) z = Complex.exp (coverTurn (localCoord f z)) := by
  show value (coneProjection (f (pt z))) = _
  rw [hp z hz, cone_pt (ne0 (hm hz))]; rfl

theorem turn_neg {z : ℂ} (hz : z ∈ H) : (coverTurn z).re < 0 := by
  have h2 : (coverTurn z).re = -(z.im / Complex.normSq z) := by simp [coverTurn, Complex.div_re, neg_div]
  rw [h2]; exact neg_neg_of_pos (div_pos hz (Complex.normSq_pos.2 (ne0 hz)))

theorem padd_cont (hd : DifferentiableOn ℂ (localCoord f) H) (hm : MapsTo (localCoord f) H H) (ha : ContinuousOn a H) : ContinuousOn (padd p f a) H := by
  have c1 : ContinuousOn (fun z => coverTurn (localCoord f z)) H := continuousOn_const.div hd.continuousOn fun y hy => ne0 (hm hy)
  have c2 : ContinuousOn (fun z => (localCoord f z).arg) H := N57_2Fin.arg_contH.comp hd.continuousOn hm
  exact ((continuousOn_const.sub (continuousOn_const.mul (((continuousOn_const.sub (continuousOn_const.mul c2)).add (Complex.continuous_im.comp_continuousOn c1)).add ha))).sub
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn c1))).add (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn c1))

theorem arg_ninv {z : ℂ} (hz : z ∈ H) : (-z⁻¹).arg = π - z.arg := by
  have h1 : 0 < z.im := hz
  have h2 : z.arg ≠ π := fun e => by have := (Complex.arg_eq_pi_iff.1 e).2; linarith
  have h3 : (z⁻¹).im < 0 := by rw [Complex.inv_im]; exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.2 (ne0 hz))
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h3, Complex.arg_inv, ite_eq_right h2]; ring

/-- **The two added functions agree.** -/
theorem add_eq (hK : 0 < p.K) {ζ z : ℂ} (hz : z ∈ H) (he : localCoord f ζ = localCoord d.f z) :
    padd p f a ζ + -chi (dual p.K) * (d.arg z - a ζ) = corr p d z := by
  unfold padd corr
  dsimp only
  rw [he, arg_ninv hz, N72_5Fin.chi_dual' hK]
  unfold period
  rw [N72_5Fin.chi_dual' hK]
  ring

theorem cap_up {y : ℝ} {r : ℝ} {z : ℂ} (hz : z ∈ points (hCap r)) : (y : ℂ) + z ∈ H := by rw [cap_pts] at hz; exact N66_1Fin.half_up hz

/-- **The field of the walk is the field of the cell.** -/
theorem field_cell (hK : 0 < p.K) (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : Lift H (localCoord d.f) d.arg)
    (hp : ∀ z ∈ H, f (pt z) = pt (localCoord f z)) (hd : DifferentiableOn ℂ (localCoord f) H) (hm : MapsTo (localCoord f) H H)
    (hi : InjOn (localCoord (coneProjection ∘ f)) H) (ha : ContinuousOn a H) {V : Window} (hV : V ≤ hWin) {G : HField}
    (hG : restrictField V G = restrictField V (passageField p x f a)) {y r : ℝ} {Ξ : ℂ → ℂ} {A : ℂ → ℝ}
    (k1 : DifferentiableOn ℂ Ξ (halfDisk r)) (k2 : InjOn Ξ (halfDisk r)) (k3 : MapsTo Ξ (halfDisk r) (points V)) (k4 : ContinuousOn A (halfDisk r))
    (k5 : ∀ z ∈ halfDisk r, localCoord f (Ξ z) = localCoord d.f (y + z)) (k6 : ∀ z ∈ halfDisk r, A z = d.arg (y + z) - a (Ξ z)) :
    coordField (hCap r) Ξ A (chi (dual p.K)) G = coordField (hCap r) (fun z => (y : ℂ) + z) (fun _ => 0) (chi (dual p.K)) (outC p d x) := by
  rw [← cap_pts] at k1 k2 k3 k4 k5 k6
  have q1 : ContinuousOn (fun z => -chi (dual p.K) * A z) (points (hCap r)) := continuousOn_const.mul k4
  have q2 : DifferentiableOn ℂ (localCoord (coneProjection ∘ f)) (points hWin) :=
    (((differentiableOn_const _).div hd fun y hy => ne0 (hm hy)).cexp).congr fun z hz => proj_val hp hm hz
  have q3 : MapsTo (localCoord (coneProjection ∘ f)) (points hWin) (points dWin) := fun z hz => by
    rw [dpts, proj_val hp hm hz]
    show _ ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]; exact turn_neg (hm hz)
  have e1 : coordField (hCap r) Ξ A (chi (dual p.K)) G = pullAdd (hCap r) Ξ (fun z => -chi (dual p.K) * A z) (passageField p x f a) := by
    show pullAdd (hCap r) Ξ (fun z => -chi (dual p.K) * A z) G = _
    rw [← N25_6Fin.pullAdd_restr k1 k2 k3 hV q1 G, hG, N25_6Fin.pullAdd_restr k1 k2 k3 hV q1]
  have w1 : MapsTo (ech d) (points hWin) (points dWin) := fun z hz => by rw [dpts]; exact ech_D h hC hf hz
  have e2 : coordField (hCap r) (fun z => (y : ℂ) + z) (fun _ => 0) (chi (dual p.K)) (outC p d x) =
      pullAdd (hCap r) (fun z => (y : ℂ) + z) (fun z => -chi (dual p.K) * 0) (pullAdd hWin (ech d) (corr p d) (-x.2)) := by rw [outC_ech h hC hf hg]; rfl
  rw [e1, e2, passage_eq, N4_6FieldCompose.pullAdd_comp q2 hi q3 (padd_cont hd hm ha) k1 k2 (fun z hz => hV (k3 hz)) q1,
    N4_6FieldCompose.pullAdd_comp (ech_diff h hC hf) (ech_inj h hC hf) w1 (corr_cont h hC hf hg) (by fun_prop) (fun z _ w _ e => add_left_cancel e)
      (fun z hz => cap_up hz) continuousOn_const]
  refine N21_2Fin.pullAdd_congr_window _ (fun z hz => ?_) fun z hz => ?_
  · show localCoord (coneProjection ∘ f) (Ξ z) = ech d (y + z)
    rw [proj_val hp hm (hV (k3 hz)), k5 z hz]; rfl
  · rw [k6 z hz, add_eq hK (cap_up hz) (k5 z hz), mul_zero, add_zero]

/-- **A boundary value in the half disc is one of the outward field.** -/
theorem back_cell {y r v χ : ℝ} {ω : HField} (h : boundaryValue (coordField (hCap r) (fun z => (y : ℂ) + z) (fun _ => 0) χ ω) (Ioo (-r) r) v) :
    boundaryValue ω (Ioo (y - r) (y + r)) v := by
  have := N66_1Fin.field_back (f := id) (α := fun _ => 0) differentiableOn_id (injOn_id _) (mapsTo_id _) continuousOn_const h
  rwa [N66_1Fin.plate_field] at this

end IGBlueprint.Lib.N72_6Fin.Car
