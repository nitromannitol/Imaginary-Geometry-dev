import IGBlueprint.Lib.N72_8FinMirDefs
import IGBlueprint.Lib.N29_8PropDet

/-!
# Node 72.8, `MirStep`: the passage field under the mirror

`Wk f`: the chart is holomorphic into the half-plane and its projection to the disc is injective. `passage_mir`: the passage field of the mirrored chart is the mirrored
passage field of the reflected pair. `restr_flip`: equality of two fields on a window goes over to the mirrored window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Mi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (Reflects passageField reflected reverseDriver)
open IGBlueprint.Lib.N72_6Fin.Car (padd padd_cont proj_val turn_neg passage_eq)
open IGBlueprint.Lib.N72_6Fin (ne0)
open IGBlueprint.Lib.N72_6Fin.Mir (star2 turn_star strength_eq)
open IGBlueprint.Lib.N43_3Fin (flip flip_apply sigma_H int_mir)
open IGBlueprint.Lib.N72_4Fin (mf mf_apply mf_unique ct ct_apply)

variable {p : ConeProfile} {x : DiskPair} {g : DiskField} {f : SphereMap} {a : ℂ → ℝ}

/-- The mirrored chart and its argument. -/
def fM (f : SphereMap) : SphereMap := mirror ∘ f ∘ mirror
def aM (a : ℂ → ℝ) (z : ℂ) : ℝ := -a (-star z)

theorem lc_fM (f : SphereMap) (z : ℂ) : localCoord (fM f) z = -star (localCoord f (-star z)) := N43_3Fin.Mir.lc_mir _ _

/-- The chart in the disc. -/
def eC (f : SphereMap) (z : ℂ) : ℂ := Complex.exp (coverTurn (localCoord f z))

structure Wk (f : SphereMap) : Prop where
  pt : ∀ z ∈ H, f (pt z) = pt (localCoord f z)
  diff : DifferentiableOn ℂ (localCoord f) H
  maps : MapsTo (localCoord f) H H
  inj : InjOn (eC f) H

namespace Wk

theorem ediff (h : Wk f) : DifferentiableOn ℂ (eC f) H := ((differentiableOn_const _).div h.diff fun _ hy => ne0 (h.maps hy)).cexp

theorem disc (h : Wk f) : MapsTo (eC f) H (points dWin) := fun z hz => by
  rw [N46_3Fin.dpts]
  show _ ∈ Metric.ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, eC, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]; exact turn_neg (h.maps hz)

theorem field (h : Wk f) : passageField p x f a = pullAdd hWin (eC f) (padd p f a) (-x.2) := by
  rw [passage_eq]
  exact N21_2Fin.pullAdd_congr_window _ (fun z hz => proj_val h.pt h.maps hz) fun z _ => rfl

end Wk

theorem eC_fM (f : SphereMap) (z : ℂ) : eC (fM f) z = star (eC f (-star z)) := by
  unfold eC
  rw [lc_fM, turn_star]; exact (Complex.exp_conj _)

/-- **The added function of the mirrored chart.** -/
theorem padd_fM (h : Wk f) {z : ℂ} (hz : z ∈ H) : padd p (fM f) (aM a) z = 3 * period (dual p.K) / 2 - padd (reflected p) f a (-star z) := by
  unfold padd
  simp only
  rw [lc_fM, turn_star, N43_3Fin.arg_sigma (h.maps (sigma_H hz)), strength_eq p rfl, show (reflected p).K = p.K from rfl, show (reflected p).b = -p.b from rfl,
    Complex.star_def, Complex.conj_im, Complex.conj_re]
  unfold period aM
  simp only [Complex.star_def]
  ring

/-- **The passage field of the mirrored chart is the mirrored field.** -/
theorem passage_mir (hg : Reflects p x g) (h : Wk f) (h' : Wk (fM f)) (ha : ContinuousOn a H) (ha' : ContinuousOn (aM a) H) :
    passageField p x (fM f) (aM a) = flip (passageField (reflected p) (reverseDriver p x.1, g) f a) := by
  refine ContinuousLinearMap.ext fun φ => Eq.trans ?_ (flip_apply _ _).symm
  rw [h.field, h'.field]
  obtain ⟨P, p1, p2, -, p4⟩ := N4_6FieldCompose.pullAdd_rule (U := dWin) (V := hWin) h'.ediff h'.inj h'.disc (padd_cont (p := p) h'.diff h'.maps ha')
  obtain ⟨Q, q1, q2, q3, q4⟩ := N4_6FieldCompose.pullAdd_rule (U := dWin) (V := hWin) h.ediff h.inj h.disc (padd_cont (p := reflected p) h.diff h.maps ha)
  refine (p2 _ φ).trans (Eq.trans ?_ (congrArg Neg.neg (q2 _ (N43_3Fin.mir φ))).symm)
  have e0 : ∀ z, eC f (-star z) = star (eC (fM f) z) := fun z => by rw [eC_fM, star_star]
  have hv : ∀ z, ‖deriv (eC f) (-star z)‖ = ‖deriv (eC (fM f)) z‖ := fun z => by
    have e1 : eC (fM f) = fun z => -(-star (eC f (-star z))) := funext fun z => by rw [eC_fM, neg_neg]
    rw [e1, deriv.fun_neg, N43_5Fin.deriv_mirror, norm_neg, norm_star]
  have hQ : ct (Q (N43_3Fin.mir φ)) = P φ := DFunLike.ext _ _ fun w => by
    rw [ct_apply]
    by_cases hw : w ∈ eC (fM f) '' H
    · obtain ⟨z, hz, rfl⟩ := hw
      have k1 := q4 (N43_3Fin.mir φ) (-star z) (sigma_H hz)
      have k2 := p4 φ z hz
      rw [hv z, e0, N43_3Fin.mir_apply, star2, ← k2] at k1
      have k3 : deriv (eC (fM f)) z ≠ 0 := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn N1_1.isOpen_H h'.ediff h'.inj hz
      exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 k3)) k1
    · refine (image_eq_zero_of_notMem_tsupport fun k => hw ?_).trans (image_eq_zero_of_notMem_tsupport fun k => hw (p1 φ k)).symm
      obtain ⟨z, hz, e⟩ := q1 _ k
      refine ⟨-star z, sigma_H hz, star_injective ?_⟩
      rw [← e0, star2, e]; rfl
  have hi : ∫ z, Q (N43_3Fin.mir φ) z = ∫ z, φ z := by
    have k1 := q3 (fun _ => 1) (N43_3Fin.mir φ)
    have k2 := int_mir (fun _ => 1) φ
    simp only [one_mul] at k1 k2
    rw [k1, k2]
  have hc : ∫ z, padd (reflected p) f a z * N43_3Fin.mir φ z = 3 * period (dual p.K) / 2 * (∫ z, φ z) - ∫ z, padd p (fM f) (aM a) z * φ z := by
    have hz0 : ∀ {z}, z ∉ H → φ z = 0 := fun hz => image_eq_zero_of_notMem_tsupport fun k => hz (φ.tsupport_subset k)
    have k0 : Integrable fun z => padd p (fM f) (aM a) z * φ z := by
      refine Continuous.integrable_of_hasCompactSupport ?_ φ.hasCompactSupport.mul_left
      refine continuous_iff_continuousAt.2 fun z => ?_
      by_cases hz : z ∈ tsupport φ
      · exact ((padd_cont h'.diff h'.maps ha').continuousAt (N1_1.isOpen_H.mem_nhds (φ.tsupport_subset hz))).mul φ.continuous.continuousAt
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
    rw [int_mir, ← integral_const_mul, ← integral_sub ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _) k0]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    by_cases hz : z ∈ H
    · rw [padd_fM h hz]; ring
    · rw [hz0 hz]; ring
  have hG : g (Q (N43_3Fin.mir φ)) = -x.2 (P φ) + 3 * period (dual p.K) / 2 * ∫ z, φ z := by
    rw [mf_unique hg]; refine (mf_apply _ _ _).trans ?_; rw [hQ, hi]
  rw [hc]
  show -x.2 (P φ) + _ = -(-g (Q (N43_3Fin.mir φ)) + _)
  rw [hG]; ring

end IGBlueprint.Lib.N72_8Fin.Mi
