import IGBlueprint.Lib.N4_6PostForward
import IGBlueprint.Lib.N4_6FieldRead
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.N4_5X

/-! The continued angle of the composed receiving launch is the sum of the
common physical coordinate's angle, the given bank angle, and the exact
forward Loewner log derivative. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Function
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6LaunchLift

open IGBlueprint IGBlueprint.Lib.N4_6PostForward IGBlueprint.Lib.N4_5X
open IGBlueprint.Lib.N5_3LiftBase
open QuantumZipper (fwdMap fwdMapInv fwdHull logDerivFwd)

/-- A conformal physical inverse chart on the upper half-plane admits a
continuous derivative argument. One choice can be shared by both launches. -/
theorem exists_physical_lift {P : ℂ → ℂ} (hd : DifferentiableOn ℂ P H) (hi : InjOn P H) :
    ∃ θ : ℂ → ℝ, Lift H P θ := by
  have hH : IsOpen H := QuantumZipper.isOpen_H
  have hD : Convex ℝ H := convex_halfSpace_im_gt 0
  have hd' : ContinuousOn (deriv P) H := (hd.analyticOnNhd hH).deriv.continuousOn
  have hn (z : ℂ) (hz : z ∈ H) : deriv P z ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hH hd hi hz
  have hz : I ∈ H := by change 0 < I.im; simp
  have ha : ArgOf (arg (deriv P I)) (deriv P I) :=
    ⟨hn I hz,(norm_mul_exp_arg_mul_I (deriv P I)).symm⟩
  obtain ⟨θ,hθ,-,hθ'⟩ := exists_arg_lift_convex hD hd' hn hz ha
  exact ⟨θ,hθ,hθ'⟩

/-- The exact continuous argument in the forward chart is obtained by the
ordinary complex chain rule, using the Loewner logarithm fixed by its flow. -/
theorem continued_lift {C : Cap} {A : BankView} {v : ℝ} {s : Side} (hA : A.good C v s)
    {a : Stage} (hW : Continuous a.W) (h0 : a.W 0 = 0) {t : ℝ≥0}
    {D : Set ℂ} (hD : IsOpen D) {P : ℂ → ℂ} {θ : ℂ → ℝ}
    (hPd : DifferentiableOn ℂ P D) (hPl : Lift D P θ) (hPm : MapsTo P D (points C.inside))
    (hLive : MapsTo (localCoord A.f ∘ P) D (H \ fwdHull a.toDrive.realDriver t)) :
    Lift D (postForward A a t ∘ P) (fun z => θ z + A.a (P z) +
      N37_3.logTerm a.toDrive.realDriver t (postForward A a t (P z))) := by
  let W := a.toDrive.realDriver
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have h0' : W 0 = 0 := by simpa [W,Drive.realDriver] using h0
  have hF : DifferentiableOn ℂ (localCoord A.f ∘ P) D := hA.2.2.2.2.2.1.comp hPd hPm
  have hL : DifferentiableOn ℂ (postForward A a t ∘ P) D :=
    (QuantumZipper.FwdHolo.differentiableOn_fwdMap hW' t.coe_nonneg).comp hF hLive
  have hLH : MapsTo (postForward A a t ∘ P) D H :=
    (QuantumZipper.FwdHolo.mapsTo_fwdMap hW' t.coe_nonneg).comp hLive
  refine ⟨(hPl.1.add (hA.2.2.2.2.2.2.1.1.comp hPd.continuousOn hPm)).add
    ((N37_3.continuousOn_logTerm hW' h0' t.coe_nonneg).comp hL.continuousOn hLH),?_⟩
  intro z hz
  have h1 := (hPd.differentiableAt (hD.mem_nhds hz)).hasDerivAt
  have h2 := (hA.2.2.2.2.2.1.differentiableAt (C.inside.isOpen.mem_nhds (hPm hz))).hasDerivAt
  have h3 := QuantumZipper.FwdHolo.hasDerivAt_fwdMap hW' t.coe_nonneg (hLive hz)
  have hd := h3.comp z (h2.comp z h1)
  have hFarg := argOf_mul (hA.2.2.2.2.2.2.1.2 _ (hPm hz)) (hPl.2 z hz)
  have harg := argOf_mul (argOf_exp (logDerivFwd W t (localCoord A.f (P z)))) hFarg
  have hlog : N37_3.logTerm W t (postForward A a t (P z)) = (logDerivFwd W t (localCoord A.f (P z))).im := by
    unfold N37_3.logTerm
    rw [show fwdMapInv W t (postForward A a t (P z)) = localCoord A.f (P z) from
      unzip_postForward hW h0 (hLive hz)]
  change ArgOf (θ z + A.a (P z) + N37_3.logTerm W t (postForward A a t (P z)))
    (deriv (postForward A a t ∘ P) z)
  rw [hlog]
  have hd' : deriv (postForward A a t ∘ P) z =
      exp (logDerivFwd W t (localCoord A.f (P z))) * (deriv (localCoord A.f) (P z) * deriv P z) := hd.deriv
  rw [hd']
  convert harg using 1 <;> ring

end IGBlueprint.Lib.N4_6LaunchLift
