import IGBlueprint.Lib.N28_2HelperCode
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N4_1Pull

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open LQGMetric InteractingSLE.GFF SupercriticalConformalCovariance
open SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The translation from the physical helper window to its centered
window is a conformal bijection. -/
theorem around_translate_bij {V : Window} (hV : V ≠ ⊤) (z : ℂ) :
    IsConformalBijection (fun w : ℂ => w-z) V (around V z) := by
  have hpoints : points (around V z) = (fun w : ℂ => w+z) ⁻¹' points V := by
    unfold around
    rw [if_neg hV]
    change interior ((fun w : ℂ => w+z) ⁻¹' points V) = _
    exact (V.isOpen.preimage (continuous_id.add continuous_const)).interior_eq
  refine ⟨(differentiable_id.sub_const z).differentiableOn,?_,?_,?_⟩
  · intro w hw
    rw [hpoints]
    change w-z+z ∈ points V
    simpa only [sub_add_cancel] using hw
  · intro x hx y hy he
    exact sub_left_injective he
  · intro w hw
    rw [hpoints] at hw
    exact ⟨w+z,hw,add_sub_cancel_right w z⟩

/-- The inverse translation sends the entire centered window to its
actual physical ambient window. -/
theorem around_translate_back {V : Window} (hV : V ≠ ⊤) (z : ℂ) :
    MapsTo (fun w : ℂ => w+z) (points (around V z)) (points V) := by
  intro w hw
  obtain ⟨x,hx,he⟩ := (around_translate_bij hV z).2.surjOn hw
  change x-z = w at he
  rw [← he,sub_add_cancel]
  exact hx

/-- The frozen field move is the conformal pullback of the centered
field with its constant mean removed. -/
theorem moveField_translate_formula {V : Window} (hV : V ≠ ⊤) (z : ℂ) (c : ℝ)
    (g : Fld (around V z)) :
    moveField V (-z) (-c) g = distPullback (around_translate_bij hV z) (g - regular (around V z) (fun _ => c)) := by
  let f : ℂ → ℂ := fun w => w-z
  let W := around V z
  have hbij := around_translate_bij hV z
  obtain ⟨P,hPs,hPe,hPi,hPj⟩ := N4_6FieldCompose.pullAdd_rule hbij.1 hbij.2.injOn hbij.2.mapsTo
    (continuousOn_const (c := -c))
  have htest (φ : Test V) : P φ = confPushTest hbij φ := by
    ext y
    by_cases hy : y ∈ points W
    · have hx : y+z ∈ points V := by
        simpa only [W,around,if_neg hV] using hy
      have hf : f (y+z) = y := add_sub_cancel_right y z
      have hP := hPj φ (y+z) hx
      have hder : deriv f (y+z) = 1 := by dsimp [f]; rw [deriv_sub_const,deriv_id'']
      rw [hf,hder,norm_one,one_pow,mul_one] at hP
      have hinv : Function.invFunOn f (points V) y = y+z := by
        rw [← hf]
        exact hbij.2.injOn.leftInvOn_invFunOn hx
      have hInvEq : Function.invFunOn f (points V) =ᶠ[𝓝 y] fun x : ℂ => x+z := by
        filter_upwards [W.isOpen.mem_nhds hy] with x hxW
        have hxV : x+z ∈ points V := around_translate_back hV z hxW
        have hfx : f (x+z) = x := add_sub_cancel_right x z
        rw [← hfx]
        exact hbij.2.injOn.leftInvOn_invFunOn hxV
      have hInvDer : deriv (Function.invFunOn f (points V)) y = 1 := by
        rw [hInvEq.deriv_eq,deriv_add_const,deriv_id'']
      change P φ y = (points W).indicator (fun x =>
        ‖deriv (Function.invFunOn f (points V)) x‖^2 * φ (Function.invFunOn f (points V) x)) y
      rw [indicator_of_mem hy,hInvDer,hinv,norm_one,one_pow,one_mul,hP]
    · have hP : P φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
        obtain ⟨x,hx,rfl⟩ := hPs φ h
        exact hy (hbij.2.mapsTo hx))
      rw [hP]
      exact (image_eq_zero_of_notMem_tsupport (fun h => hy ((confPushTest hbij φ).tsupport_subset h))).symm
  apply N21_2.field_ext
  intro φ
  change pullAdd V (fun w => w+ -z) (fun _ => -c) g φ = _
  rw [show (fun w : ℂ => w+ -z) = f from funext fun w => (sub_eq_add_neg w z).symm]
  rw [hPe,distPullback_apply,← htest,sub_apply,N25_2.regular_apply (locallyIntegrableOn_const _)]
  have hInt := hPi (fun _ => c) φ
  rw [hInt]
  rw [sub_eq_add_neg,← integral_neg]
  congr 1
  funext x
  ring

/-- The physical full ordinary field recovered from the centered
maximal sample has the exact zero-boundary reference law. -/
theorem translated_reference_law {V : Window} (hV : Greenian V) (hVtop : V ≠ ⊤)
    (z : ℂ) (hW : Greenian (around V z)) (c : ℝ) :
    (gffLaw (around V z) (fun _ => c)).map (moveField V (-z) (-c)) = gffLaw V (fun _ => 0) := by
  have hG := N25_2.isZeroBoundaryGFF_gffLaw hW.2 (m := fun _ => c) (locallyIntegrableOn_const _)
  have hF := isZeroBoundaryGFF_distPullback (around_translate_bij hVtop z) hG
  have he := N25_2.map_eq_gffLaw_zero hV.2 hF
  have hf : moveField V (-z) (-c) = fun g =>
      distPullback (around_translate_bij hVtop z) (g - regular (around V z) (fun _ => c)) :=
    funext (moveField_translate_formula hVtop z c)
  rw [hf]
  exact he

end IGBlueprint.Lib.N28_2
