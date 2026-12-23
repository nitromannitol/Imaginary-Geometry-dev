import IGBlueprint.Lib.N48_2FinSwp

/-!
# Node 48.3, the last clause: the field in the chart of a detached component

`Al l l' τ n`: the argument of the derivative of the chart `τ` of the component, from the arguments of the charts of the two disks. `al_lift`: it is a
lift. `fld_eq`: the signed field in the chart of the component is the field of the second disk for the exchanged colors.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N36_2Fin (prj arl)
open IGBlueprint.Lib.N48_2Fin (prj_diff prj_lift inv_H inv_diff inv_inj pull_neg pull_shift)

/-- The argument of the derivative of the chart of the component. -/
def Al (l l' : Lens) (τ : ℂ → ℂ) (n : ℤ) (w : ℂ) : ℝ := arl l' w - arl l (-(τ w)⁻¹) + 2 * (τ w).arg - (n + 1) * (2 * π)

variable {l l' : Lens} {z v : ℂ} {τ : ℂ → ℂ}

theorem al_lift (hl : l.valid) (hl' : l'.valid) (h1 : DifferentiableOn ℂ τ H) (h2 : MapsTo τ H H)
    (h3 : ∀ w ∈ H, prj l z (-(τ w)⁻¹) = prj l' v w) (n : ℤ) : Lift H τ (Al l l' τ n) := by
  obtain ⟨c1, d1⟩ := prj_lift (z := z) hl
  obtain ⟨c2, d2⟩ := prj_lift (z := v) hl'
  have cJ : ContinuousOn (fun w => -(τ w)⁻¹) H := inv_diff.continuousOn.comp h1.continuousOn h2
  refine ⟨((c2.sub (c1.comp cJ fun w hw => inv_H (h2 hw))).add (continuousOn_const.mul (N48_2Fin.arg_cont.comp h1.continuousOn h2))).sub continuousOn_const, fun w hw => ?_⟩
  have h0 : τ w ≠ 0 := N43_5Fin.ne_zero_of_H (h2 hw)
  have hJ : -(τ w)⁻¹ ∈ H := inv_H (h2 hw)
  have a1 := d1 _ hJ
  have a2 := d2 w hw
  have e1 : HasDerivAt τ (deriv τ w) w := (h1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw)).hasDerivAt
  have e2 : HasDerivAt (fun w => -(τ w)⁻¹) (-(-deriv τ w / τ w ^ 2)) w := (e1.inv h0).neg
  have e3 : HasDerivAt (prj l z) (deriv (prj l z) (-(τ w)⁻¹)) (-(τ w)⁻¹) :=
    ((prj_diff hl).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hJ)).hasDerivAt
  have e4 : deriv (prj l' v) w = deriv (prj l z) (-(τ w)⁻¹) * (-(-deriv τ w / τ w ^ 2)) := by
    have e5 := e3.comp w e2
    refine Eq.trans ?_ e5.deriv
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hw] with y hy using (h3 y hy).symm
  have hne := a1.1
  have e6 : deriv τ w = deriv (prj l' v) w / deriv (prj l z) (-(τ w)⁻¹) * (τ w * τ w) := by
    have hq : ∀ a d t : ℂ, a ≠ 0 → t ≠ 0 → d = a * (-(-d / t ^ 2)) / a * (t * t) := fun a d t ha ht => by field_simp
    rw [e4]; exact hq _ _ _ hne h0
  have b1 := N27_1Fin.argOf_arg h0
  have b2 := N4_5X.argOf_mul (N27_1Fin.argOf_div' a2 a1) (N4_5X.argOf_mul b1 b1)
  rw [← e6] at b2
  refine ⟨b2.1, ?_⟩
  have e7 : cis (Al l l' τ n w) = cis (arl l' w - arl l (-(τ w)⁻¹) + ((τ w).arg + (τ w).arg)) := by
    unfold cis Al
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(n + 1), ?_⟩
    push_cast; ring
  rw [e7]; exact b2.2

/-- **The field in the chart of the component.** -/
theorem fld_eq {K : ℝ} (hK : 0 < K) (hl : l.valid) (hl' : l'.valid) (hi : InjOn (prj l z) H) (hi' : InjOn (prj l' v) H)
    (h1 : DifferentiableOn ℂ τ H) (hτ : InjOn τ H) (h2 : MapsTo τ H H) (h3 : ∀ w ∈ H, prj l z (-(τ w)⁻¹) = prj l' v w) (n : ℤ) (s : PlaneField) :
    coordField hWin τ (Al l l' τ n) (chi K) (signedIn (dual K) (l.unsigned (dual K) z s)) =
      -(l'.unsigned (dual K) v (shift s (n * period (dual K) + π * chi (dual K)))) := by
  set k := dual K with hk
  have hk0 : 0 < k := N17_1Fin.dual_pos' hK
  have hχ : chi K = -chi k := by have h1 := N72_10Fin.chi_neg_dual hK; rw [hk]; linarith
  have hin : InjOn l.project H := fun w hw v hv e => hi hw hv (congrArg (· + z) e)
  have hin' : InjOn l'.project H := fun w hw y hv e => hi' hw hv (congrArg (· + v) e)
  have hal : ContinuousOn (fun ζ => -chi k * arl l ζ) H := continuousOn_const.mul (prj_lift (z := z) hl).1
  have hal' : ContinuousOn (fun ζ => -chi k * arl l' ζ) H := continuousOn_const.mul (prj_lift (z := v) hl').1
  have harg : ContinuousOn (fun z : ℂ => chi k * (π - 2 * z.arg)) H := continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul N48_2Fin.arg_cont))
  have hA := (al_lift (n := n) hl hl' h1 h2 h3).1
  have hd : DifferentiableOn ℂ (prj l z ∘ fun w : ℂ => -w⁻¹) H := (prj_diff hl).comp inv_diff fun w hw => inv_H hw
  have hii : InjOn (prj l z ∘ fun w : ℂ => -w⁻¹) H := hi.comp inv_inj fun w hw => inv_H hw
  have hg : ContinuousOn (fun w => -(-chi k * arl l (-w⁻¹)) + chi k * (π - 2 * w.arg)) H :=
    ((hal.comp inv_diff.continuousOn fun w hw => inv_H hw).neg).add harg
  have e1 : signedIn k (l.unsigned k z s) = pullAdd hWin (prj l z ∘ fun w : ℂ => -w⁻¹)
      (fun w => -(-chi k * arl l (-w⁻¹)) + chi k * (π - 2 * w.arg)) (-s) := by
    show pullAdd hWin (fun z => -z⁻¹) (fun z => chi k * (π - 2 * z.arg)) (-(l.unsigned k z s)) = _
    rw [N36_2Fin.uns_eq hk0 hl hin, pull_neg (prj_diff hl) hi (fun _ _ => mem_univ _) hal]
    exact N4_6FieldCompose.pullAdd_comp (U := (⊤ : Window)) (prj_diff hl) hi (fun _ _ => mem_univ _) hal.neg inv_diff inv_inj (fun w hw => inv_H hw) harg _
  rw [e1, N36_2Fin.uns_eq hk0 hl' hin', pull_shift (prj_diff hl') hi' hal', pull_neg (prj_diff hl') hi' (fun _ _ => mem_univ _) (β := fun ζ => -chi k * arl l' ζ + (n * period k + π * chi k)) (hal'.add continuousOn_const)]
  unfold coordField
  refine (N4_6FieldCompose.pullAdd_comp (U := (⊤ : Window)) (V := hWin) (W := hWin) hd hii (fun _ _ => mem_univ _) hg h1 hτ h2 (continuousOn_const.mul hA) _).trans ?_
  refine N14_1.pullAdd_congrOn (V := hWin) (fun w hw => h3 w hw) (fun w hw => ?_) _
  show -(-chi k * arl l (-(τ w)⁻¹)) + chi k * (π - 2 * (τ w).arg) + -chi K * Al l l' τ n w = -(-chi k * arl l' w + (n * (2 * π * chi k) + π * chi k))
  rw [hχ]; unfold Al; ring

end IGBlueprint.Lib.N48_3Fin
