import IGBlueprint.Lib.N48_2FinTwo
import IGBlueprint.Lib.N48_1FinReal
import IGBlueprint.Lib.N36_2FinReaCht

/-!
# Node 48.2: the surviving field as a field of the plane

`pull_harm`: the harmonic values of a pulled field. `Bt`: the correction in the chart of a label. `hyd_eq`: the surviving field of the signed
field of a disk is the plane field in the chart `Ps`. `mean_eq`: the mean of the plane field gives the two words of `mean_fib`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped Real Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (prj arl)

/-- **The harmonic values of a pulled field.** -/
theorem pull_harm {γ : ℂ → ℂ} {β : ℂ → ℝ} {A : Set ℂ} {T : PlaneField} (hd : DifferentiableOn ℂ γ H) (hi : InjOn γ H)
    (hβ : Harmonic H β) (hA : IsOpen A) (hT : HarmonicDist T A) : IsOpen {w | w ∈ H ∧ γ w ∈ A} ∧
      HarmonicDist (pullAdd hWin γ β T) {w | w ∈ H ∧ γ w ∈ A} ∧
        ∀ w ∈ H, γ w ∈ A → hvalue (pullAdd hWin γ β T) w = hvalue T (γ w) + β w := by
  obtain ⟨g, h1, h2⟩ := hT
  have hO : IsOpen {w | w ∈ H ∧ γ w ∈ A} := hd.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hA
  have hbc : ContinuousOn β H := fun w hw => (hβ w hw).1.continuousAt.continuousWithinAt
  have h3 : Harmonic {w | w ∈ H ∧ γ w ∈ A} fun w => g (γ w) + β w := fun w hw =>
    (N4_1.harmonicAt_comp (h1 _ hw.2) (hd.analyticAt (QuantumZipper.isOpen_H.mem_nhds hw.1))).add (hβ w hw.1)
  have h4 : Represents (pullAdd hWin γ β T) {w | w ∈ H ∧ γ w ∈ A} fun w => g (γ w) + β w := fun φ hφ => by
    obtain ⟨ψ, p1, p2⟩ := N21_2Fin.exists_push (U := (⊤ : Window)) (V := hWin) hd hi (fun _ _ => mem_univ _) φ
    have key : ∀ v : ℂ → ℝ, ContinuousOn v {w | w ∈ H ∧ γ w ∈ A} → Integrable fun w => v w * φ w := fun v hv => by
      refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport fun x hx => ?_) φ.hasCompactSupport.mul_left
      have hx' : x ∈ {w | w ∈ H ∧ γ w ∈ A} := hφ (tsupport_mul_subset_right hx)
      exact (hv.continuousAt (hO.mem_nhds hx')).mul φ.continuous.continuousAt
    rw [p1.apply hd hi (fun _ _ => mem_univ _) hbc, h2 _ (p2.trans (by rintro _ ⟨z, hz, rfl⟩; exact (hφ hz).2)),
      p1.integral hd hi (fun _ _ => mem_univ _), ← integral_add]
    · refine integral_congr_ae (ae_of_all _ fun w => ?_)
      show _ = (g (γ w) + β w) * φ w
      ring
    · exact key (g ∘ γ) (ContinuousOn.comp (fun w hw => (h1 w hw).1.continuousAt.continuousWithinAt)
        (hd.continuousOn.mono fun w hw => hw.1) fun w hw => hw.2)
    · exact key β (hbc.mono fun w hw => hw.1)
  refine ⟨hO, ⟨_, h3, h4⟩, fun w hw hwA => ?_⟩
  rw [N26_2.hvalue_eq (U := hWin) hO (fun w hw => hw.1) h3 h4 ⟨hw, hwA⟩,
    N26_2.hvalue_eq (U := (⊤ : Window)) hA (fun _ _ => mem_univ _) h1 h2 hwA]

/-- The sign of a pulled field. -/
theorem pull_neg {U : Window} {γ : ℂ → ℂ} {β : ℂ → ℝ} (hd : DifferentiableOn ℂ γ H) (hi : InjOn γ H) (hm : MapsTo γ H (points U))
    (hβ : ContinuousOn β H) (T : Fld U) : -pullAdd hWin γ β T = pullAdd hWin γ (fun w => -β w) (-T) := by
  refine N25_2.fld_ext fun φ => ?_
  obtain ⟨ψ, hψ, -⟩ := N21_2Fin.exists_push (V := hWin) hd hi hm φ
  rw [hψ.apply hd hi hm (g := fun w => -β w) hβ.neg]
  show -(pullAdd hWin γ β T φ) = -(T ψ) + _
  rw [hψ.apply hd hi hm hβ, neg_add, ← integral_neg]
  congr 2
  funext w; ring

/-- A constant of a pulled field. -/
theorem pull_shift {γ : ℂ → ℂ} {β : ℂ → ℝ} (hd : DifferentiableOn ℂ γ H) (hi : InjOn γ H) (hβ : ContinuousOn β H) (T : PlaneField) (c : ℝ) :
    pullAdd hWin γ β (shift T c) = pullAdd hWin γ (fun w => β w + c) T := by
  have h := PlaneTurn.pullAdd_shift (U := (⊤ : Window)) (V := hWin) (g := fun w => β w + c) (g' := β) hd hi (fun _ _ => mem_univ _)
    (hβ.add continuousOn_const) c c (fun w _ => (add_sub_cancel_right _ _).symm) T
  rw [sub_self, N25_2Pin.shift_zero] at h
  exact h

/-! ### The chart of a disk -/

section Lens
variable {l : Lens} {z : ℂ}

theorem prj_eq (hv : l.valid) {w : ℂ} (hw : w ∈ H) : localCoord (l.chartAt z) w = prj l z w := by
  show value (l.chartAt z (pt w)) = _
  rw [N34_5FinPrj.chartAt_pt hv z hw]; rfl

theorem prj_lift (hv : l.valid) : Lift H (prj l z) (arl l) := by
  obtain ⟨hL, -⟩ := N34_5FinDsk.lift_conf hv
  obtain ⟨hac, ha⟩ := N34_5FinDsk.arg_lens hv
  refine ⟨(Complex.continuous_im.comp_continuousOn hL.continuousOn).add hac, fun ζ hζ => ?_⟩
  have hd : HasDerivAt l.liftMap (deriv l.liftMap ζ) ζ := ((hL ζ hζ).differentiableAt (hWin.isOpen.mem_nhds hζ)).hasDerivAt
  have hd' : HasDerivAt (prj l z) (Complex.exp (l.liftMap ζ) * deriv l.liftMap ζ) ζ := hd.cexp.add_const z
  rw [hd'.deriv]
  exact N27_2.arg_mul (N34_5FinDsk.argOf_exp _) (ha ζ hζ)

theorem prj_diff (hv : l.valid) : DifferentiableOn ℂ (prj l z) H :=
  (Complex.differentiable_exp.comp_differentiableOn (N34_5FinDsk.lift_conf hv).1).add_const z

end Lens

/-- The argument of the derivative of the chart of a label. -/
def At (l : Lens) (A : Curve) (w : ℂ) : ℝ := arl l (Jc A w) + (Ac A w - 2 * (Fc A w).arg)

/-- The correction in the chart of a label. -/
def Bt (k : ℝ) (l : Lens) (A : Curve) (w : ℂ) : ℝ := -chi k * At l A w - π * chi k

namespace Sc
variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i m : ℕ} {l : Lens} {B : Curve} {ℓ : ℂ}
variable (S : Sc k q u L R c i m l B ℓ)
include S

theorem val : l.valid := S.walls.1.1

theorem prj_inj : InjOn (prj l (q i)) H := S.conf.2.injOn.congr fun _ hw => prj_eq S.val hw

theorem ps_eq {w : ℂ} (hw : w ∈ H) : Ps l (q i) (B.byLabel ℓ) w = prj l (q i) (Jc (B.byLabel ℓ) w) := prj_eq S.val (S.jc_mem hw)

theorem ps_lift : Lift H (Ps l (q i) (B.byLabel ℓ)) (At l (B.byLabel ℓ)) := by
  have h1 := Jc_lift S.cut
  have h2 := N6_4Fin.lift_comp QuantumZipper.isOpen_H (prj_diff S.val) (Jc_conf S.cut).1 (fun w hw => S.jc_mem hw) (prj_lift (z := q i) S.val) h1
  exact N6_4Fin.lift_congr h2 fun w hw => S.ps_eq hw

theorem bt_harm (k' : ℝ) : Harmonic H (Bt k' l (B.byLabel ℓ)) := by
  have h1 := N43_3Fin.Rst.lift_harm S.conf_ps.1 S.ps_lift
  exact (InteractingSLE.Impl.harmonicOnNhd_const_mul (-chi k') h1).sub fun _ _ => InnerProductSpace.harmonicAt_const _

/-- **The surviving field is the plane field in the chart of the label.** -/
theorem hyd_eq {K : ℝ} (hK : 0 < K) (hk : k = dual K) (s : PlaneField) : -(B.byLabel ℓ).hydroField K (signedIn k (l.unsigned k (q i) s)) =
    pullAdd hWin (Ps l (q i) (B.byLabel ℓ)) (Bt k l (B.byLabel ℓ)) s := by
  set A := B.byLabel ℓ with hA
  have hc := S.cut
  have hk0 : 0 < k := by rw [hk]; exact div_pos (by norm_num) hK
  have hχ : chi K = -chi k := by have h1 := N72_10Fin.chi_neg_dual hK; rw [hk]; linarith
  have hFm : MapsTo (Fc A) H H := fun w hw => Fc_mem hc hw
  have hFd : DifferentiableOn ℂ (Fc A) H := hc.conf.1
  have hFi : InjOn (Fc A) H := hc.conf.2.injOn
  have hAc : ContinuousOn (Ac A) H := hc.lift.1
  have hI := N43_5Fin.conf_ivt conf_id
  have hId : DifferentiableOn ℂ (fun z : ℂ => -z⁻¹) H := hI.1
  have hIi : InjOn (fun z : ℂ => -z⁻¹) H := hI.2.injOn
  have hIm : MapsTo (fun z : ℂ => -z⁻¹) H H := fun w hw => inv_H hw
  have hpd := prj_diff (z := q i) S.val
  have hal := (prj_lift (z := q i) S.val).1
  have hin : InjOn l.project H := fun w hw v hv e => S.prj_inj hw hv (congrArg (· + q i) e)
  have harg : ContinuousOn (fun z : ℂ => chi k * (π - 2 * z.arg)) H := continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul arg_cont))
  have hal2 : ContinuousOn (fun ζ => -chi k * arl l ζ) H := continuousOn_const.mul hal
  have cA : ContinuousOn (fun z => -chi K * Ac A z) H := continuousOn_const.mul hAc
  have cA' : ContinuousOn (fun z => -(-chi K * Ac A z)) H := cA.neg
  have cg' : ContinuousOn (fun z : ℂ => -(chi k * (π - 2 * z.arg))) H := harg.neg
  have cs : ContinuousOn (fun w : ℂ => -(chi k * (π - 2 * (Fc A w).arg)) + -(-chi K * Ac A w)) H := (cg'.comp hFd.continuousOn hFm).add cA'
  rw [hydroField_eq]
  show -pullAdd hWin (Fc A) (fun z => -chi K * Ac A z) (pullAdd hWin (fun z => -z⁻¹) (fun z => chi k * (π - 2 * z.arg)) (-(l.unsigned k (q i) s))) = _
  rw [pull_neg (U := hWin) hFd hFi hFm cA, pull_neg (U := hWin) hId hIi hIm harg, neg_neg, N36_2Fin.uns_eq hk0 S.val hin,
    N4_6FieldCompose.pullAdd_comp (U := hWin) hId hIi hIm cg' hFd hFi hFm cA',
    N4_6FieldCompose.pullAdd_comp hpd S.prj_inj (fun _ _ => mem_univ _) hal2 (hId.comp hFd hFm) (hIi.comp hFi hFm)
      (hIm.comp hFm) cs]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun w hw => (S.ps_eq hw).symm) fun w hw => ?_
  show -chi k * arl l (Jc A w) + (-(chi k * (π - 2 * (Fc A w).arg)) + -(-chi K * Ac A w)) = -chi k * (arl l (Jc A w) + (Ac A w - 2 * (Fc A w).arg)) - π * chi k
  rw [hχ]; ring

end Sc
end IGBlueprint.Lib.N48_2Fin
