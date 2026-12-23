import IGBlueprint.Lib.N63_2FinDefs
import IGBlueprint.Lib.N34_5FinDskId

/-!
# Node 63.2: the native field fixes the derivative lift

`pull_inj`: the additive term of a pullback is determined by the pullback. `native_lift`: a derivative lift of the outer chart which reads
the native field is the argument of the lens, the imaginary part of its logarithm and the inversion, with no free constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N63_2Fin
open IGBlueprint

/-- The additive term of the field of a lens. -/
theorem corr_cont {l : Lens} (hv : l.valid) (p : Seed) : ContinuousOn (fun z => 0 * p.σ - (p.A + p.σ) * (l.liftMap z).im -
    p.b * (l.liftMap z).re - p.σ * l.argument z) H := by
  have h1 := (N34_5FinDsk.lift_conf hv).1.continuousOn
  exact ((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1))).sub
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))).sub
      (continuousOn_const.mul (N34_5FinDsk.arg_lens hv).1)

/-- **The additive term of a pullback is determined.** -/
theorem pull_inj {U V : Window} {f : ℂ → ℂ} {b b' : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V)) (hb' : ContinuousOn b' (points V)) {h : Fld U}
    (he : pullAdd V f b h = pullAdd V f b' h) : EqOn b b' (points V) := by
  obtain ⟨P, hPs, hP, -, hPv⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb
  obtain ⟨Q, hQs, hQ, -, hQv⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb'
  have key : ∀ φ : Test V, ∫ z, b z * φ z = ∫ z, b' z * φ z := fun φ => by
    have e : P φ = Q φ := by
      ext y
      by_cases hy : y ∈ f '' points V
      · obtain ⟨z, hz, rfl⟩ := hy
        have h0 : ‖deriv f z‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz))
        exact mul_right_cancel₀ h0 ((hPv φ z hz).trans (hQv φ z hz).symm)
      · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hPs φ h), image_eq_zero_of_notMem_tsupport fun h => hy (hQs φ h)]
    have h1 := congrArg (fun T : Fld V => T φ) he
    simp only [hP, hQ, e] at h1
    exact add_left_cancel h1
  have hloc : LocallyIntegrableOn (fun z => b z - b' z) (points V) := (hb.sub hb').locallyIntegrableOn V.isOpen.measurableSet
  have hae := V.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc hgU => by
    let φ : Test V := ⟨g, hg, hgc, hgU⟩
    have h5 : ∫ z, (b z * φ z - b' z * φ z) = 0 := by
      rw [integral_sub (N25_2.integrable_mul_test hb φ) (N25_2.integrable_mul_test hb' φ), key φ, sub_self]
    have h6 : (∫ x, g x • (b x - b' x)) = ∫ z, (b z * φ z - b' z * φ z) := by
      refine integral_congr_ae (.of_forall fun z => ?_)
      change g z * (b z - b' z) = b z * g z - b' z * g z
      ring
    exact h6.trans h5
  have h1 : b =ᵐ[volume.restrict (points V)] b' := by
    rw [Filter.EventuallyEq, ae_restrict_iff' (show MeasurableSet (points V) from V.isOpen.measurableSet)]
    filter_upwards [hae] with z hz hzV using sub_eq_zero.1 (hz hzV)
  exact Measure.eqOn_open_of_ae_eq h1 V.isOpen hb hb'

/-- The additive term of the lens, seen through the inversion. -/
def lensTerm (l : Lens) (w : ℂ) : ℝ := l.argument (-w⁻¹) + (l.liftMap (-w⁻¹)).im - 2 * w.arg + π

theorem inv_mem {w : ℂ} (hw : w ∈ H) : -w⁻¹ ∈ H := N7_1F.mapsTo_J hw

theorem lensTerm_cont {l : Lens} (hv : l.valid) : ContinuousOn (lensTerm l) H := by
  have h1 : ContinuousOn (fun w : ℂ => -w⁻¹) H := N7_1F.differentiableOn_J.continuousOn
  have h2 : MapsTo (fun w : ℂ => -w⁻¹) H H := N7_1F.mapsTo_J
  have h3 : ContinuousOn Complex.arg H := fun w hw =>
    (Complex.continuousAt_arg (Or.inr (show (0 : ℝ) < w.im from hw).ne')).continuousWithinAt
  exact ((((N34_5FinDsk.arg_lens hv).1.comp h1 h2).add
    (Complex.continuous_im.comp_continuousOn ((N34_5FinDsk.lift_conf hv).1.continuousOn.comp h1 h2))).sub
      (continuousOn_const.mul h3)).add continuousOn_const

/-- **The native field of a pocket fixes the derivative lift of the outer chart.** -/
theorem native_lift {k : ℝ} (hk : flowing k) {l : Lens} (hv : l.valid) (hi : InjOn l.project H) (z : ℂ) (A : PlaneField)
    {F : ℂ → ℂ} {α : ℂ → ℝ} {c₀ c₁ : ℝ} (hF : EqOn F (fun w => l.project (-w⁻¹) + z) H) (hα : ContinuousOn α H)
    (he : shift (centeredOut k (-l.unsigned k z A)) (c₁ * chi k) = coordField hWin F α (chi k) (shift A (c₀ * chi k))) :
    ∀ w ∈ H, α w = lensTerm l w + c₀ - c₁ := by
  have hχ : chi k ≠ 0 := (N62_8Fin.chi_pos hk).ne'
  obtain ⟨e1, e2, e3⟩ := N34_5FinDsk.seed_flow k hk.1
  have hdJ : DifferentiableOn ℂ (fun w : ℂ => -w⁻¹) H := N7_1F.differentiableOn_J
  have hiJ : InjOn (fun w : ℂ => -w⁻¹) H := N7_1F.injOn_J
  have hmJ : MapsTo (fun w : ℂ => -w⁻¹) H H := N7_1F.mapsTo_J
  have hdp : DifferentiableOn ℂ l.project H := (N34_5FinDsk.lift_conf hv).1.cexp
  have harg : ContinuousOn (fun w : ℂ => chi k * (2 * w.arg - π)) H := by
    refine continuousOn_const.mul ((continuousOn_const.mul fun w hw => ?_).sub continuousOn_const)
    exact (Complex.continuousAt_arg (Or.inr (show (0 : ℝ) < w.im from hw).ne')).continuousWithinAt
  have ht : DifferentiableOn ℂ (fun w : ℂ => w + z) (points ⊤) := (differentiable_id.add_const z).differentiableOn
  have hti : InjOn (fun w : ℂ => w + z) (points ⊤) := fun x _ y _ h => add_right_cancel h
  set b₀ : ℂ → ℝ := fun w => 0 * (Seed.flow k 0 0).σ - ((Seed.flow k 0 0).A + (Seed.flow k 0 0).σ) * (l.liftMap w).im -
    (Seed.flow k 0 0).b * (l.liftMap w).re - (Seed.flow k 0 0).σ * l.argument w with hb₀
  have hbc : ContinuousOn b₀ H := corr_cont hv _
  have hdc : DifferentiableOn ℂ (fun w => l.project w + z) H := hdp.add_const z
  have hic : InjOn (fun w => l.project w + z) H := fun x hx y hy h => hi hx hy (add_right_cancel h)
  -- the unsigned field in one step
  have h1 : l.unsigned k z A = pullAdd hWin (fun w => l.project w + z) (fun w => 0 + b₀ w) A :=
    N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := ⊤) (W := hWin) ht hti (fun _ _ => mem_univ _) continuousOn_const hdp hi
      (fun _ _ => mem_univ _) hbc A
  have hβc : ContinuousOn (fun w => 0 + b₀ w) H := continuousOn_const.add hbc
  have h2 : centeredOut k (-l.unsigned k z A) =
      pullAdd hWin (fun w => l.project (-w⁻¹) + z) (fun w => (0 + b₀ (-w⁻¹)) + chi k * (2 * w.arg - π)) A := by
    unfold centeredOut
    rw [neg_neg, h1]
    exact N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (W := hWin) hdc hic (fun _ _ => mem_univ _) hβc hdJ hiJ hmJ harg A
  have hd3 : DifferentiableOn ℂ (fun w => l.project (-w⁻¹) + z) H := hdc.comp hdJ hmJ
  have hi3 : InjOn (fun w => l.project (-w⁻¹) + z) H := hic.comp hiJ hmJ
  have hβ : EqOn (fun w => (0 + b₀ (-w⁻¹)) + chi k * (2 * w.arg - π)) (fun w => -chi k * lensTerm l w) H := fun w _ => by
    simp only [hb₀, lensTerm]
    rw [e1, e2, e3]; ring
  have hLc := lensTerm_cont hv
  -- both sides as pullbacks of the same field
  have h3 : coordField hWin F α (chi k) (shift A (c₀ * chi k)) =
      shift (pullAdd hWin (fun w => l.project (-w⁻¹) + z) (fun w => -chi k * α w + (c₀ - c₁) * chi k) A) (c₁ * chi k) := by
    unfold coordField
    rw [N14_1.pullAdd_congrOn (V := hWin) (g := fun w => l.project (-w⁻¹) + z) (b := fun w => -chi k * α w) hF (fun _ _ => rfl)]
    rw [PlaneTurn.pullAdd_shift (U := ⊤) (V := hWin) hd3 hi3 (fun _ _ => mem_univ _)
      (g := fun w => -chi k * α w + (c₀ - c₁) * chi k) ((continuousOn_const.mul hα).add continuousOn_const)
      (c₀ * chi k) ((c₀ - c₁) * chi k) (fun w _ => by ring) A]
    congr 1; ring
  rw [h2, h3] at he
  have h4 : ∀ {T T' : HField} {c : ℝ}, shift T c = shift T' c → T = T' := fun {T T' c} h => add_right_cancel h
  have h5 := pull_inj (U := ⊤) (V := hWin) hd3 hi3 (fun _ _ => mem_univ _)
    (((hβc.comp hdJ.continuousOn hmJ)).add harg) ((continuousOn_const.mul hα).add continuousOn_const) (h4 he)
  intro w hw
  have h6 : -chi k * lensTerm l w = -chi k * α w + (c₀ - c₁) * chi k := (hβ hw).symm.trans (h5 hw)
  exact mul_left_cancel₀ hχ (by linear_combination h6)

end IGBlueprint.Lib.N63_2Fin
