import IGBlueprint.Lib.N36_2FinDefs
import IGBlueprint.Lib.N27_5FinHRBank
import IGBlueprint.Lib.N34_5FinDsk

/-!
# Node 36.2, step `FieldStep`: the law of the disk field, and its additive constant

`ae_val`: the field of the half-plane has almost surely the boundary value `val0 K` on the right of the origin. `shift_pin`: so two typical
fields which differ by a constant are equal. `law_neg`: minus the field with the plain heights is the field of the half-plane.
`uns_shift`: a constant added to the plane field is added to the field of the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N36_2Fin.Fie

open IGBlueprint IGBlueprint.Lib.N27_5FinHR

/-- The boundary value of the field of the half-plane. -/
theorem ae_val (k : ℝ) : ∀ᵐ g ∂J k, Val g (val0 k) := by
  have hc : ContinuousOn (Word.bare.mean k) IGBlueprint.H := N2_2Integrand.continuousOn_mean Word.bare k
  have hG := N25_2.gff_gffLaw N37_3.hWin_adm (m := Word.bare.mean k)
    (hc.locallyIntegrableOn hWin.isOpen.measurableSet)
  have h1 : ∀ᵐ g ∂Word.bare.field k, ∀ j, Tendsto (fun n => g (tst j n)) atTop (𝓝 (val0 k)) := by
    refine ae_all_iff.2 fun j => ?_
    obtain ⟨C, hC, hv⟩ := tst_var j
    filter_upwards [N28_3.ae_centered_gff_geometric hG (tst j) C hC (.of_forall hv)] with g hg
    have h2 := hg.add (tst_mean hc (c := val0 k) (fun x hx => by
      rw [← bare_height k hx]
      refine (N2_2Integrand.mean_ext Word.bare k).2.2 x fun h => ?_
      rcases h with h | ⟨⟨i, -⟩ | ⟨i, -⟩⟩
      · exact hx.ne' h
      · exact i.elim0
      · exact i.elim0) j)
    rw [zero_add] at h2
    refine h2.congr fun n => ?_
    show g (tst j n) - _ + _ = _
    ring
  exact h1.mono fun g hg => .of_forall hg

theorem shift_pin {g : HField} {c v : ℝ} (h : Val (-g) v) (h' : Val (-shift g c) v) : shift g c = g := by
  have h1 : Val (-shift g c) (v + -c) := h.congr one_pos fun φ _ => by
    show -(shift g c φ) = -(g φ) + -c * ∫ z, φ z
    rw [N25_2Pin.shift_apply]; unfold mass; ring
  have h2 := h1.unique h'
  rw [show c = 0 by linarith, N25_2Pin.shift_zero]

/-- **Minus the field with the plain heights is the field of the half-plane.** -/
theorem law_neg (K : ℝ) : (plainHeights K).law.map (fun T : HField => -T) = J K := by
  have hU : LQGMetric.ZBAdmissible hWin := N7_1F.hWin_adm
  have hcm : ContinuousOn (plainHeights K).mean (points hWin) :=
    (N34_5FinDsk.cont_two (-lam K) (lam K)).congr (N34_5FinDsk.plain_mean _)
  have h1 : (plainHeights K).law.map (fun T : HField => -T) = gffLaw hWin fun x => -(plainHeights K).mean x :=
    N34_5FinDsk.neg_law hU hcm
  rw [h1]
  refine N34_5FinDsk.gff_congr hU hcm.neg fun z hz => ?_
  have h2 : EqOn (Word.bare.mean K) (N9_5Fin.two (lam K) (-lam K)) H := by
    refine N9_5Fin.two_mean ?_ (N2_2Integrand.mean_ext Word.bare K) (fun x hx => ?_) fun x hx => ?_
    · unfold InteractingSLE.forceJumpSet
      exact (finite_singleton _).union ((finite_range _).union (finite_range _))
    · have h : InteractingSLE.forceBoundaryData K Word.bare.ρL Word.bare.ρR Word.bare.xL Word.bare.xR x =
          Real.pi / Real.sqrt K * (1 + 0) := by
        unfold InteractingSLE.forceBoundaryData
        rw [ite_eq_right (not_lt.2 hx.le)]
        congr 2
      refine h.trans ?_
      show Real.pi / Real.sqrt K * (1 + 0) = π / Real.sqrt K
      ring
    · have h : InteractingSLE.forceBoundaryData K Word.bare.ρL Word.bare.ρR Word.bare.xL Word.bare.xR x =
          -(Real.pi / Real.sqrt K) * (1 + 0) := by
        unfold InteractingSLE.forceBoundaryData
        rw [ite_eq_left hx]
        congr 2
      refine h.trans ?_
      show -(Real.pi / Real.sqrt K) * (1 + 0) = -(π / Real.sqrt K)
      ring
  show -(plainHeights K).mean z = Word.bare.mean K z
  rw [N34_5FinDsk.plain_mean K hz, h2 hz]
  unfold N9_5Fin.two
  ring

/-- **A constant added to the plane field is added to the field of the disk.** -/
theorem uns_shift {l : Lens} (hv : l.valid) (hi : InjOn l.project H) (k : ℝ) (z : ℂ) (h : PlaneField) (c : ℝ) :
    l.unsigned k z (shift h c) = shift (l.unsigned k z h) c := by
  obtain ⟨hL, -⟩ := N34_5FinDsk.lift_conf hv
  obtain ⟨hac, -⟩ := N34_5FinDsk.arg_lens hv
  have hpd : DifferentiableOn ℂ l.project H := hL.cexp
  have hc : ContinuousOn (fun ζ => 0 * (Seed.flow k 0 0).σ - ((Seed.flow k 0 0).A + (Seed.flow k 0 0).σ) * (l.liftMap ζ).im -
      (Seed.flow k 0 0).b * (l.liftMap ζ).re - (Seed.flow k 0 0).σ * l.argument ζ) H :=
    ((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hL.continuousOn))).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hL.continuousOn))).sub (continuousOn_const.mul hac)
  have h1 : moveField ⊤ z 0 (shift h c) = shift (moveField ⊤ z 0 h) c := by
    rw [N29_12Fin.shift_move, N29_8Prop.moveField_shift (fun _ _ => mem_univ _)]
  show pullAdd hWin l.project _ (moveField ⊤ z 0 (shift h c)) = shift (pullAdd hWin l.project _ (moveField ⊤ z 0 h)) c
  rw [h1, N21_2Fin.pullAdd_shift hpd hi (fun _ _ => mem_univ _) hc c 0 (fun ζ _ => (sub_zero _).symm), sub_zero]

end IGBlueprint.Lib.N36_2Fin.Fie
