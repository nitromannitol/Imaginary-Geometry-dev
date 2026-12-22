import IGBlueprint.Lib.PlaneTurn
import IGBlueprint.Lib.N21_2Unique
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N29_1Dyadic

/-! Translation invariance of the whole-plane free field modulo a positive period. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N34_3

/-- Translation of the field, with no constant added, evaluates the pushed test. -/
theorem moveField_zero_apply (w : ℂ) (g : Fld ⊤) (φ : Test ⊤) :
    moveField ⊤ w 0 g φ = g (PlaneTurn.tpush w φ) := by
  have h1 : PullAdd (fun v => v + w) (fun _ => (0:ℝ)) g (moveField ⊤ w 0 g) :=
    Classical.epsilon_spec ⟨_, PlaneTurn.pullAdd_translate_spec w 0 g⟩
  rw [PlaneTurn.pullAdd_translate_unique w h1 (PlaneTurn.pullAdd_translate_spec w 0 g)]
  show SupercriticalConformalCovariance.ZBConformal.distPullback (PlaneTurn.bij_translate w) g φ +
    Distribution.ofFun (⊤ : Window) (fun _ : ℂ => (0:ℝ)) volume ⊤ φ = _
  rw [SupercriticalConformalCovariance.ZBConformal.distPullback_apply,
    Distribution.ofFun_apply ((locallyIntegrable_const (0:ℝ)).locallyIntegrableOn _)]
  simp only [smul_zero, integral_zero, add_zero]
  rfl

theorem mass_tpush (w : ℂ) (φ : Test ⊤) : mass (PlaneTurn.tpush w φ) = mass φ := by
  unfold mass
  rw [← integral_add_right_eq_self (fun z => PlaneTurn.tpush w φ z) w]
  simp only [PlaneTurn.tpush_add]

theorem planeCov_tpush (w : ℂ) (φ ψ : Test ⊤) :
    planeCov (PlaneTurn.tpush w φ) (PlaneTurn.tpush w ψ) = planeCov φ ψ := by
  unfold planeCov
  rw [← integral_add_right_eq_self (fun z => ∫ v, -Real.log ‖z - v‖ *
    PlaneTurn.tpush w φ z * PlaneTurn.tpush w ψ v) w]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← integral_add_right_eq_self (fun v => -Real.log ‖z + w - v‖ *
    PlaneTurn.tpush w φ (z + w) * PlaneTurn.tpush w ψ v) w]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [PlaneTurn.tpush_add, PlaneTurn.tpush_add, add_sub_add_right_eq_sub]

/-- Translation on the quotient field. -/
def moveRed (r : ℝ) (w : ℂ) (q : WPField r) : WPField r :=
  reduceField r (moveField ⊤ w 0 q.rep)

theorem measurable_moveRed {r : ℝ} (hr : 0 < r) (w : ℂ) : Measurable (moveRed r w) := by
  refine (N21_2.measurable_reduce r).comp
    ((N25_1.measurable_moveField w 0 fun v _ => ?_).comp (N21_2.measurable_rep hr))
  show v + w ∈ ((⊤ : Window) : Set ℂ)
  rw [N24_5.coe_top_window]
  exact mem_univ _

/-- **The whole-plane field modulo `r` is translation invariant.** -/
theorem wpField_map_moveRed {r : ℝ} (hr : 0 < r) (w : ℂ) :
    (wpField r).map (moveRed r w) = wpField r := by
  have hW : IsWPField (wpField r) := Classical.epsilon_spec (N21_2.exists_isWPField hr)
  haveI := hW.1
  have hm := measurable_moveRed hr w
  refine N21_2.isWPField_unique hr
    ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, fun φ hφ => ?_⟩ hW
  rw [integral_map hm.aemeasurable (N21_2.measurable_character hr hφ).aestronglyMeasurable]
  have hres : resonant r (PlaneTurn.tpush w φ) := by
    unfold resonant at hφ ⊢
    rwa [mass_tpush]
  have h1 : ∀ q : WPField r,
      (moveRed r w q).character φ = q.character (PlaneTurn.tpush w φ) := fun q => by
    rw [moveRed, N21_2.character_reduce hr hφ, moveField_zero_apply]
    rfl
  simp only [h1]
  rw [hW.2 _ hres, mass_tpush, planeCov_tpush]

/-- The law modulo the period of a translated and shifted field. -/
theorem map_reduce_shift_move {p : Seed} (hp : p.good) (w : ℂ) (c : ℝ) :
    (wpField p.r).map (fun q => reduceField p.r (shift (moveField ⊤ w 0 q.rep) c)) =
      wpField p.r := by
  have hr := N21_2.seed_r_pos hp
  have h1 : (fun q : WPField p.r => reduceField p.r (shift (moveField ⊤ w 0 q.rep) c)) =
      (fun q => q.raise c) ∘ moveRed p.r w := by
    funext q
    exact (N29_1.modField_raise_reduce hr c _).symm
  rw [h1, ← Measure.map_map (N29_1.measurable_modField_raise hr c) (measurable_moveRed hr w),
    wpField_map_moveRed hr, N29_1.wpField_map_raise hp]

end IGBlueprint.Lib.N34_3
