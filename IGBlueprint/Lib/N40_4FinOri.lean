import IGBlueprint.Lib.N40_4FinShf
import IGBlueprint.Lib.N29_7FinBanks

/-!
# Node 40.4: the origin rays of the field and of its section on the ground sheet

`ae_fine_origin`: the origin ray of each angle is a good ray. `ae_origin_line`: its line, and that of the field shifted by `m`
periods, which is the line moved by `m` sheets. `sector_shift`: `sectorField` is such a shift.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N40_2Rep (sector_q_lt planeVersion_spec)
open IGBlueprint.Lib.N29_7Fin (Fine ae_fine sheet_line)

variable {p : Seed} {K : ℝ}

theorem ae_fine_origin (hp : p.sector K) (θ : ℝ) : ∀ᵐ h ∂wpField p.r, Fine (originRay p θ h.rep) := by
  have hpg := hp.2.2.1
  have hq := sector_q_lt hp
  have hr := N21_2.seed_r_pos hpg
  have hF := planeVersion_spec hpg hq
  have h0 : ∀ᵐ y ∂wpField p.r, Fine (planeVersion p y) := by
    have h : ∀ᵐ x ∂entrance p, Fine x.1 := by
      have h1 := ae_fine hpg hq
      rw [← N24_5.Closed.map_fst_entrance hpg] at h1
      exact ae_of_ae_map measurable_fst.aemeasurable h1
    rw [N29_2Closed.entrance_eq_map hpg hF] at h
    exact ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable h
  rw [← N29_1.wpField_map_raise hpg (θ * p.σ)] at h0
  exact (ae_of_ae_map (N29_1.measurable_modField_raise hr (θ * p.σ)).aemeasurable h0).mono fun h h1 => h1.addIndex _

/-- The lines of the origin ray. -/
theorem ae_origin_line (hp : p.sector K) (θ : ℝ) : ∀ᵐ h ∂wpField p.r, Fine (originRay p θ h.rep) ∧ ∀ m : ℤ,
    originRay p θ (shift h.rep (m * p.r)) = (originRay p θ h.rep).addIndex m ∧
    (sheets p θ (originRay p θ (shift h.rep (m * p.r))).sequence 0).pos = deck m ∘ (originRay p θ h.rep).tipLog := by
  filter_upwards [ae_fine_origin hp θ, start_turned hp θ] with h h1 ⟨_, h2⟩
  refine ⟨h1, fun m => ?_⟩
  have e : originRay p θ (shift h.rep (m * p.r)) = (originRay p θ h.rep).addIndex m := congrArg HeldRay.e (h2 m)
  refine ⟨e, ?_⟩
  rw [e, (sheet_line (h1.addIndex m) p θ 0).2.1]
  funext t
  show deck 0 (((originRay p θ h.rep).addIndex m).tipLog t) = deck m _
  rw [N29_1.tipLog_addIndex]; simp [deck]

theorem sector_shift (p : Seed) (h : WPField p.r) : ∃ m : ℤ, sectorField p h = shift h.rep (m * p.r) := ⟨_, rfl⟩

end IGBlueprint.Lib.N40_4Fin
