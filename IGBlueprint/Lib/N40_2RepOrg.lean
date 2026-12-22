import IGBlueprint.Lib.N40_2RepParts
import IGBlueprint.Lib.N29_2ClosedA
import IGBlueprint.Lib.N29_2IndexExtension
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N22_1FinLift
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N28_2Proof

/-!
# Node 40.2, repaired form: the ray from the origin

`originPart`: the ray from the origin is measurable in the field and aligned with it. The normalized ray is a measurable
function of the field modulo the period (28.3, proved as `N28_4Fin.n28_3_of`), one of its lifts is aligned with the canonical
representative (`N28_4Fin.ae_entrance_aligned`), hence one is aligned with every representative, and the integer of the lift is
read by a Borel map.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib

/-- The weight of a sector is below four. -/
theorem sector_q_lt {K : ℝ} {p : Seed} (hp : p.sector K) : p.q < 4 := by
  obtain ⟨hK, hpq, -, -⟩ := hp
  rw [hpq]; unfold dual; rw [div_lt_iff₀ (by linarith)]; linarith

/-- The chosen version of the normalized ray is a version. -/
theorem planeVersion_spec {p : Seed} (hp : p.good) (hq : p.q < 4) : PlaneVersion p (planeVersion p) :=
  Classical.epsilon_spec
    (N29_2Closed.exists_planeVersion_of_good @N27_5Closed.n27_5 @N28_2Proof.n28_2 hp hq)

/-- The normalized ray of almost every field is generated, and one of its lifts is aligned with the field. -/
theorem ae_version_aligned {p : Seed} (hp : p.good) (hq : p.q < 4) :
    ∀ᵐ y ∂wpField p.r, (planeVersion p y).generated ∧
      ∃ i : ℤ, ((planeVersion p y).addIndex i).aligned p y.rep := by
  have hF := planeVersion_spec hp hq
  have h : ∀ᵐ x ∂entrance p, x.1.generated ∧ ∃ i : ℤ, (x.1.addIndex i).aligned p x.2.rep := by
    filter_upwards [(N24_5.Closed.isEntrance hp).2.2.1, N28_4Fin.ae_entrance_aligned hp] with x h1 h2
    exact ⟨fun t => (h1.2 t).1, h2⟩
  rw [N29_2Closed.entrance_eq_map hp hF] at h
  exact ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable h

/-- **The ray from the origin**, with any constant added to the field. -/
theorem originRay_spec {p : Seed} (hp : p.good) (hq : p.q < 4) (θ : ℝ) :
    AEMeasurable (fun h : WPField p.r => originRay p θ h.rep) (wpField p.r) ∧
    ∀ᵐ h ∂wpField p.r, (originRay p θ h.rep).aligned p (shift h.rep (θ * p.σ)) := by
  have hr := N21_2.seed_r_pos hp
  have hF := planeVersion_spec hp hq
  set c := θ * p.σ
  have hG : Measurable fun h : WPField p.r => shift h.rep c :=
    (N29_7Fin.measurable_shift c).comp (N21_2.measurable_rep hr)
  have hRm := N29_1.measurable_modField_raise hr c
  have h1 : ∀ᵐ h ∂wpField p.r, (planeVersion p (h.raise c)).generated ∧
      ∃ i : ℤ, ((planeVersion p (h.raise c)).addIndex i).aligned p (h.raise c).rep := by
    have h0 := ae_version_aligned hp hq
    rw [← N29_1.wpField_map_raise hp c] at h0
    exact ae_of_ae_map hRm.aemeasurable h0
  have h2 : ∀ᵐ h ∂wpField p.r, (planeVersion p (h.raise c)).generated ∧
      ∃ i : ℤ, ((planeVersion p (h.raise c)).addIndex i).aligned p (shift h.rep c) := by
    filter_upwards [h1] with h ⟨hg, i, hi⟩
    obtain ⟨j, hj⟩ := N21_2.reduce_eq_iff.1 (N21_2.reduce_rep hr (h.raise c))
    refine ⟨hg, i + j, ?_⟩
    have h3 := N29_1.aligned_add_int (N24_5Ray.atTip_of_generated hg 0).1 hi j
    rwa [← hj] at h3
  obtain ⟨I, hI, hIe⟩ := N29_2.exists_measurable_alignedIndex hp
  have hal : ∀ᵐ h ∂wpField p.r, (originRay p θ h.rep).aligned p (shift h.rep c) :=
    h2.mono fun h hh => Classical.epsilon_spec hh.2
  refine ⟨⟨fun h => (planeVersion p (h.raise c)).addIndex (I (planeVersion p (h.raise c), shift h.rep c)), ?_, ?_⟩, hal⟩
  · have hv := hF.1.comp hRm
    exact N22_1Fin.measurable_addIndexP.comp ((hI.comp (hv.prodMk hG)).prodMk hv)
  · filter_upwards [h2, hal] with h hh ha
    show (planeVersion p (h.raise c)).addIndex _ = _
    rw [hIe _ _ hh.1 _ ha]

theorem originPart : OriginPart := fun _ _ θ hp _ => originRay_spec hp.2.2.1 (sector_q_lt hp) θ

end IGBlueprint.Lib.N40_2Rep
