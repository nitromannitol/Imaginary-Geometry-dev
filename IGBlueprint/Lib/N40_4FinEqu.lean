import IGBlueprint.Lib.Stm29_5
import IGBlueprint.Lib.N40_4FinWid

/-!
# Node 40.4: the fields in the gaps, if the period is the width of the sector; `FieldStep`

For `r = π σ` the upper wall is the next sheet of the lower wall, and the gaps are the lenses of 29.7.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_9Fin
open IGBlueprint.Lib.N40_3Fin (of_plaw sigma_facts)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)

variable {p : Seed} {K : ℝ}

/-- Two passages with the same line give the same lenses. -/
theorem occupied_congr {l : Lens} {A C C' : Passage} (h1 : C.pos = C'.pos) (h2 : C.I = C'.I) (h3 : C.arg = C'.arg)
    (h : l.incident A C ∧ l.calibrated A C) : l.incident A C' ∧ l.calibrated A C' := by
  obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := h
  have e1 : A.gapRegion C = A.gapRegion C' := by unfold Passage.gapRegion Passage.below; rw [h1]
  have e2 : C.packedLine = C'.packedLine := by unfold Passage.packedLine; rw [h1]
  refine ⟨⟨a1, e1 ▸ a2, e2 ▸ a3⟩, a4, ?_⟩
  unfold Lens.agrees at a5 ⊢
  rwa [h1, h2, h3] at a5

/-- The gaps for the smallest period. -/
theorem occupied_based {a : PlaneRay} (ha : Fine a) (l : Lens) :
    l.occupied p (a.sequence, (a.addIndex 1).sequence) ↔ l.based p (π / 2) a.sequence := by
  obtain ⟨b1, b2, b3⟩ := sheet_line (ha.addIndex 1) p (3 * π / 2) 0
  obtain ⟨c1, c2, c3⟩ := sheet_line ha p (π / 2) 1
  have e1 : (sheets p (3 * π / 2) (a.addIndex 1).sequence 0).pos = (sheets p (π / 2) a.sequence 1).pos := by
    rw [b2, c2, N29_5Fin.deck_zero_comp]; funext t; exact N29_1.tipLog_addIndex 1 t
  have e2 : (sheets p (3 * π / 2) (a.addIndex 1).sequence 0).I = (sheets p (π / 2) a.sequence 1).I := by rw [b1, c1]
  have e3 : (sheets p (3 * π / 2) (a.addIndex 1).sequence 0).arg = (sheets p (π / 2) a.sequence 1).arg := by
    rw [b3, c3]
    unfold arc
    rw [show (a.addIndex 1).tipLog = deck 1 ∘ a.tipLog from funext fun t => N29_1.tipLog_addIndex 1 t, logSecants_deck]
  exact ⟨occupied_congr e1 e2 e3, occupied_congr e1.symm e2.symm e3.symm⟩

theorem cone_gap (hp : p.good) (hr : p.r = π * p.σ) : coneHeights p (-(π * p.σ / 2)) = gapHeights p.q := by
  have e := lp_eq hp.1
  have hσ : p.σ = chi p.q := rfl
  unfold coneHeights gapHeights
  congr 1
  funext x
  rw [hr, hσ]
  split_ifs <;> linarith

/-- From the fields in the lenses to the fields in the gaps. -/
theorem gap_of_lens (hp : p.good) (hr : p.r = π * p.σ) {a : PlaneRay} (hc : Clean a) {J : Measure PlaneField}
    (h : LensFields p (π / 2) π a.sequence J) : GapLaw p (a.sequence, (a.addIndex 1).sequence) J := by
  have hf : ∀ l : Lens, l.based p (π / 2) a.sequence → (l.field p 0 : PlaneField → HField) =
      (fun g => shift g (-(π * p.σ))) ∘ l.field p π := fun l hl => funext fun f => by
    rw [field_angle hc hl.1 0 π f, sub_zero]; rfl
  constructor
  · intro n l hl hi
    have hl' : ∀ i, (l i).based p (π / 2) a.sequence := fun i => (occupied_based hc.fine _).1 (hl i)
    have h1 := (h.2 n l hl' hi).comp (fun _ g => shift g (-(π * p.σ))) fun _ => N5_3Fin.measurable_shift _
    convert h1 using 2 with i
    exact hf _ (hl' i)
  · intro l hl
    have hl' := (occupied_based hc.fine _).1 hl
    obtain ⟨h1, h2⟩ := h.1 l hl'
    rw [hf l hl']
    refine ⟨(N5_3Fin.measurable_shift _).comp_aemeasurable h1, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable (N5_3Fin.measurable_shift _).aemeasurable h1, h2, ← cone_gap hp hr,
      ← cone_shift hp (-(π * p.σ / 2)) ((π - π / 2) * p.σ)]
    congr 1
    funext g
    congr 1; ring

theorem measurable_next : Measurable fun x : Ray => Ray.addIndex x 1 :=
  measurable_pi_iff.2 fun n => (PlaneTurn.measurable_planeRay_addIndex 1).comp (measurable_pi_apply n)

/-- **The fields in the gaps for the smallest period.** -/
theorem field_equal (hp : p.sector K) (hr : p.r = π * p.σ) : Conditional (wpField p.r) (walls p) (sectorField p) (GapLaw p) := by
  have hσ := (sigma_facts hp).1
  have hg := hp.2.2.1
  have hk := sector_q_lt hp
  have hpi := Real.pi_pos
  have h2 : p.r / p.σ = π := by rw [hr, mul_div_cancel_right₀ _ hσ.ne']
  have hd : (![π / 2, π] : Fin 2 → ℝ) 1 - (![π / 2, π] : Fin 2 → ℝ) 0 ∈ Ioo 0 (p.r / p.σ) := by
    show π - π/2 ∈ _
    rw [h2]; constructor <;> linarith
  obtain ⟨γ, e, j, S, hw⟩ := exists_walls_smp hp π
  have h295 : IGBlueprint.Lib.Stm.n29_5 := N29_5Closed.n29_5_of @N27_5Closed.n27_5 @N28_2Proof.n28_2
  obtain ⟨k, hgiv, hR⟩ := conditional_fields @h295 hg hk S.fam hd
  have := isProb_plaw hg
  have hrep := N21_2.measurable_rep (N21_2.seed_r_pos hg)
  have hmap : (wpField p.r).map (fun h => h.rep) = plaw p := by unfold plaw; rw [N28_3.plane_background_law hg]
  have hgiv' := N73_1Fin.given_pull (P := wpField p.r) (f := fun h => h.rep) hrep.aemeasurable (hmap ▸ hgiv)
  have hR' := of_plaw hg (ae_of_ae_map hgiv.1 hR)
  have hcl : ∀ᵐ h ∂wpField p.r, Clean (e h.rep 0) := by
    have h1 : (plaw p).map (fun x => e x 0) = p.rayLaw := by
      rw [← N24_5.Closed.map_fst_entrance hg, ← (S.law 0).2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (S.law 0).1]
      rfl
    have h2 := ae_clean (P := plaw p) @h295 hg hk S.fam hd
    rw [← h1] at h2
    exact of_plaw hg (ae_of_ae_map (S.meas_e 0) h2)
  have hfirst : ∀ᵐ h ∂wpField p.r, (walls p h).1 = (e h.rep 0).sequence ∧ (walls p h).2 = ((e h.rep 0).addIndex 1).sequence ∧
      sectorField p h = gr p id j h.rep := by
    filter_upwards [hw, ray_turned hp (π / 2)] with h a1 a2
    obtain ⟨m, hm⟩ := sector_shift p h
    refine ⟨a1.2.1, ?_, a1.1⟩
    have h3 : originRay p (3 * π / 2) (sectorField p h) = (originRay p (π / 2) (sectorField p h)).addIndex 1 := by
      rw [show 3 * π / 2 = π / 2 + p.r / p.σ by rw [h2]; ring, originRay_add hσ, hm, N25_2Pin.shift_shift, ← add_mul,
        ← Int.cast_add, a2, a2, PlaneTurn.addIndex_addIndex]
    show (originRay p (3 * π / 2) (sectorField p h)).sequence = _
    rw [h3, ← PlaneTurn.sequence_addIndex, a1.2.1, PlaneTurn.sequence_addIndex]
  have hfro := of_plaw hg S.frozen
  refine field_of hp (F := fun h => (γ h.rep 0).ground) hgiv'.1 hgiv' (e := fun x => (x, Ray.addIndex x 1)) (d := Prod.fst) ?_
    (measurable_id.prodMk measurable_next) measurable_fst ?_ ?_ ?_ ?_
  · filter_upwards [hfirst, hfro] with h a1 a2
    rw [a1.2.2]; exact a2.2.2.symm
  · filter_upwards [hfirst, hfro] with h a1 a2
    show walls p h = ((γ h.rep 0).ground, Ray.addIndex (γ h.rep 0).ground 1)
    rw [a2.1, PlaneTurn.sequence_addIndex]; exact Prod.ext a1.1 a1.2.1
  · filter_upwards [hfirst, hfro] with h a1 a2
    rw [a2.1]; exact a1.1
  · filter_upwards [hfirst, of_plaw hg S.nice] with h a1 a2
    rw [a1.1, a1.2.1]
    exact ⟨fun n => N29_7Fin.good_seq (a2 0).1 n, fun n => N32_3Fin.good_seq (a2 0).1 1 n⟩
  · filter_upwards [hfirst, hfro, hR', hcl] with h a1 a2 a3 a4
    have h3 : walls p h = ((e h.rep 0).sequence, ((e h.rep 0).addIndex 1).sequence) := Prod.ext a1.1 a1.2.1
    rw [h3]
    refine gap_of_lens hg hr a4 ?_
    rw [a2.1] at a3 ⊢
    exact a3

/-- **The fields in the gaps, given the walls.** -/
theorem fieldStep : FieldStep := by
  intro K p hp
  have hσ := (sigma_facts hp).1
  have h1 : period p.q / 2 ≤ p.r := hp.2.2.2
  have h2 : period p.q / 2 = π * p.σ := by
    show 2 * π * chi p.q / 2 = π * chi p.q; ring
  rw [h2] at h1
  rcases h1.eq_or_lt with h | h
  · exact field_equal hp h.symm
  · exact field_wide hp h

end IGBlueprint.Lib.N40_4Fin
