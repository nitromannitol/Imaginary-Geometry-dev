import IGBlueprint.Lib.N40_4FinWal
import IGBlueprint.Lib.N40_4FinSlw
import IGBlueprint.Lib.N48_1Fin
import IGBlueprint.Lib.N48_4FinSec

/-!
# Node 48.4: the walls of the sector are the walls of the past

`walls_ae`: the two origin rays are a sample of the rays from 0, the common section of the field is the one of the first ray, and the walls of
the sector are the two walls of the past of the contour at 0. A whole period moves both walls by one sheet.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N34_5Fin (wls wls_eq sheet_pos)
open IGBlueprint.Lib.N36_2Fin (flw per dd Two sheet_I sheet_arg)

variable {K : ℝ}

/-- The seed of the ordinary period is a sector. -/
theorem sector_flow (hK : narrow K) : (Seed.flow (dual K) 0 0).sector K := by
  have hk := flw hK.1
  have hr := N21_2.seed_r_pos (good hk)
  refine ⟨hK.1, rfl, good hk, ?_⟩
  show period (dual K) / 2 ≤ (sd (dual K)).r
  rw [per hk]; linarith

theorem pas_ext {a b : Passage} (h1 : a.I = b.I) (h2 : a.pos = b.pos) (h3 : a.arg = b.arg) (h4 : a.offset = b.offset) : a = b := by
  cases a; cases b; simp_all

/-- A whole period is a full turn of the angle. -/
theorem origin_neg (hk : flowing (dual K)) (g : PlaneField) :
    originRay (sd (dual K)) (3 * π / 2) g = originRay (sd (dual K)) (-π / 2) (shift g (((1 : ℤ) : ℝ) * (sd (dual K)).r)) := by
  have hσ := N34_5FinDsk.seed_flow (dual K) hk.1
  have hs : 0 < (sd (dual K)).σ := by
    have h1 : (sd (dual K)).r = 2 * π * (sd (dual K)).σ := (per hk).symm
    have h2 := N21_2.seed_r_pos (good hk)
    rw [h1] at h2
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h2
  rw [← N40_4Fin.originRay_add hs, show (sd (dual K)).r = 2 * π * (sd (dual K)).σ from (per hk).symm, mul_div_cancel_right₀ _ hs.ne']
  congr 1; ring

/-- **The walls of the sector.** -/
theorem walls_ae (hK : narrow K) : ∃ L R : PlaneField → Ray, Two (dual K) 0 L R ∧ ∀ᵐ h ∂wpField (sd (dual K)).r,
    sectorField (sd (dual K)) h = wallSection (dual K) L id h.rep ∧
    wallLines (sd (dual K)) (sectorWalls (sd (dual K)) (sectorField (sd (dual K)) h)) =
      incidentPair (dual K) (wls (L h.rep) (R h.rep)) .left ∧
    ∀ m : ℤ, let d := sectorWalls (sd (dual K)) (sectorField (sd (dual K)) h)
      let d' := sectorWalls (sd (dual K)) (shift (sectorField (sd (dual K)) h) (m * (sd (dual K)).r))
      Shf m (wallLines (sd (dual K)) d).1 (wallLines (sd (dual K)) d').1 ∧ Shf m (wallLines (sd (dual K)) d).2 (wallLines (sd (dual K)) d').2 := by
  have hk := flw hK.1
  have hp := sector_flow hK
  have hg := good hk
  obtain ⟨L, hL, eL⟩ := N40_3Fin.exists_wall hg hk.2 (π / 2)
  obtain ⟨R, hR, eR⟩ := N40_3Fin.exists_wall hg hk.2 (-π / 2)
  refine ⟨L, R, ⟨N34_5Fin.smp_of hk hL.sample, N34_5Fin.smp_of hk hR.sample⟩, ?_⟩
  filter_upwards [eL, eR, N40_4Fin.ae_nice_origin hp (π / 2), N40_4Fin.ae_nice_origin hp (-π / 2), N40_4Fin.ray_turned hp (π / 2),
    N40_4Fin.ray_turned hp (-π / 2)] with h a1 a2 ⟨E, i, nE, a3⟩ ⟨E', j, nE', a4⟩ a5 a6
  have hc : (sd (dual K)).r = 2 * π * (sd (dual K)).σ := (per hk).symm
  have eg : sectorField (sd (dual K)) h = shift h.rep (((-i : ℤ) : ℝ) * (sd (dual K)).r) := by
    show (originRay (sd (dual K)) (π / 2) h.rep).sequence.groundField (sd (dual K)) h.rep = _
    unfold Ray.groundField
    rw [a3, N29_7Fin.groundIndex_sequence nE]
  have o1 : ∀ n : ℤ, originRay (sd (dual K)) (π / 2) (shift h.rep (n * (sd (dual K)).r)) = E.addIndex (i + n) := fun n => by
    rw [a5 n, a3, PlaneTurn.addIndex_addIndex]
  have o2 : ∀ n : ℤ, originRay (sd (dual K)) (3 * π / 2) (shift h.rep (n * (sd (dual K)).r)) = E'.addIndex (j + (n + 1)) := fun n => by
    rw [origin_neg hk, N25_2Pin.shift_shift, ← add_mul, ← Int.cast_add, a6 (n + 1), a4, PlaneTurn.addIndex_addIndex]
  have w1 : ∀ n : ℤ, (wallLines (sd (dual K)) (sectorWalls (sd (dual K)) (shift h.rep (n * (sd (dual K)).r)))).1 = sheets (sd (dual K)) (π / 2) (E.addIndex (i + n)).sequence 0 := fun n => by
    show sheets (sd (dual K)) (π / 2) (originRay (sd (dual K)) (π / 2) _).sequence 0 = _
    rw [o1]
  have w2 : ∀ n : ℤ, (wallLines (sd (dual K)) (sectorWalls (sd (dual K)) (shift h.rep (n * (sd (dual K)).r)))).2 =
      sheets (sd (dual K)) (3 * π / 2) (E'.addIndex (j + (n + 1))).sequence 0 := fun n => by
    show sheets (sd (dual K)) (3 * π / 2) (originRay (sd (dual K)) (3 * π / 2) _).sequence 0 = _
    rw [o2]
  refine ⟨?_, ?_, fun m => ?_⟩
  · show (originRay (sd (dual K)) (π / 2) h.rep).sequence.groundField (sd (dual K)) h.rep = (L h.rep).groundField (sd (dual K)) h.rep
    rw [a1]
  · have e1 : wls (L h.rep) (R h.rep) = (E.sequence, (E'.addIndex (j - i)).sequence) := by rw [a1, a2, a3, a4, wls_eq nE]
    rw [eg, e1]
    refine Prod.ext ?_ ?_
    · rw [w1]
      show _ = sheets (sd (dual K)) (π / 2) E.sequence 0
      rw [add_neg_cancel, N26_1Fin.addIndex_zero]
    · rw [w2]
      show _ = sheets (sd (dual K)) (-π / 2) (E'.addIndex (j - i)).sequence 1
      refine pas_ext ?_ ?_ ?_ ?_
      · rw [sheet_I nE', sheet_I nE']
      · rw [sheet_pos nE', sheet_pos nE']; congr 1; ring
      · rw [sheet_arg nE', sheet_arg nE']
      · show -(3 * π / 2) * (sd (dual K)).σ - ((0 : ℤ) : ℝ) * (sd (dual K)).r = -(-π / 2) * (sd (dual K)).σ - ((1 : ℤ) : ℝ) * (sd (dual K)).r
        rw [hc]; push_cast; ring
  · have eg' : shift (sectorField (sd (dual K)) h) (m * (sd (dual K)).r) = shift h.rep (((-i + m : ℤ) : ℝ) * (sd (dual K)).r) := by
      rw [eg, N25_2Pin.shift_shift, ← add_mul, ← Int.cast_add]
    intro d d'
    have hd : d = sectorWalls (sd (dual K)) (shift h.rep (((-i : ℤ) : ℝ) * (sd (dual K)).r)) := congrArg (sectorWalls (sd (dual K))) eg
    have hd' : d' = sectorWalls (sd (dual K)) (shift h.rep (((-i + m : ℤ) : ℝ) * (sd (dual K)).r)) := congrArg (sectorWalls (sd (dual K))) eg'
    rw [hd, hd']
    constructor
    · rw [w1, w1]
      refine ⟨?_, ?_, ?_⟩
      · rw [sheet_pos nE, sheet_pos nE]; exact N36_2Fin.deck_line E _ _ _ (by ring)
      · rw [sheet_I nE, sheet_I nE]
      · rw [sheet_arg nE, sheet_arg nE]
    · rw [w2, w2]
      refine ⟨?_, ?_, ?_⟩
      · rw [sheet_pos nE', sheet_pos nE']; exact N36_2Fin.deck_line E' _ _ _ (by ring)
      · rw [sheet_I nE', sheet_I nE']
      · rw [sheet_arg nE', sheet_arg nE']

end IGBlueprint.Lib.N48_4Fin
