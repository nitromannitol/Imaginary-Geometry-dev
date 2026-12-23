import IGBlueprint.Lib.N61_3FinBar
import IGBlueprint.Lib.N56_9FinDefs
import IGBlueprint.Lib.N60_1FinScrMap

/-!
# Node 61.3: the shape of the lift does not depend on the opening angle

`shape_turn`: `properShape` reads the path only up to a turn of the disc together with the opening.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib

export IGBlueprint.Lib.N56_9Fin (radialPath fullLift properShape geometricBanks liftedGeometry)

variable {u u' : ℂ} {δ : ℝ} {A X : Curve}

/-- The turn as a homeomorphism. -/
def trnH (δ : ℝ) : Sph ≃ₜ Sph where
  toFun := trn δ
  invFun := trn (-δ)
  left_inv x := by rw [trn_trn, neg_add_cancel, trn_zero]
  right_inv x := by rw [trn_trn, add_neg_cancel, trn_zero]
  continuous_toFun := trn_cont δ
  continuous_invFun := trn_cont (-δ)

theorem disk_turn (h : cis (2 * u'.arg) = cis δ * cis (2 * u.arg)) (x : Sph) : coverDisk u' x = trn δ (coverDisk u x) := by
  unfold coverDisk
  split_ifs with h0
  · rw [trn_pt, mul_zero]
  · rw [trn_pt, h, mul_assoc]

theorem arg_symm (h : cis (2 * u'.arg) = cis δ * cis (2 * u.arg)) : cis (2 * u.arg) = cis (-δ) * cis (2 * u'.arg) := by
  rw [h, ← mul_assoc, N36_2Fin.Rad.cis_neg_mul, one_mul]

theorem lift_turn (h : cis (2 * u'.arg) = cis δ * cis (2 * u.arg)) (hX : X.liftsFrom u A) : X.liftsFrom u' (A.map (trn δ)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hX
  have e : coverDisk u' = trn δ ∘ coverDisk u := funext (disk_turn h)
  refine ⟨?_, h2, h3, h4, ?_, ?_⟩
  · rw [N6_3Fin.map_start_of (trn_cont δ), h1]
    show pt (cis δ * cis (2 * u.arg)) = pt (cis (2 * u'.arg))
    rw [h]
  · rw [e]; exact (trn_cont δ).comp_continuousOn h5
  · rw [e, ← N60_4Fin.map_comp h5 (trn_cont δ).continuousOn, h6]

theorem map_back (A : Curve) (δ : ℝ) : (A.map (trn δ)).map (trn (-δ)) = A := by
  rw [N60_4Fin.map_comp (trn_cont δ).continuousOn (trn_cont _).continuousOn]
  exact N60_4Fin.map_self fun x _ => by show trn (-δ) (trn δ x) = x; rw [trn_trn, neg_add_cancel, trn_zero]

theorem lift_iff (h : cis (2 * u'.arg) = cis δ * cis (2 * u.arg)) : X.liftsFrom u' (A.map (trn δ)) ↔ X.liftsFrom u A := by
  refine ⟨fun h1 => ?_, lift_turn h⟩
  have h2 := lift_turn (arg_symm h) h1
  rwa [map_back] at h2

theorem trace_turn (h : cis (2 * u'.arg) = cis δ * cis (2 * u.arg)) (A : Curve) : coverTrace u' (A.map (trn δ)) = coverTrace u A := by
  unfold coverTrace
  congr 1; funext X; exact propext (lift_iff h)

theorem occ_turn (h : cis (2 * u'.arg) = cis δ * cis (2 * u.arg)) {Z : BankPair} (hZ : Z.occupiedAt u X) : Z.occupiedAt u' X := by
  have e : coverDisk u' = trn δ ∘ coverDisk u := funext (disk_turn h)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hZ
  refine ⟨h1, ?_, ?_, fun C hC => ?_, h5, h6, h7⟩
  · rw [e]; exact (trn_cont δ).comp_continuousOn h2
  · rw [e]; exact (trnH δ).injective.comp_injOn h3
  · have hd : trn δ '' disc = disc := by
      show trn δ '' (pt '' D) = pt '' D
      rw [image_image]
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩; exact ⟨cis δ * z, N36_2Fin.Rad.turn_mem _ hz, rfl⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨cis (-δ) * z, N36_2Fin.Rad.turn_mem _ hz, by show pt (cis δ * (cis (-δ) * z)) = pt z; rw [← mul_assoc, N36_2Fin.Rad.cis_mul_neg, one_mul]⟩
    have h8 := h4 C hC
    have h9 : IsComp (trn δ '' (disc \ coverDisk u '' Z.rim)) (trn δ '' (coverDisk u '' C.U)) := N60_1Fin.isComp_homeo (trnH δ) h8
    rw [image_sdiff (show Function.Injective (trn δ) from (trnH δ).injective), hd] at h9
    rw [e, image_comp, image_comp]
    exact h9

/-- **The shape turns with the path.** -/
theorem shape_turn {K : ℝ} {w w' : Word} {g g' : HField} {Z : BankPair} (h : cis (2 * u'.arg) = cis δ * cis (2 * u.arg))
    (hA : radialPath K w' u' g' = (radialPath K w u g).map (trn δ)) (hZ : properShape K w u g Z) : properShape K w' u' g' Z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hZ
  have e : fullLift K w' u' g' = fullLift K w u g := by
    show coverTrace u' (radialPath K w' u' g') = coverTrace u (radialPath K w u g)
    rw [hA, trace_turn h]
  show Curve.liftsFrom (fullLift K w' u' g') u' (radialPath K w' u' g') ∧ _
  rw [e, hA]
  exact ⟨lift_turn h h1, h2, h3, fun Y hY => h4 Y ((lift_iff h).1 hY), occ_turn h h5⟩

end IGBlueprint.Lib.N61_3Fin
