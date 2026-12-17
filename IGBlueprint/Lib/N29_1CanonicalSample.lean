import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N29_1Sampling
import IGBlueprint.Lib.N24_5Ray

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- All angles of a plane sample use the same change of index when the unshifted field is
replaced by its canonical representative. The angle constant is added afterwards. -/
theorem ae_common_rep_alignment {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω}
    {p : Seed} {θ : ι → ℝ} {h : Ω → PlaneField} {γ : Ω → ι → Ray} (hp : p.good)
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F) :
    ∀ᵐ ω ∂P,
      let m := ⌊h ω (unitTest ⊤) / p.r⌋
      ∀ k : ι,
        let H := moveField ⊤ 0 (θ k * p.σ) (h ω)
        let E := F (reduceField p.r H)
        ∃ j : ℤ, (E.addIndex j).aligned p (shift (reduceField p.r (h ω)).rep (θ k * p.σ)) ∧
          γ ω k = (E.addIndex (j + m)).sequence := by
  have hgen : ∀ᵐ e ∂p.rayLaw, e.generated := (N24_5.planeLaw_rayLaw hp).2.1.mono (fun _ he => he.1)
  have hFg := ae_planeVersion_of_property hp hF hgen
  have hR := N21_2.seed_r_pos hp
  refine ae_all_iff.2 ?_
  intro k
  let H := fun ω => moveField ⊤ 0 (θ k * p.σ) (h ω)
  let Y := fun ω => reduceField p.r (H ω)
  have hY : HasLawOn P Y (wpField p.r) := RaySample.hasLaw_reduced hp (hg.2.2.2.1 k)
  have hG : ∀ᵐ ω ∂P, (F (Y ω)).generated := by
    refine ae_of_ae_map (p := fun y : WPField p.r => (F y).generated) hY.1 ?_
    rw [hY.2]
    exact hFg
  filter_upwards [hG, ae_sample_from_planeVersion (hg.2.2.2.1 k) hF] with ω hω ha
  obtain ⟨i, hi, hs⟩ := ha
  let m := ⌊h ω (unitTest ⊤) / p.r⌋
  let E := F (Y ω)
  have hchart : reciprocalDisk (E.trace 0) 0 (E.inv 0) := (N24_5Ray.atTip_of_generated hω 0).1
  have hshift : shift (H ω) ((-m : ℤ) * p.r) =
      shift (reduceField p.r (h ω)).rep (θ k * p.σ) := by
    rw [N21_2.rep_reduce hR, N21_2.canon]
    dsimp only [H]
    rw [moveField_plane_zero, N25_2Pin.shift_shift, N25_2Pin.shift_shift]
    change shift (h ω) (θ k * p.σ + ((-m : ℤ) : ℝ) * p.r) =
      shift (h ω) (((-m : ℤ) : ℝ) * p.r + θ k * p.σ)
    rw [add_comm (θ k * p.σ)]
  change ∃ j : ℤ, (E.addIndex j).aligned p (shift (reduceField p.r (h ω)).rep (θ k * p.σ)) ∧
    γ ω k = (E.addIndex (j + m)).sequence
  refine ⟨i - m, ?_, ?_⟩
  · rw [← hshift, sub_eq_add_neg]
    exact aligned_add_int hchart hi (-m)
  · rwa [sub_add_cancel]

end IGBlueprint.Lib.N29_1
