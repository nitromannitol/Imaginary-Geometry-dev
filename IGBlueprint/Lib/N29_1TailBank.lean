import IGBlueprint.Lib.N29_1Aligned
import IGBlueprint.Lib.N29_1Sampling
import IGBlueprint.Lib.N29_1Tail

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

private theorem ae_planeVersion_of_property {p : Seed} (hp : p.good)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F) {Q : PlaneRay → Prop}
    (hQ : ∀ᵐ e ∂p.rayLaw, Q e) : ∀ᵐ y ∂wpField p.r, Q (F y) := by
  have hE : ∀ᵐ x ∂entrance p, Q x.1 := by
    refine ae_of_ae_map (p := Q) measurable_fst.aemeasurable ?_
    rwa [N24_5.map_fst_entrance hp]
  rw [entrance_eq_map hp hF] at hE
  exact ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable hE

/-- A stationary two-angle sample cannot share a directed tail. On a common tail the whole paths
and normalized records agree. The two actual aligned samples then give incompatible bank means. -/
theorem ae_no_common_tail_of_angle_samples {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray} (hp : p.good)
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (hd : 0 < (θ 1 - θ 0) * p.σ) (hdr : (θ 1 - θ 0) * p.σ < p.r) :
    ∀ᵐ ω ∂P, ¬ N24_5.STail
      (F (reduceField p.r (moveField ⊤ 0 (θ 0 * p.σ) (h ω)))).path
      (F (reduceField p.r (moveField ⊤ 0 (θ 1 * p.σ) (h ω)))).path := by
  let d := (θ 1 - θ 0) * p.σ
  let H := fun ω => moveField ⊤ 0 (θ 0 * p.σ) (h ω)
  let Y := fun ω => reduceField p.r (H ω)
  obtain ⟨G, hG⟩ := N24_5.exists_F hp
  have hgood : ∀ᵐ e ∂p.rayLaw, e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) :=
    hG.mono fun _ he => ⟨he.1, he.2.2.2.1⟩
  have hpr := ae_planeVersion_of_property hp hF hG
  have hpr' : ∀ᵐ y ∂wpField p.r, N24_5.Pr G (F (y.raise d)) := by
    refine ae_of_ae_map (p := fun y : WPField p.r => N24_5.Pr G (F y))
      (measurable_modField_raise (N21_2.seed_r_pos hp) d).aemeasurable ?_
    rw [wpField_map_raise hp d]
    exact hpr
  have hpair := ae_normalized_pair_eq_of_common_tail hp hF hInv d hgood
  have hrec : ∀ᵐ y ∂wpField p.r, (F y).generated ∧
      (N24_5.STail (F y).path (F (y.raise d)).path → F y = F (y.raise d)) := by
    filter_upwards [hpr, hpr', hpair] with y h₀ h₁ heq
    refine ⟨h₀.1, fun ht => ?_⟩
    have hpath := (heq ht).1
    obtain ⟨hU, hη⟩ := N24_5.pathProp _ _ h₀.1 h₁.1 h₀.2.2.2.1 h₁.2.2.2.1
      h₀.2.2.1 h₁.2.2.1 hpath
    exact N24_5.eq_of_pr h₀ h₁ hU hη
  have hY : HasLawOn P Y (wpField p.r) := RaySample.hasLaw_reduced hp (hg.2.2.2.1 0)
  have hrec' : ∀ᵐ ω ∂P, (F (Y ω)).generated ∧
      (N24_5.STail (F (Y ω)).path (F ((Y ω).raise d)).path → F (Y ω) = F ((Y ω).raise d)) := by
    refine ae_of_ae_map (p := fun y : WPField p.r => (F y).generated ∧
      (N24_5.STail (F y).path (F (y.raise d)).path → F y = F (y.raise d))) hY.1 ?_
    rw [hY.2]
    exact hrec
  filter_upwards [hrec', ae_sample_from_planeVersion (hg.2.2.2.1 0) hF,
    ae_sample_from_planeVersion (hg.2.2.2.1 1) hF] with ω he ha hb
  obtain ⟨i, hi, -⟩ := ha
  obtain ⟨j, hj, -⟩ := hb
  have hred : reduceField p.r (moveField ⊤ 0 (θ 1 * p.σ) (h ω)) = (Y ω).raise d :=
    reduced_plane_angle_eq hp (h ω) (θ 0) (θ 1)
  have hshift : moveField ⊤ 0 (θ 1 * p.σ) (h ω) = shift (H ω) d := by
    dsimp only [H, d]
    rw [moveField_plane_zero, moveField_plane_zero, N25_2Pin.shift_shift]
    congr 1
    ring
  rw [hred, hshift] at hj
  rw [hred]
  intro ht
  rw [← he.2 ht] at hj
  exact no_aligned_height_between_of_reciprocal (N24_5Ray.atTip_of_generated he.1 0).1
    (N21_2.seed_r_pos hp) hd hdr hi hj

end IGBlueprint.Lib.N29_1
