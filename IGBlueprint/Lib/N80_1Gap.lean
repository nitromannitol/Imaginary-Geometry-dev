import IGBlueprint.Lib.N20_1G
import IGBlueprint.Lib.N20_0Kernel

/-! # 80.1, separation: the gap of a one-force radial run

The radial run with one force point is built from the gap solution of its gap equation, and that solution spends
Lebesgue-null time at both ends of the circle. So for the run with word `reciprocal w v ρ` the driver and the force point
are apart at almost every capacity. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N80Gap

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw
open IGBlueprint.Lib.RadTransfer IGBlueprint.Lib.N20_1R

theorem noCollision (q ρ μ w v : ℝ) (hq : 0 < q) (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ),
      ∀ t : ℝ≥0, noCollisionTime (fun u => r.V 0 u + 2 * π - r.W u) t := by
  rw [IGBlueprint.Lib.N20_0.reciprocal_radial_eq_map q ρ μ w v hρ hx]
  set x := v + 2 * π - w with hxdef
  let e : Radial ≃ᵐ Radial :=
    { toFun := Sh (-(2 * π))
      invFun := Sh (2 * π)
      left_inv := fun r => by
        have h := Sh_Sh (-(2 * π)) r
        rwa [neg_neg] at h
      right_inv := fun r => Sh_Sh (2 * π) r
      measurable_toFun := measurable_Sh _
      measurable_invFun := measurable_Sh _ }
  change ∀ᵐ r ∂(OneRadial q ρ μ w x).map e, _
  rw [e.measurableEmbedding.ae_map_iff]
  unfold OneRadial
  obtain ⟨P, hP, hB, hP0⟩ := exists_wiener
  refine ae_radial_of_ae hq hρ hx hB hP0
    (p := fun r => ∀ t : ℝ≥0, noCollisionTime (fun u => (e r).V 0 u + 2 * π - (e r).W u) t) ?_
  filter_upwards [ae_fin_eq (q := q) (μ := μ) hB measurable_canonBM0 continuous_canonBM0 hρ hx]
    with f ⟨hfin, heq⟩
  intro t
  have hgood := goodGap_gapPath continuous_canonBM0 hρ hfin heq
  have hr : radProc q ρ μ w x canonBM0 f = build w x (gapPath q ρ μ x canonBM0 f) := by
    unfold radProc; rw [if_pos hfin]
  have h : (fun u => (e (radProc q ρ μ w x canonBM0 f)).V 0 u + 2 * π - (e (radProc q ρ μ w x canonBM0 f)).W u)
      = gapPath q ρ μ x canonBM0 f := by
    funext u
    rw [hr]
    change (w + x + cotInt (gapPath q ρ μ x canonBM0 f) u + -(2 * π)) + 2 * π -
      (w + x + cotInt (gapPath q ρ μ x canonBM0 f) u - gapPath q ρ μ x canonBM0 f u) = _
    ring
  rw [h]
  exact hgood.2.2.1 t

/-- At almost every capacity the driver and the force point of the run are apart. -/
theorem ae_apart (q ρ μ w v : ℝ) (hq : 0 < q) (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ),
      ∀ t : ℝ≥0, ∀ᵐ u ∂volume.restrict (Icc 0 (t : ℝ)),
        r.V 0 u.toNNReal + 2 * π - r.W u.toNNReal ∈ Ioo 0 (2 * π) :=
  (noCollision q ρ μ w v hq hρ hx).mono fun _ h t => (h t).1

end IGBlueprint.Lib.N80Gap

#print axioms IGBlueprint.Lib.N80Gap.ae_apart
