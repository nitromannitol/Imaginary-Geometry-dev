import IGBlueprint.Lib.N20_1G
import IGBlueprint.Lib.N20_0Kernel
import IGBlueprint.Lib.N28_2P4Dir

/-! # 80.1, separation and freshness: the one-force radial run

The radial run with one force point is built from the gap solution of its gap equation, and that solution spends
Lebesgue-null time at both ends of the circle. So for the run with word `reciprocal w v ρ` the driver and the force point
are apart at almost every capacity.

A tip on the circle is a collision of the driver with the force point (28.1), so at almost every capacity the tip is also
inside the disk, and it is not a point the curve has visited before. -/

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

/-! ## The tip at a typical capacity -/

open IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin RadSew

/-- With the driver and the force point apart at capacity `v`, the tip is inside the disk. -/
theorem tip_inside {W X : Angle} (hF : ForceEq W X) (hS : SideRule W X) (hA : AllGen W) {v : ℝ≥0} (hv : 0 < v)
    (hX : X v ∈ Ioo 0 (2 * π)) : ‖radialTip W v‖ < 1 := by
  have hle : ‖radialTip W v‖ ≤ 1 := by
    have h := RadSew.tip_mem_closure hA.cont (hA.gen0 v)
    rwa [show D = Metric.ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at h
  refine hle.lt_of_ne fun h => ?_
  rcases contact_collision hA hF hS hv (mem_sphere_zero_iff_norm.2 h) with h0 | h0
  · exact hX.1.ne' h0
  · exact hX.2.ne h0

/-- With the driver and the force point apart at capacity `v`, the tip is not an earlier point of the curve. -/
theorem tip_new {W X : Angle} (hF : ForceEq W X) (hS : SideRule W X) (hA : AllGen W) {s v : ℝ≥0} (hs : s < v)
    (hX : X v ∈ Ioo 0 (2 * π)) : radialTip W v ≠ radialTip W s := by
  intro he
  obtain ⟨r, hsr, hrv⟩ := exists_between hs
  have hadd : r + (v - r) = v := add_tsub_cancel_of_le hrv.le
  have hA' := allGen_shift hA r
  have hX' : shiftW X r (v - r) ∈ Ioo 0 (2 * π) := by
    change X (r + (v - r)) ∈ _
    rwa [hadd]
  have hin := tip_inside (IGBlueprint.Lib.N28_2P4.forceEq_shift hF r) (IGBlueprint.Lib.N28_2P4.sideRule_shift hS r)
    hA' (tsub_pos_of_lt hrv) hX'
  have hg := hA.gen0 r
  have htip : radialTip W v = radialInv W r (radialTip (shiftW W r) (v - r)) := by
    have h := radialTip_add hA.cont (s := r) (r := v - r) hg.1 (hA'.gen0 (v - r)).1
    rwa [hadd] at h
  have hmem : radialTip W v ∈ radialDomain W r := by
    rw [htip]
    exact hg.2.2.1.mapsTo (mem_ball_zero_iff.2 hin)
  exact N23_1Fin.traceSet_disjoint hg (Or.inr ⟨s, ⟨zero_le, hsr.le⟩, he.symm⟩) hmem

/-- At almost every capacity the tip of the run is inside the disk, away from the force point's collisions, and new. -/
theorem ae_tip_free (q ρ μ w v : ℝ) (hq : flowing q) (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ), ∀ᵐ u ∂volume, (0 : ℝ) < u →
      r.V 0 u.toNNReal + 2 * π - r.W u.toNNReal ∈ Ioo 0 (2 * π) ∧ ‖r.tip u.toNNReal‖ < 1 ∧
        ∀ s < u.toNNReal, r.tip u.toNNReal ≠ r.tip s := by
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
  filter_upwards [ae_radGood (μ := μ) (w := w) hq hρ hx] with r hr
  have hall : ∀ᵐ u ∂volume, (0 : ℝ) < u → r.oneGap u.toNNReal ∈ Ioo 0 (2 * π) := by
    have h : ∀ n : ℕ, ∀ᵐ u ∂volume, u ∈ Icc (0 : ℝ) n → r.oneGap u.toNNReal ∈ Ioo 0 (2 * π) := by
      intro n
      have h1 := (hr.force.coll (n : ℝ≥0)).1
      rw [NNReal.coe_natCast] at h1
      exact (ae_restrict_iff' measurableSet_Icc).1 h1
    filter_upwards [ae_all_iff.2 h] with u hu h0
    obtain ⟨n, hn⟩ := exists_nat_ge u
    exact hu n ⟨h0.le, hn⟩
  filter_upwards [hall] with u hu h0
  have hX := hu h0
  have hgap : (e r).V 0 u.toNNReal + 2 * π - (e r).W u.toNNReal = r.oneGap u.toNNReal := by
    change (r.V 0 u.toNNReal + -(2 * π)) + 2 * π - r.W u.toNNReal = r.V 0 u.toNNReal - r.W u.toNNReal
    ring
  refine ⟨hgap ▸ hX, ?_, fun s hs => ?_⟩
  · exact tip_inside hr.force hr.side hr.all (Real.toNNReal_pos.2 h0) hX
  · exact tip_new hr.force hr.side hr.all hs hX

end IGBlueprint.Lib.N80Gap

#print axioms IGBlueprint.Lib.N80Gap.ae_apart
#print axioms IGBlueprint.Lib.N80Gap.ae_tip_free
