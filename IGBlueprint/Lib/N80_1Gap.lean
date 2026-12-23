import IGBlueprint.Lib.N20_1Z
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

/-- The gap at the time `u`, read along dyadic times: measurable in the time and the run together. -/
noncomputable def gapAt (u : ℝ) (r : Radial) : ℝ :=
  liminf (fun n : ℕ => r.V 0 (⌈u * 2 ^ n⌉₊ / 2 ^ n) + 2 * π - r.W (⌈u * 2 ^ n⌉₊ / 2 ^ n)) atTop

theorem measurable_gapAt : Measurable (fun z : ℝ × Radial => gapAt z.1 z.2) := by
  have hW : Measurable fun r : Radial => r.W := IGBlueprint.Lib.N20_1T.measurable_W
  have hV : Measurable fun r : Radial => r.V := IGBlueprint.Lib.N20_1Z.measurable_V
  refine Measurable.liminf fun n => ?_
  have hg : Measurable (fun a : ℕ × Radial =>
      a.2.V 0 ((a.1 : ℝ≥0) / 2 ^ n) + 2 * π - a.2.W ((a.1 : ℝ≥0) / 2 ^ n)) := by
    refine measurable_from_prod_countable_right fun k => ?_
    have h1 : Measurable fun r : Radial => r.V 0 ((k : ℝ≥0) / 2 ^ n) :=
      (measurable_pi_apply ((k : ℝ≥0) / 2 ^ n)).comp ((measurable_pi_apply (0 : ℕ)).comp hV)
    have h2 : Measurable fun r : Radial => r.W ((k : ℝ≥0) / 2 ^ n) :=
      (measurable_pi_apply ((k : ℝ≥0) / 2 ^ n)).comp hW
    exact (h1.add_const (2 * π)).sub h2
  exact hg.comp ((Nat.measurable_ceil.comp (measurable_fst.mul_const _)).prodMk measurable_snd)

theorem gapAt_eq {r : Radial} (hc : Continuous fun t => r.V 0 t + 2 * π - r.W t) (u : ℝ≥0) :
    gapAt u r = r.V 0 u + 2 * π - r.W u := by
  refine Tendsto.liminf_eq ((hc.tendsto u).comp ?_)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h0 : (0 : ℝ) ≤ (u : ℝ) * 2 ^ n := mul_nonneg u.2 h2.le
  have h1 : (u : ℝ) ≤ ⌈(u : ℝ) * 2 ^ n⌉₊ / 2 ^ n := (le_div_iff₀ h2).2 (Nat.le_ceil _)
  have h3 : (⌈(u : ℝ) * 2 ^ n⌉₊ : ℝ) / 2 ^ n ≤ u + (1 / 2) ^ n := by
    rw [div_le_iff₀ h2, add_mul, ← mul_pow]
    norm_num
    exact (Nat.ceil_lt_add_one h0).le
  rw [NNReal.dist_eq]
  push_cast
  rw [abs_of_nonneg (sub_nonneg.2 h1)]
  linarith

/-- The capacities with the gap inside `(0, 2π)` have full measure, and at each of them the tip is inside the disk and
new. -/
theorem ae_gap_tip (q ρ μ w v : ℝ) (hq : flowing q) (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ),
      (∀ᵐ u ∂volume, (0 : ℝ) < u → gapAt u r ∈ Ioo 0 (2 * π)) ∧
      ∀ u : ℝ≥0, 0 < u → gapAt u r ∈ Ioo 0 (2 * π) → ‖r.tip u‖ < 1 ∧ ∀ s < u, r.tip u ≠ r.tip s := by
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
  have hgap : ∀ t, (e r).V 0 t + 2 * π - (e r).W t = r.oneGap t := fun t => by
    change (r.V 0 t + -(2 * π)) + 2 * π - r.W t = r.V 0 t - r.W t
    ring
  have hc : Continuous fun t => (e r).V 0 t + 2 * π - (e r).W t := by
    simp only [hgap]
    exact hr.force.cont
  have hG : ∀ u : ℝ≥0, gapAt u (e r) = r.oneGap u := fun u => (gapAt_eq hc u).trans (hgap u)
  have hall : ∀ᵐ u ∂volume, (0 : ℝ) < u → r.oneGap u.toNNReal ∈ Ioo 0 (2 * π) := by
    have h : ∀ n : ℕ, ∀ᵐ u ∂volume, u ∈ Icc (0 : ℝ) n → r.oneGap u.toNNReal ∈ Ioo 0 (2 * π) := by
      intro n
      have h1 := (hr.force.coll (n : ℝ≥0)).1
      rw [NNReal.coe_natCast] at h1
      exact (ae_restrict_iff' measurableSet_Icc).1 h1
    filter_upwards [ae_all_iff.2 h] with u hu h0
    obtain ⟨n, hn⟩ := exists_nat_ge u
    exact hu n ⟨h0.le, hn⟩
  refine ⟨?_, fun u h0 hu => ?_⟩
  · filter_upwards [hall] with u hu h0
    have h := hG u.toNNReal
    rw [Real.coe_toNNReal u h0.le] at h
    rw [h]
    exact hu h0
  · rw [hG] at hu
    exact ⟨tip_inside hr.force hr.side hr.all h0 hu, fun s hs => tip_new hr.force hr.side hr.all hs hu⟩

end IGBlueprint.Lib.N80Gap

#print axioms IGBlueprint.Lib.N80Gap.ae_apart
#print axioms IGBlueprint.Lib.N80Gap.ae_tip_free
#print axioms IGBlueprint.Lib.N80Gap.ae_gap_tip
#print axioms IGBlueprint.Lib.N80Gap.measurable_gapAt
