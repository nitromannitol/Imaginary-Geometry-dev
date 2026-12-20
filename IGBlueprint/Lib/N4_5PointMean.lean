import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N4_5ZE
import IGBlueprint.Lib.N7_1Heights

/-! The boundary heights of a pocket have a bounded harmonic extension. Consequently the point
mean on that pocket exists and is continuous. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open IGBlueprint

namespace IGBlueprint.Lib.N4_5PointMean

open IGBlueprint.Lib.N4_5J

private theorem isOpen_ray (s : Side) : IsOpen s.ray :=
  isOpen_lt continuous_const (continuous_const.mul continuous_id)

/-- The actual boundary heights are locally constant off the existing pocket jump set. -/
theorem piecewiseConstant_heights {p : Pocket} {c : Curve} (hp : p.ofChord c) (k : ℝ) (w : Word) :
    InteractingSLE.IsPiecewiseConstantBoundaryData (p.pocketHeights w k)
      (changes_finite hp w).toFinset := by
  intro y hy
  have hy' : y ∉ p.changes w := fun h => hy ((changes_finite hp w).mem_toFinset.2 h)
  have hy0 : y ≠ 0 := fun he => hy' (he ▸ mem_insert 0 _)
  by_cases hyR : y ∈ p.side.ray
  · have hyV : p.atReal y ∉ w.marks := fun h => hy' (Or.inr ⟨hyR, h⟩)
    have hc : ContinuousAt p.atReal y :=
      (N4_5ZE.continuousOn_hR hp y hyR).continuousAt ((isOpen_ray p.side).mem_nhds hyR)
    have hh : ∀ᶠ x in 𝓝 (p.atReal y), w.heights k x = w.heights k (p.atReal y) := by
      apply N7_1H.stepsOf_valid k w
      change p.atReal y ∉ (N7_1H.marksF w : Set ℝ)
      rwa [N7_1H.coe_marksF]
    filter_upwards [(isOpen_ray p.side).mem_nhds hyR, hc.tendsto.eventually hh] with x hx he
    simpa only [Pocket.pocketHeights, ite_eq_left hx, ite_eq_left hyR] using he
  · have ho := (N4_5H.ray_cases p.side hy0).resolve_left hyR
    filter_upwards [(isOpen_ray p.side.opp).mem_nhds ho] with x hx
    have hxr : x ∉ p.side.ray := by
      intro h
      change 0 < p.side.sign * x at h
      change 0 < p.side.opp.sign * x at hx
      rw [N4_5H.opp_sign, neg_mul] at hx
      linarith
    simp only [Pocket.pocketHeights, ite_eq_right hxr, ite_eq_right hyR]

/-- A point mean exists on each individual pocket. -/
theorem exists_pointMean {p : Pocket} {c : Curve} (hp : p.ofChord c) (k : ℝ) (w : Word) :
    ∃ m : ℂ → ℝ, PointMean k w p m := by
  obtain ⟨u, hu, -⟩ := InteractingSLE.PiecewiseConstant.existsUnique_isBoundedHarmonicExtension
    (piecewiseConstant_heights hp k w)
  have hc := pc_conformal hp
  let m := fun z => u ((pc p).1 z) + chi k * p.arg ((pc p).1 z)
  refine ⟨m, u, ?_, ?_⟩
  · simpa only [Set.Finite.coe_toFinset] using hu
  · intro z hz
    show u ((pc p).1 ((pc p).2.1 z)) + chi k * p.arg ((pc p).1 ((pc p).2.1 z)) = _
    rw [hc.2.2 z hz]

/-- A point mean is continuous in the pocket domain. -/
theorem continuousOn_pointMean {p : Pocket} {c : Curve} (hp : p.ofChord c)
    {k : ℝ} {w : Word} {m : ℂ → ℝ} (hm : PointMean k w p m) :
    ContinuousOn m (points p.dom) := by
  obtain ⟨u, hu, hmean⟩ := hm
  have hc := pc_conformal hp
  rw [← coe_pc_dom hp]
  have hu' : ContinuousOn u QuantumZipper.H := fun z hz =>
    (hu.1 z hz).1.continuousAt.continuousWithinAt
  have harg := (pocket_facts hp).2.2.2.2
  have hg : ContinuousOn (fun z => u z + chi k * p.arg z) QuantumZipper.H :=
    hu'.add (continuousOn_const.mul harg)
  refine (hg.comp hc.differentiableOn_fwd.continuousOn (fun _ hz => hc.fwd_mem hz)).congr ?_
  intro z hz
  have e := hmean _ (hc.fwd_mem hz)
  change m ((pc p).2.1 ((pc p).1 z)) = _ at e
  rw [hc.inv_fwd hz] at e
  exact e

end IGBlueprint.Lib.N4_5PointMean
