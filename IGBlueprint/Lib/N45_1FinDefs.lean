import IGBlueprint.LogDriving
import IGBlueprint.Lib.N34_5FinChDefs

/-! # Node 45.1: the steps

The proof does not use node 34.5 itself, only three analytic parts of its proof (`N34_5FinChDefs`): `RadStep` (the logarithm of
the conformal radius is a clock), `DiamStep` (a connected set with a small image is small) and `DriveStep` (local growth gives the
driving function). The closed steps are listed below, and `frozen_of` puts them together. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N45_1Fin
open IGBlueprint InwardLift
open IGBlueprint.Lib.N34_5Fin (RadStep DiamStep DriveStep)

/-- **Local growth** of the regions along a dense family of levels `s i`: over a short time the part of the unit disk which is
removed is near the circle point `W i`, which the chart takes to the path. This is the hypothesis of `N34_5Fin.DriveStep`. -/
structure Growth (d : InwardLift) (ι : Type) (s : ι → ℝ) (W : ι → ℂ) : Prop where
  dense : DenseRange s
  norm : ∀ i, ‖W i‖ = 1
  tip : ∀ i, d.f (s i) (pt (W i)) = pt (d.X (d.phys (s i)))
  near : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ i j, s i < s j → |s i - a| < δ → |s j - a| < δ →
    ∀ z ∈ D, localCoord (d.f (s i)) z ∉ points (win (d.regionAt (s j))) → ‖z - W i‖ < ε

/-- Everything in `drives` except the choice of the lift. -/
structure Pre (d : InwardLift) (w : ℝ → ℝ) : Prop where
  cont : Continuous w
  tip : ∀ s, d.f s (cpt (w s)) = pt (d.X (d.phys s))
  flow : ∀ (s : ℝ) (t : ℝ≥0), let W := fun r : ℝ≥0 => w (s + r)
    diskGenerated W t ∧ (∀ z ∈ closure D, d.f (s + t) (pt z) = d.f s (pt (radialInv W t z))) ∧
      ContinuousOn (radialTip W) (Icc 0 t)

/-- The log conformal radius is a clock, with charts continuous up to the circle. -/
def ClockStep : Prop := RadStep → ∀ d : InwardLift, d.valid → d.clock

/-- The times with a near future give local growth. -/
def GrowthStep : Prop := DiamStep → ∀ d : InwardLift, d.valid → d.clock → ∃ (ι : Type) (s : ι → ℝ) (W : ι → ℂ), Growth d ι s W

/-- The driver of the charts sits at the tip at every time, and the restarted tips are continuous. -/
def TipStep : Prop := DiamStep → ∀ (d : InwardLift) (w : ℝ → ℝ), d.valid → d.clock → Continuous w →
  (∀ a a', a < a' → ∀ z ∈ D,
    localCoord (d.f a') z = localCoord (d.f a) (radialInv (fun t => w (a + t)) (a' - a).toNNReal z)) →
  Dense {s | d.f s (cpt (w s)) = pt (d.X (d.phys s))} → Pre d w

/-- One turn index makes the driver agree with the logarithm of the path. -/
def LiftStep : Prop := ∀ (d : InwardLift) (w : ℝ → ℝ), d.valid → d.clock → Pre d w →
  ∃ k : ℤ, d.drives fun s => w s + fullTurn * k

/-- The driver is read from the past. -/
def PastStep : Prop := ∀ (d b : InwardLift) (w u : ℝ → ℝ), d.valid → b.valid → d.drives w → b.drives u →
  ∀ s, EqOn d.liftAt b.liftAt (Iic s) → EqOn w u (Iic s)

/-- The separator of an open end is the access to infinity. -/
def OpenStep : Prop := ∀ (d : InwardLift) (w : ℝ → ℝ), d.valid → d.drives w → d.openEnd → ∃ v, d.separator w v

/-- The tested cuts of a bounded tail extend to a separator. -/
def BoundStep : Prop := ∀ (d : InwardLift) (w : ℝ → ℝ), d.valid → d.drives w → d.boundedCase w →
  ∃ v, d.separator w v

/-- A separator is read from the past. -/
def SepPastStep : Prop := ∀ (d b : InwardLift) (w u : ℝ → ℝ), d.valid → b.valid → d.drives w → b.drives u →
  ∀ s, EqOn d.liftAt b.liftAt (Iic s) → ∀ v t, d.separator w v → b.separator u t → EqOn v t (Iic s)

/-- **Assembly**: the steps give node 45.1 exactly as it is typed. -/
theorem frozen_of (hR : RadStep) (hD : DiamStep) (hV : DriveStep) (hC : ClockStep) (hG : GrowthStep) (hT : TipStep) (hA : LiftStep)
    (hP : PastStep) (hO : OpenStep) (hB : BoundStep) (hS : SepPastStep) (d : InwardLift) (hd : d.valid) :
    d.clock ∧ (∃! w, d.drives w) ∧
      ∀ w, d.drives w → d.readFromPast w ∧
        (d.openEnd ∨ d.boundedCase w → ∃! v, d.separator w v) := by
  have hc := hC hR d hd
  obtain ⟨ι, σ, W, h⟩ := hG hD d hd hc
  have hm : StrictMono d.phys := fun a b hab => by
    have h1 : ∀ s, d.time (d.phys s) = s := Function.rightInverse_invFun hc.2.2.1
    exact hc.1.lt_iff_lt.1 (by rwa [h1, h1])
  obtain ⟨w, hw, -, h1, h2⟩ := hV (fun s => win (d.regionAt s)) d.f σ W h.dense
    (fun a a' haa => interior_mono (by
      rcases haa.eq_or_lt with rfl | h'
      · exact subset_rfl
      · exact (hd.2.2.2.2.2.1 _ _ (hm h')).1)) (fun a => (hc.2.2.2 a).1) h.norm h.near
  obtain ⟨k, hk⟩ := hA d w hd hc (hT hD d w hd hc hw h2 (h.dense.mono (by
    rintro _ ⟨i, rfl⟩
    show d.f (σ i) (pt (cis (w (σ i)))) = _
    rw [h1 i]; exact h.tip i)))
  refine ⟨hc, ⟨_, hk, fun u hu => funext fun s => hP d d u _ hd hd hu hk s (fun _ _ => rfl) (mem_Iic.2 le_rfl)⟩,
    fun w hw => ⟨fun b u hb hu s hs => ⟨hP d b w u hd hb hw hu s hs, hS d b w u hd hb hw hu s hs⟩, fun h => ?_⟩⟩
  obtain ⟨v, hv⟩ : ∃ v, d.separator w v := h.elim (hO d w hd hw) (hB d w hd hw)
  exact ⟨v, hv, fun t ht => funext fun s => hS d d w w hd hd hw hw s (fun _ _ => rfl) t v ht hv (mem_Iic.2 le_rfl)⟩

end IGBlueprint.Lib.N45_1Fin
