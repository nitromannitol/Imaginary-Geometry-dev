import IGBlueprint.Lib.N40_2RepStep
import IGBlueprint.Lib.N22_1FinLocalB
import IGBlueprint.Lib.N25_1FinLocN

/-!
# Node 40.2, repaired form: open parts which stand alone

Only statements. Nothing here is proved, and no file of the proof rests on this one.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric LQGMetric.MarkovZB
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib

/-- The origin ray is measurable in the field and aligned with it. -/
def OriginPart : Prop := ∀ (K : ℝ) (p : Seed) (θ : ℝ), p.sector K → θ ∈ strictAngles →
  AEMeasurable (fun h : WPField p.r => originRay p θ h.rep) (wpField p.r) ∧
  ∀ᵐ h ∂wpField p.r, (originRay p θ h.rep).aligned p (shift h.rep (θ * p.σ))

/-- The state of the origin ray at the time `-n`. -/
def startS (p : Seed) (θ : ℝ) (n : ℕ) (h : WPField p.r) : St :=
  let e := originRay p θ h.rep
  ((e.absolute (-n)).U, (e.absolute (-n)).X, -n, [], e.lifted p.ρ (-n))

/-- The field in the disk at the time `-n`. -/
def startB (p : Seed) (θ : ℝ) (n : ℕ) (h : WPField p.r) : DiskField :=
  (originRay p θ h.rep).inDisk p (-n) (shift h.rep (θ * p.σ))

/-- The start avoids every null set, and the choice `F` reads the origin ray after the time `-n`. -/
def StartPart : Prop := ∀ (K : ℝ) (p : Seed) (θ : ℝ) (F : CircleWord → DiskField → Radial) (n : ℕ),
  p.sector K → θ ∈ strictAngles → Choice p F →
  (∀ N, Nul p [(p.ρ, 1)] 0 N → ∀ᵐ h ∂wpField p.r, (startS p θ n h, startB p θ n h) ∉ N) ∧
  ∀ᵐ h ∂wpField p.r,
    let e := originRay p θ h.rep
    let d := F (startS p θ n h).2.2.2.2 (startB p θ n h)
    Held [(p.ρ, 1)] 0 (startS p θ n h) e ∧ crd (glued 0 e (-n) d) = crd e ∧
      ∀ t : ℝ≥0, d.atCut (e.lifted p.ρ (-n)) t = e.lifted p.ρ (-n + t)

/-- What does not change under slides far from `K` is read from the field in `O`. -/
def SlidePart : Prop := ∀ (r : ℝ) (β : Type) [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  (K : Set ℂ) (O : Window) (Φ : WPField r → β), 0 < r → IsCompact K → (interior K).Nonempty → K ⊆ points O →
  AEMeasurable Φ (wpField r) →
  (∀ f : zsSub (Kᶜ : Set ℂ), ∀ᵐ x ∂wpField r, Φ (N22_1Fin.slide (regular ⊤ f.1) x) = Φ x) →
  Recovers (wpField r) (fun x => x.part O) Φ

/-- The germ statement follows from the locality of each path. -/
def GermPart : Prop := ∀ (K : ℝ) (p : Seed) (C : Set StrictPlan), p.sector K → C.Countable → (∀ u ∈ C, u.valid) →
  (∀ u ∈ C, AEMeasurable (fun h : WPField p.r => (run u p h.rep).e) (wpField p.r) ∧
    (∀ᵐ h ∂wpField p.r, (run u p h.rep).proper p u.first) ∧
    ∀ (O : Window) (W : ℕ → Window) (N : WPField p.r → ℤ), (0:ℂ) ∈ points O → N25_1Fin.Wins O 0 W →
      (∀ x : WPField p.r, (Background.plane p.r).gauge.localize O x.rep =
        shift (restrictField O x.rep) (N x * p.r)) →
      N25_1Fin.RayLoc (Background.plane p.r) (wpField p.r) ModField.rep ⊤ (fun h => (run u p h.rep).e.sequence) N O W) →
  strictGerm p C

end IGBlueprint.Lib.N40_2Rep
