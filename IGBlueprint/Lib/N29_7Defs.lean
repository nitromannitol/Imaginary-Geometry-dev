import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData

/-! Definitions of the root check of node 29.7. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_7

/-- The slit domain between the two sheets. -/
def Slit (p : Seed) (u : ℝ) (a : Ray) :=
  (sheets p u a 0).slitRegion

/-- The finite cuts anchored at a rational time give a conditional Green split. -/
def Anchored {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (u : ℝ) (X : Ω → Ray) (h : Ω → PlaneField) : Prop :=
  ∀ s t : ℚ, s ≤ t →
    let e := fun x => Ray.atClock ⊤ (X x) (t : ℝ)
    let i := fun x => -((e x).index (s : ℝ))
    let Y := fun x => (e x).addIndex (i x)
    let F := fun x => shift (h x) (u*p.σ + (i x : ℝ)*p.r)
    ∃ M : Ω → PlaneField,
      GreenGiven P (readSigma P Y) F M (fun x => (e x).outside (t : ℝ)) ∧
      ∀ᵐ x ∂P, Represents (M x) ((e x).outside (t : ℝ)) ((Y x).mean p (t : ℝ))

/-- The part of a conic pair that the ground ray sees: one plane ray in the field. -/
structure OneRay {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω) (t : ℝ)
    (h : Ω → PlaneField) (g : Ω → Ray) : Prop where
  prob : IsProbabilityMeasure P
  law : HasLawOn P h (Background.plane p.r).law
  sample : RaySample (.plane p.r) p P 0 t h (fun x => g x)

theorem OneRay.of_conicPair {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hg : conicPair p P θ h γ) : OneRay p P (θ 0) h (fun x => γ x 0) :=
  ⟨hg.2.1, hg.2.2.1, hg.2.2.2.1 0⟩

/-- The mean `m` keeps its boundary values on every surviving arc. -/
def Survives (p : Seed) (u : ℝ) (a : Ray) (m : ℂ → ℝ) : Prop :=
  ∀ t : ℚ, let e := Ray.atClock ⊤ a (t : ℝ)
          let f := localCoord (e.inv (t : ℝ))
          ∀ ξ ∈ circle, (∀ᶠ z in 𝓝[D] ξ, f z ∈ Slit p u a) →
            Tendsto (fun z => m (f z) + u*p.σ - e.extMean p (t : ℝ) (f z))
              (𝓝[D] ξ) (𝓝 0)

/-- Logarithmic growth of `m` at positive clearance. -/
def Growth (S : Set ℂ) (m : ℂ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ z ∈ S, ‖z‖ ≤ (2:ℝ)^n →
    4 / (2:ℝ)^n < Metric.infDist z Sᶜ → |m z| ≤ C * (1 + n)

/-- The mean pulled back through a lens chart. -/
def Pulled (p : Seed) (v : ℝ) (l : Lens) (m : ℂ → ℝ) (z : ℂ) :=
  m (l.project z) + v*p.σ - (p.A+p.σ)*(l.liftMap z).im -
    p.b*(l.liftMap z).re - p.σ*l.argument z

/-- The deterministic facts about the slit domain used by the terminal step. -/
def RoomData (p : Seed) (u v : ℝ) (a : Ray) : Prop :=
  let b := sheets p u a
  IsOpen (Slit p u a) ∧ BijOn Complex.exp ((b 0).gapRegion (b 1)) (Slit p u a) ∧
  ∀ l : Lens, l.based p u a →
    IsComp (Slit p u a) l.physical ∧
    ∀ m : ℂ → ℝ, Harmonic (Slit p u a) m → Survives p u a m →
      ∀ x : ℝ, x ≠ 0 → Tendsto (Pulled p v l m) (𝓝[H] (x : ℂ))
        (𝓝 ((coneHeights p ((v-u)*p.σ)).value x))

end IGBlueprint.Lib.N29_7
