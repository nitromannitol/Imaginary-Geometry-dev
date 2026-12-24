import IGBlueprint.Lib.PrintedP5Defs
import IGBlueprint.Lib.N25_6FinCollar
import IGBlueprint.Lib.N24_2FinPath
import IGBlueprint.Lib.N27_4_ArcClock
import IGBlueprint.Lib.N27_5FinKer

/-!
# IG IV 1.7: the conclusions for one stopped path

The statement shared by the proof in a proper domain and the proof in the whole plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical
open LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N22_1Fin

/-- The conclusions for the path `Z` read from the field `h`. -/
def OffExit (b : Background) (p : Seed) (w : ℂ) (v : ℝ) (d : TravelDisk) (l : Sheet)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U) (Z : Ω → Curve) : Prop :=
  let V := around d.inside w
  AEMeasurable Z P ∧
  ∃ (e : Curve → PlaneRay) (ν : Curve → Measure ℝ) (M : Curve × ℝ → Fld b.U),
    AEMeasurable (fun x => e (Z x)) P ∧ Measurable ν ∧ Measurable M ∧
    (∀ᵐ x ∂P, let E := e (Z x)
      E.stoppedAt V ∧ E.canonicalTo (E.exitTime V) ∧
      E.hasBanks (Seed.flow p.q 0 0) (E.exitTime V) ∧
      E.exitPath V = (Z x).map (translate (-w))) ∧
    (∀ᵐ x ∂P, IsProbabilityMeasure (ν (Z x)) ∧
      (b.U ≠ ⊤ → ∀ᵐ c ∂ν (Z x), ∃ n : ℤ, c = n * period p.q) ∧
      (b.U = ⊤ → ∀ᵐ c ∂ν (Z x), c ∈ closure {y | ∃ j k : ℤ, y = j * period p.q + k * p.r})) ∧
    (∀ᵐ x ∂P, let E := e (Z x)
      let t := E.exitTime V
      let K := (fun y => y + w) '' E.trace t
      ∀ᵐ c ∂ν (Z x),
        offGrounded b.m (offValues E p.q t w (l.insertion p) v c) K (points d.collar)
          (M (Z x, c))) ∧
    ∀ φ : Test b.U, (b.U = ⊤ → resonant p.r φ) →
      condExp (readSigma P Z) P (fun x => cis (h x φ)) =ᵐ[P]
        fun x => ∫ c, charGaussian (M (Z x, c) φ)
          (greenCov (points b.U \ (fun y => y + w) '' (e (Z x)).trace ((e (Z x)).exitTime V)) φ φ)
          ∂ν (Z x)

end IGBlueprint.PrintedP5
