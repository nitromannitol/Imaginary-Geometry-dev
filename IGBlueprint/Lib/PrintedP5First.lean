import IGBlueprint.Lib.PrintedP5Proper
import IGBlueprint.Lib.PrintedP5Plane

/-!
# IG IV, Theorem 1.7, last part: one line, stopped when it leaves a disk

The statement of the first piece: the law of the field given one flow line of the conic field
from a regular point, up to its first exit from a travel disk. In a proper domain the constant on
the line lies in `2πχℤ`; in the whole plane it lies in the closed group made by `2πχ` and `r`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- IG IV 1.7, last paragraph: one path of the conic field from a regular point,
stopped when it first leaves a travel disk about that point. -/
theorem printed_offStart_law (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (h₀ : 0 ∈ points b.U)
    (d : TravelDisk) (hd : d.allowed b.U) (hw : Complex.exp u ∈ points d.inside)
    (l : Sheet) (hl0 : l.z = 0) (hl : l.«over» d.collar) (hlu : l.log (Complex.exp u) = u)
    (μ : Measure ℝ)
    (hμ : (b.U = ⊤ → HaarPhases (period p.q) p.r μ) ∧ (b.U ≠ ⊤ → μ = Measure.dirac 0)) :
    let w := Complex.exp u
    let V := around d.inside w
    (∀ v' : ℝ, ∀ᵐ h ∂b.law, ∃ t > 0, (offGraph b p u v' h).front t = d.read p w v' l h) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U) (ζ : Ω → ℝ),
      IsProbabilityMeasure P → HasLawOn P h b.law → HasLawOn P ζ μ → IndepFun h ζ P →
      let Z := fun x => d.read p w (v + ζ x) l (h x)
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
              ∂ν (Z x) := by
  intro w V
  have hw' : w ∈ points b.U := by
    refine PrintedP5.collar_le hd ?_
    show w ∈ points d.collar
    rw [PrintedP5.points_collar]
    have h1 : w ∈ points d.inside := hw
    rw [TravelDisk.inside, Lib.N28_2Fin.points_ball] at h1
    exact Metric.ball_subset_ball (by have := hd.1; linarith) h1
  refine ⟨fun v' => ?_, fun P h ζ hP hh hζ hi => ?_⟩
  · have h29 := (n29_12 b p u v' hp hk hb h₀ hw').1
    filter_upwards [h29.2] with g hg
    exact hg.1.2.1 d hd hw l hl0 hl hlu
  · by_cases hU : b.U = ⊤
    · exact PrintedP5.offExit_plane b p u v hp hk hb d hd hw l hl0 hl hU μ (hμ.1 hU) P h ζ hh hζ hi
    · rw [hμ.2 hU] at hζ
      exact PrintedP5.offExit_proper b p u v hp hk hb d hd hw l hl0 hl hU P h ζ hh hζ

end IGBlueprint
