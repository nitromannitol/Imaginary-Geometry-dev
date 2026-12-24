import IGBlueprint.S29Off
import IGBlueprint.S27Common
import IGBlueprint.Lib.PrintedP5LineDefs
import IGBlueprint.Lib.PrintedP8dHeights
import IGBlueprint.Lib.PrintedP8dZeroSplit

/-!
# IG IV, Theorem 1.7 for `h_{αβ}`: the two-line laws, the line from `0` stopped at a stopping time

Three pieces for the two laws `conic_law_off_stopped` and `conic_law_zero_stopped`.

* `offGraph_joint`: one jointly measurable version of the lines from `exp u`, in the field and the height.
  These are the first two conjuncts of both laws.
* `zero_stopped_split`: the line from `0` stopped at a stopping time of its own is a local set; the field
  splits into a mean, a function of the stopped line, and a field with zero boundary values off it; the mean
  has the outer boundary values.
* `zero_stopped_values`: that mean has the flow line values on every simple arc of the stopped line.

The last two are for a **proper domain** (`b.U ≠ ⊤`) and for `θ` in the conical range `[0, r/χ)`. The plane
and the other angles are separate pieces. In a proper domain the constant on the line from `0` is `0`, so no
integer is averaged over.

What is known of the line from `0` at the time `s` is its front and the logarithm of its tip, as in
`conic_law_zero_stopped`. The logarithm carries the choice of the sheet, which is not a function of the front.

**Changes of statements** (24 December 2026). `offGraph_joint`: in a proper domain the conclusion at the height
`v'` is asked only for `v' = v`, where `v` is chosen before `F`; in the plane it stays for every `v'`. Reason:
`offGraph` is chosen by a selection which is Borel only up to a null set of one law, and in a proper domain the
laws of the field and of the field plus a nonzero constant are mutually singular, so one map for all heights
needs a further construction. Nothing of the printed theorem is lost: both laws use the height `v + ζ`, and
`ζ = 0` in a proper domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

/-- A line from `0`, read in logarithmic coordinates. -/
def zeroLine (U : Window) (γ : Ray) : OffRay := ⟨Ray.logPath (around U 0) γ⟩

namespace P8d

/-- **One measurable version in the field and the height.** The line from `exp u` with the height `v'` is a
measurable function of the pair (field, height), and this function at `v'` is the line of the field: in the
plane for every `v'`, in a proper domain for the height `v` chosen before the map. -/
theorem offGraph_joint (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (h₀ : 0 ∈ points b.U) (hu : Complex.exp u ∈ points b.U) :
    ∃ F : Fld b.U × ℝ → OffRay, Measurable F ∧
      ∀ v' : ℝ, (b.U = ⊤ ∨ v' = v) → OffGraph b p u v' (fun h => F (h, v')) :=
  heights b p u v hp hk hb h₀ hu

/-- **The stopped line from `0` is a local set.** `H` is the stopped line with the logarithm of its tip,
`K` the set of its points and `A` the rest of the domain. The range `θ ∈ [0, r/χ)` is that of the printed
theorem; it is not used in a proper domain. -/
theorem zero_stopped_split (b : Background) (p : Seed) (θ : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (hU : b.U ≠ ⊤)
    (h₀ : 0 ∈ points b.U) (hθ : θ ∈ Ico 0 (p.r / p.σ))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld b.U) (γ : Ω → Ray)
    (hl : HasLawOn P h b.law) (hr : RaySample b p P 0 θ h γ)
    (τ : Ω → ℝ)
    (hτ : RecordStop P
      (fun x s => (Ray.front b.U 0 (γ x) s, Ray.logPath (around b.U 0) (γ x) s)) τ)
    (hlive : ∀ᵐ x ∂P, Ray.live (around b.U 0) (γ x) (τ x)) :
    let H := fun x => (Ray.front b.U 0 (γ x) (τ x), Ray.logPath (around b.U 0) (γ x) (τ x))
    let K := fun x => (H x).1.finiteTrace
    let A := fun x => win (points b.U \ K x)
    AEMeasurable H P ∧
    (∀ᵐ x ∂P, IsCompact (K x) ∧ IsConnected (K x) ∧ (K x).Nontrivial ∧ 0 ∈ K x ∧
      K x ⊆ points b.U ∧ b.allowed (A x) ∧ b.wall (A x) = K x) ∧
    Containment b P h A ∧
    ∃ M : Curve × ℂ → Fld b.U, Measurable M ∧
      SplitMean b P (readSigma P H) h A (fun x => M (H x)) ∧
      ∀ᵐ x ∂P, offOuter b.U b.m (K x) (M (H x)) := by
  intro H K A
  obtain ⟨h1, h2, h3, M, h4, h5, h6, -⟩ := zero_split b p θ hp hk hb hU h₀ P h γ hl hr τ hτ hlive
  exact ⟨h1, h2, h3, M, h4, h5, h6⟩

/-- **The values on the arcs of the stopped line from `0`.** Any measurable mean of the splitting has the
flow line values on every simple arc run through before `τ`; the constant is `0` modulo the period. -/
theorem zero_stopped_values (b : Background) (p : Seed) (θ : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (hU : b.U ≠ ⊤)
    (h₀ : 0 ∈ points b.U) (hθ : θ ∈ Ico 0 (p.r / p.σ))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld b.U) (γ : Ω → Ray)
    (hl : HasLawOn P h b.law) (hr : RaySample b p P 0 θ h γ)
    (τ : Ω → ℝ)
    (hτ : RecordStop P
      (fun x s => (Ray.front b.U 0 (γ x) s, Ray.logPath (around b.U 0) (γ x) s)) τ)
    (hlive : ∀ᵐ x ∂P, Ray.live (around b.U 0) (γ x) (τ x)) :
    let H := fun x => (Ray.front b.U 0 (γ x) (τ x), Ray.logPath (around b.U 0) (γ x) (τ x))
    let K := fun x => (H x).1.finiteTrace
    let A := fun x => win (points b.U \ K x)
    ∀ M : Curve × ℂ → Fld b.U, Measurable M →
      SplitMean b P (readSigma P H) h A (fun x => M (H x)) →
      ∀ᵐ x ∂P, offLine p (zeroLine b.U (γ x))
        ({t | Ray.live (around b.U 0) (γ x) t} ∩ Iic (τ x)) (θ * p.σ) 0 (K x) (M (H x)) := by
  sorry

end P8d

end IGBlueprint.PrintedIV
