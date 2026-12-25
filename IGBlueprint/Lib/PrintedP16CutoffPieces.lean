import IGBlueprint.Lib.PrintedP16CutoffStatements

/-!
# Components cut off by the path: all pieces

Statements only. `TheoremA`, `TheoremB` and `K1` to `K6` are the ones of the statements file.

First half: `K1`, `AtCutOf`, `RestDense`, `K2`, `K3`, `ArcLift`, `RestOff`, `K6`, `Follows`,
`Labels`, `ClosingEnd`, then `TheoremA`.
Second half: `K4`, `K5`, `Step7`, `Step8`, `Step9`, `Step10`, then `TheoremB`.

Order, without a circle: `K4` from `K2`; `K5` from `K3`, `K4`, `ArcLift`; `RestOff` from
`K5`; `K6` from `K3`, `K4`, `K5`, `RestOff`; `Labels` from `K3`, `Follows`; `TheoremA` from
`K3`, `K6`, `ArcLift`, `Labels`; `Step8` from `Step7`, `Labels`, `ArcLift`; `Step10` from `K5`,
`K6`, `ClosingEnd`, `Step8`, `Step9`; `TheoremB` from `Step8`, `Step10`. `AtCutOf` leads from the
hypotheses of the theorems to those of the pieces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.PrintedIV.Cutoff

/-! ## First half -/

/-- The situation at the cut, in the form the pieces need, at `S = e.loss (F 0)`. -/
def AtCutOf : Prop :=
  ∀ (e : PlaneRay) (s : ℝ) (V : Set ℂ) (F : ℂ → ℂ), e.geometricTo s → CutOff e s V →
    DiskMap F V → e.loss (F 0) ≤ s ∧ AtCut e F (e.loss (F 0))

/-- The path cannot stay on the circle, since its capacity grows. Used in `K3`. -/
def RestDense : Prop :=
  ∀ (e : PlaneRay) (S t : ℝ), e.geometricTo S → t < S →
    rest e t S ⊆ closure (rest e t S ∩ D)

/-- On an arc of good points `psi` extends injectively and turns in increasing order. -/
def ArcLift : Prop :=
  ∀ (e : PlaneRay) (F : ℂ → ℂ) (S t α β : ℝ), AtCut e F S → t < S → α ≤ β → β < α + fullTurn →
    (∀ u ∈ Icc α β, cis u ∈ good e F S t) →
    (∃ (N : Set ℂ) (G : ℂ → ℂ), IsOpen N ∧ cis '' Icc α β ⊆ N ∧ DifferentiableOn ℂ G N ∧
      InjOn G N ∧ EqOn G (psi e F t) (N ∩ D)) ∧
    ∃ x : ℝ → ℝ, ContinuousOn x (Icc α β) ∧ StrictMonoOn x (Icc α β) ∧ x β < x α + fullTurn ∧
      ∀ u ∈ Icc α β, BdryValue (psi e F t) u (cis (x u)) ∧ cis (x u) ≠ cis (-e.U t)

/-- The rest of the path stays away from good points, on the circle too. -/
def RestOff : Prop :=
  ∀ (e : PlaneRay) (F : ℂ → ℂ) (S t₀ : ℝ), AtCut e F S → t₀ < S →
    ∀ Z ∈ D ∪ good e F S t₀, ∃ N ∈ 𝓝 Z, ∀ᶠ t in 𝓝[<] S, Disjoint (norm e F t '' rest e t S) N

/-- A good point follows the boundary equation; `x`, `y` are its angles from the tip. -/
def Follows : Prop :=
  ∀ (e : PlaneRay) (F : ℂ → ℂ) (S t t' u : ℝ), AtCut e F S → t < t' → t' < S →
    cis u ∈ good e F S t → ∃ x y, e.oldPoint t t' x y ∧
      BdryValue (psi e F t) u (cis (x - e.U t)) ∧ BdryValue (psi e F t') u (cis (y - e.U t'))

/-- The boundary point `cis u` is seen at time `t` at an angle in `I`. -/
def SeenIn (e : PlaneRay) (F : ℂ → ℂ) (t u : ℝ) (I : Set ℝ) : Prop :=
  ∃ x ∈ I, BdryValue (psi e F t) u (cis x)

def SeenAtMark (e : PlaneRay) (F : ℂ → ℂ) (t u : ℝ) : Prop :=
  BdryValue (psi e F t) u (cis (-e.U t - e.X t))

/-- Left stays left, right stays right, the mark stays the mark. -/
def Labels : Prop :=
  ∀ (e : PlaneRay) (F : ℂ → ℂ) (S t t' u : ℝ), AtCut e F S → e.coherentTo S → t < t' → t' < S →
    cis u ∈ good e F S t →
    (SeenIn e F t u (leftArc e t) → SeenIn e F t' u (leftArc e t')) ∧
    (SeenIn e F t u (rightArc e t) → SeenIn e F t' u (rightArc e t')) ∧
    (SeenAtMark e F t u → SeenAtMark e F t' u)

/-- The end `cis uP` of `Sides` is the point to which the rest of the path shrinks in `K6`. -/
def ClosingEnd : Prop :=
  ∀ (e : PlaneRay) (F : ℂ → ℂ) (S uP m uQ : ℝ), AtCut e F S → Sides e F S uP m →
    (∀ Z ∈ circle, Z ≠ cis uQ → ∃ t < S, Z ∈ good e F S t) → cis uP = cis uQ

/-! ## Second half -/

/-- The corrected mean at time `t` before the cut, in the disk. -/
def Ht (p : Seed) (e : PlaneRay) (F LF LD : ℂ → ℂ) (t : ℝ) : ℂ → ℝ :=
  corrected p F LF LD (e.extMean p t)

/-- Branches of the logarithms of `psi` and of its derivative which are continuous in time
and space up to the good points; the constant does not depend on the time. -/
def Step7 : Prop :=
  ∀ (p : Seed) (e : PlaneRay) (F LF LD : ℂ → ℂ) (S t₀ : ℝ), p.good → AtCut e F S →
    Branches F LF LD → t₀ < S → ∃ (P Q : ℝ → ℂ → ℂ) (k : ℝ), period p k ∧
      ContinuousOn (Function.uncurry P) (Ico t₀ S ×ˢ (D ∪ good e F S t₀)) ∧
      ContinuousOn (Function.uncurry Q) (Ico t₀ S ×ˢ (D ∪ good e F S t₀)) ∧
      ∀ t ∈ Ico t₀ S, ∀ x ∈ D,
        Complex.exp (P t x) = psi e F t x ∧ Complex.exp (Q t x) = deriv (psi e F t) x ∧
        Ht p e F LF LD t x = (e.lifted p.ρ t).harmonic p.q p.C (psi e F t x) +
          p.a * (P t x).im - p.σ * (Q t x).im + p.b * (P t x).re + k

/-- The values on the circle, on an arc of one label and on an arc through the mark. The
constant is the same for all times from `t₀` on. -/
def Step8 : Prop :=
  ∀ (p : Seed) (e : PlaneRay) (F LF LD : ℂ → ℂ) (S t₀ α β : ℝ), p.good → AtCut e F S →
    e.coherentTo S → Branches F LF LD → t₀ < S → α ≤ β → β < α + fullTurn →
    (∀ u ∈ Icc α β, cis u ∈ good e F S t₀) →
    ((∀ u ∈ Icc α β, SeenIn e F t₀ u (leftArc e t₀)) → ∃ c, period p c ∧
      ∀ t ∈ Ico t₀ S, ∀ u ∈ Icc α β, BdryValue (Ht p e F LF LD t) u (leftData p u + c)) ∧
    ((∀ u ∈ Icc α β, SeenIn e F t₀ u (rightArc e t₀)) → ∃ c, period p c ∧
      ∀ t ∈ Ico t₀ S, ∀ u ∈ Icc α β,
        BdryValue (Ht p e F LF LD t) u (rightData p u - p.r + c)) ∧
    ∀ m ∈ Ioo α β, SeenAtMark e F t₀ m → ∃ c, period p c ∧ ∀ t ∈ Ico t₀ S,
      (∀ u ∈ Ico α m, BdryValue (Ht p e F LF LD t) u (rightData p u - p.r + c)) ∧
      ∀ u ∈ Ioc m β, BdryValue (Ht p e F LF LD t) u (leftData p u + c)

/-- The explicit form of the corrected mean, read through the normalized map. -/
def Step9 : Prop :=
  ∀ (p : Seed) (e : PlaneRay) (F LF LD : ℂ → ℂ) (S t : ℝ), p.good → AtCut e F S →
    Branches F LF LD → t < S →
    let y := norm e F t 0
    let tip := norm e F t (cis (-e.U t))
    let mark := norm e F t (cis (-e.U t - e.X t))
    ∃ (P Q : ℂ → ℂ) (k : ℝ), DifferentiableOn ℂ P D ∧ DifferentiableOn ℂ Q D ∧ ∀ x ∈ D,
      Complex.exp (P x) = (hmap e F t x - y) * (1 - conj y * hmap e F t x) ∧
      Complex.exp (Q x) = deriv (hmap e F t) x ∧
      Ht p e F LF LD t x = k - 2 / Real.sqrt p.q * (1 - hmap e F t x / tip).arg -
        p.ρ / Real.sqrt p.q * (1 - hmap e F t x / mark).arg + p.a * (P x).im - p.σ * (Q x).im +
        p.b * Real.log ‖psi e F t x‖

/-- The convergence, uniform up to the circle away from the closing end and the mark, and
the explicit limit. `hasBanks` is not assumed. -/
def Step10 : Prop :=
  ∀ (p : Seed) (e : PlaneRay) (s : ℝ) (V : Set ℂ) (F LF LD : ℂ → ℂ) (uP m : ℝ), p.good →
    e.admissibleTo s → CutOff e s V → DiskMap F V → Branches F LF LD →
    Sides e F (e.loss (F 0)) uP m →
    (∀ J, IsCompact J → J ⊆ closure D \ {cis uP, cis m} →
      TendstoUniformlyOn (Ht p e F LF LD) (corrected p F LF LD (e.mean p s))
        (𝓝[<] e.loss (F 0)) (J ∩ D)) ∧
    ∃ k : ℝ, ∀ x ∈ D, corrected p F LF LD (e.mean p s) x =
      k - 2 / Real.sqrt p.q * (1 - x / cis uP).arg - p.ρ / Real.sqrt p.q * (1 - x / cis m).arg +
        2 * p.a * (1 - x / cis uP).arg

end IGBlueprint.PrintedIV.Cutoff
