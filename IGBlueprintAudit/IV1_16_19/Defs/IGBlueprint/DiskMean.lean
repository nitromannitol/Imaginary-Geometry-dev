import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.PlaneGrowth

/-! Copies from `IGBlueprint/DiskMean.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

abbrev DiskField := Fld dWin
abbrev DiskTest := Test dWin
abbrev DiskPair := Radial × DiskField

/-- The completed observation inside the ambient sigma field. Allows
evaluation of paths at stops which have only a completed version. -/
@[instance_reducible] def readSigma {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    (P : Measure Ω) (F : Ω → H) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {A | MeasurableSet A ∧ Known P (observed F) A}

def insertion (a b : ℝ) (z : ℂ) := a * z.arg + b * Real.log ‖z‖

def addSing {U : Window} (a b : ℝ) (c : ℂ) (h : Fld U) :=
  h + regular U (fun z => insertion a b (z-c))

/-- Analytic branch specified at a base point. -/
def logAt (A : Set ℂ) (f : ℂ → ℂ) (z : ℂ) (v : ℂ) : ℂ → ℂ :=
  Classical.epsilon fun g => DifferentiableOn ℂ g A ∧ g z = v ∧
    ∀ x ∈ A, Complex.exp (g x) = f x

def logRatio (A : Set ℂ) (f : ℂ → ℂ) (t : ℝ) :=
  logAt A (fun z => if z = 0 then deriv f 0 else f z / z) 0 (t : ℂ)

def logDeriv (A : Set ℂ) (f : ℂ → ℂ) (t : ℝ) := logAt A (deriv f) 0 (t : ℂ)

namespace CircleWord

def strength (a : CircleWord) (q : ℝ) := chi q + (2+a.total)/(2*Real.sqrt q)

def harmonic (a : CircleWord) (q C : ℝ) (z : ℂ) :=
  C - (a.w + (∑ i, a.ρ i * a.v i)/2)/Real.sqrt q -
    2/Real.sqrt q * (1-z*cis (-a.w)).arg -
    ∑ i, a.ρ i/Real.sqrt q * (1-z*cis (-a.v i)).arg

def absolute (a : CircleWord) (q b : ℝ) := addSing (U := dWin) (a.strength q) b 0

end CircleWord

namespace Radial

def residual (r : Radial) (t : ℝ≥0) := D \ r.trace t

def poisson (r : Radial) (t : ℝ≥0) (z : ℂ) :=
  if z ∈ r.dom t then (radQ (r.g t z * cis (-r.W t))).re else 0

def innovation (r : Radial) (a : CircleWord) (q b : ℝ) (t : ℝ≥0) :=
  (r.W t - a.w + (∑ i, a.ρ i * cotInt (r.gap a i) t)/2) / Real.sqrt q - b*t

def survivorMean (r : Radial) (a : CircleWord) (q b C : ℝ) (t : ℝ≥0) (z : ℂ) :=
  let l := logRatio (r.dom t) (r.g t) t z
  let d := logDeriv (r.dom t) (r.g t) t z
  (r.atCut a t).harmonic q C (r.g t z) + a.strength q * l.im - chi q * d.im + b*l.re

/-- Pull the regular field back into the new disk, keeping the same
insertion on the disk sheet and both derivative logarithms real at zero. -/
def rechart (r : Radial) (α σ b : ℝ) (t : ℝ≥0) (h : DiskField) :=
  pullAdd dWin (r.inv t)
    (fun z => let l := logRatio D (r.inv t) (-(t : ℝ)) z
              let d := logDeriv D (r.inv t) (-(t : ℝ)) z
              α*l.im - σ*d.im + b*l.re) h

def sealedMeans (r : Radial) (a : CircleWord) (q b C : ℝ) (M : ℝ≥0 → DiskField) :=
  ∀ t : ℝ≥0, (t : ℝ≥0∞) < r.life →
    Represents (M t) (r.dom t) (r.survivorMean a q b C t) ∧
    HarmonicDist (M t) (r.residual t) ∧
    ∀ s < t, ∀ φ : DiskTest, tsupport φ ⊆ r.residual s \ r.dom s → M s φ = M t φ

end Radial

end IGBlueprint

end

end
