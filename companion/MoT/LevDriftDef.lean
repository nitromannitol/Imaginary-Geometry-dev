import MoT.LevBasic

/-! # Definitions and lemmas for `LevDrift` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Law of `b + √v B_t + d t`. -/
def driftLaw (v d b : ℝ) : Measure C(ℝ≥0, ℝ) := wiener.map fun w => toC fun t => b + √v * w t + d * t

/-- Law of `R^{v,d}`: the norm of `(√v B¹_t + d t, √v B²_t, √v B³_t)`. -/
def condPosLaw (v d : ℝ) : Measure C(ℝ≥0, ℝ) :=
  (wiener.prod (wiener.prod wiener)).map fun w =>
    toC fun t => √((√v * w.1 t + d * t) ^ 2 + v * w.2.1 t ^ 2 + v * w.2.2 t ^ 2)

/-- First zero of a path. -/
def hitZero (x : ℝ≥0 → ℝ) : ℝ≥0 := sInf {t | x t = 0}

/-- Last visit to `b`. -/
def lastVisit (x : ℝ≥0 → ℝ) (b : ℝ) : ℝ≥0 := sSup {t | x t = b}

/-- Law of (lifetime, path) for `P^{-d}` from `b` stopped on first hitting zero. -/
def stoppedLaw (v d b : ℝ) : Measure (ℝ≥0 × C(ℝ≥0, ℝ)) :=
  (driftLaw v (-d) b).map fun x : C(ℝ≥0, ℝ) => (hitZero x, toC fun u => x (min u (hitZero x)))

/-- Law of (duration, path) for a Brownian bridge of variance rate `v` from zero to zero with the random duration of density
`d g_t(dt) = d (2πvt)^{-1/2} e^{-d²t/(2v)}`. -/
def bridgeLaw (v d : ℝ) : Measure (ℝ≥0 × C(ℝ≥0, ℝ)) :=
  ((leb.withDensity fun t => ENNReal.ofReal (d / √(2 * π * v * t) * Real.exp (-d ^ 2 * t / (2 * v)))).prod wiener).map fun q =>
    (q.1, toC fun u => √v * (q.2 (min u q.1) - (min u q.1 : ℝ≥0) / q.1 * q.2 q.1))

end MoT.Lev
