import IGBlueprint.Lib.N11_1RepAsmC
import IGBlueprint.Lib.N11_1FinStaCap
import IGBlueprint.Lib.N42_1FinCum
import IGBlueprint.Lib.N11_1FinOne
import IGBlueprint.Lib.N11_1FinStp
import IGBlueprint.Lib.N11_1FinFin
import IGBlueprint.Lib.N11_1FinCap
import IGBlueprint.Lib.N11_1RepConv
import IGBlueprint.Lib.N11_1RepRead
import IGBlueprint.Lib.N11_1RepNear
import IGBlueprint.Lib.N11_1WidRAsmC
import IGBlueprint.Lib.N11_1WidSta
import IGBlueprint.Lib.N11_1WidGDefs
import IGBlueprint.Lib.N11_1WidObs
import IGBlueprint.Lib.N11_1WidFin
import IGBlueprint.Lib.N11_1WidCap
import IGBlueprint.Lib.N11_1WidRDefs
import IGBlueprint.Lib.N11_1WidKoe
import IGBlueprint.Lib.N11_1WidRRead
import IGBlueprint.Lib.N11_1WidRUnif
import IGBlueprint.Lib.N11_1WidRNear

/-! # Node 11.1 for wider gates with bank means: comparing observations across rectangles -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open ProbabilityTheory
open Set
open Filter
open Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace IGBlueprint.Lib.Wid.N11_1Rep

open IGBlueprint.Lib.N11_1Rep

variable [Tall]

/-- All nine statements used in the assembly. -/
theorem all : All where
  start := N11_1FinDefs.start
  one := N11_1FinDefs.phaseOne
  step := N11_1FinDefs.step
  fin := N11_1FinDefs.finish
  cap := N11_1FinCap.capDensity
  conv := conv
  read := read
  unif := unif
  near := near

/-- **Node 11.1**, with bank means and bank matches as in the repaired definitions. -/
theorem n11_1_rep (k δ B : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (n N : ℕ) :
    ∃ (M : ℝ) (g : Comparison n → Curve → ℝ) (ok : Comparison n → Set Curve)
      (m : Comparison n → Bool → Curve → ℂ → ℝ),
    0 < M ∧
    (∀ C : Comparison n, C.valid N B δ →
      logDensity (C.law k true) (C.law k false) (g C) ∧
      bankMeans C k (ok C) (m C) ∧
      MeasurableSet (ok C) ∧ (∀ᵐ c ∂C.law k false, c ∈ ok C) ∧
      ∀ c ∈ ok C, |g C c| ≤ M) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ C : Comparison n, C.valid N B δ → ∀ c ∈ ok C,
      (Disjoint (C.before.physical c).trace (C.before.nearby R) → |g C c| < ε) ∧
      ∀ E : Comparison n, E.valid N B δ → C.agrees E R → ∀ e ∈ ok E,
        OrderedMatch (C.before.nearby R) (C.before.physical c) (E.before.physical e) →
        (∀ t, bankMatch k (C.before.nearby R) (C.A t) (E.A t) c e (m C t c) (m E t e)) →
          |g C c - g E e| < ε :=
  n11_1_from all k δ B hk hd hB n N

end IGBlueprint.Lib.Wid.N11_1Rep
