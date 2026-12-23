import IGBlueprint.Lib.N65_2FinDefs
import IGBlueprint.Lib.N47_3FinRun

/-!
# Node 65.1: the statement, and a stronger form

`N65_2Fin.Open65_1` is the statement. It gives, after the sample, some valid turn `cut`. `Strong` gives more: there is one
countable set `C` of valid turns, chosen from `K`, `w`, `u` before the sample, and the cut is `shiftT L.log τ` with `τ ∈ C`, where `L` is the slit
of the comparison. (The program behind the slit starts with an empty log. The turn `shiftT L.log τ` reads the log of the slit first, so it is the
turn `τ` of the plan `c.plan ++ [τ, …]`.) The stages are `n = 1` and `m = 2`.

* `body`: the clauses of `parentWitness` for given `c`, `cut`, `n`, `m`, `v`.
* `Strong`, `open65_1_of_strong`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Lib.N47_2Fin (Open35_3)
export IGBlueprint.Fusion (before)
export IGBlueprint (radialComparisons)
export IGBlueprint.Fusion (intrinsic rootedArm beforeFoot forwardGap inclusion lap parentWitness)
export IGBlueprint.Fusion (matchTime)
export IGBlueprint.Lib.N65_2Fin (upp Open65_1)
export IGBlueprint.Lib.N47_3Fin (shiftT)

/-! ### The clauses of the witness -/

/-- The clauses of `parentWitness` for the comparison `c`, the cut `cut`, the stages `n < m` and the real point `v`. -/
def body (d : Fusion) (e : Side) (t : ℝ) (c : Candidate) (cut : BoundaryTurn) (n m : ℕ) (v : ℝ) : Prop :=
  let k := dual d.K
  let a := rootedArm d e
  let b := forwardGap d e (a.number t)
  let x := coverOut d.u (upp d (a.run t))
  let σ := Fusion.side d
  let L := c.slit d.K d.w d.g
  let F := c.outward ∘ L.state.chart
  let i := foreverTurn (σ.θ - σ.sign*b/chi k) σ
  let p := [cut,i]
  let run := Outward.atStage k (L.stepMean k) p L.state.h
  let q := run n
  let H₀ := q.state.past.map F
  let A := ((run m).state.past.after q.state.past).map F
  let s := (q.tipWord d.K).cum σ (|v|⁻¹)
  cut.valid ∧ cut.θ = σ.θ ∧ cut.atTie = σ ∧
  n < m ∧ q.insideTip ∧ q.index = 1 ∧ p[q.index]? = some i ∧
  q.state.last = σ.θ ∧ q.state.runs k i.θ ∧ run (n+1) = q.flow k i ∧
  H₀.Nontrivial ∧ H₀.Prefix (c.front d.K d.w d.g σ) ∧
  H₀.finish ∈ ((lap d).map (coverOut d.u)).openTrace ∧
  x ∉ (c.stem d.K d.w d.g).trace ∪ H₀.trace ∧
  q.state.past.StrictPrefix (run m).state.past ∧
  x = F (q.state.chart (realPt v)) ∧ v ∈ σ.opp.ray ∧ v ∉ q.state.w.marks ∧
  (q.state.turn k i.θ).cum σ.opp |v| = avoid k + k*s/4 + b/lam k ∧
  s < -4*b/(k*lam k) ∧
  ∃ r ∈ Ico 0 t, ∃ l ∈ Ioc t (beforeFoot d e),
    (((a.part r l).map (upp d)).map (coverOut d.u)).subarc A

theorem parentWitness_iff (d : Fusion) (e : Side) (t : ℝ) : parentWitness d e t ↔
    (0 < forwardGap d e ((rootedArm d e).number t) ∧ forwardGap d e ((rootedArm d e).number t) < 2*lam d.K ∧
      ∃ c ∈ radialComparisons d.K d.w d.u, before d c ∧ ∃ (cut : BoundaryTurn) (n m : ℕ) (v : ℝ), body d e t c cut n m v) := Iff.rfl

/-! ### The strong form -/

/-- The witness with the cut from the set `C`: behind the slit `L` of `c` it is `shiftT L.log τ` with `τ ∈ C`. The stages are `1` and `2`. -/
def witnessIn (C : Set BoundaryTurn) (d : Fusion) (e : Side) (t : ℝ) : Prop :=
  0 < forwardGap d e ((rootedArm d e).number t) ∧ forwardGap d e ((rootedArm d e).number t) < 2*lam d.K ∧
    ∃ c ∈ radialComparisons d.K d.w d.u, before d c ∧ ∃ τ ∈ C, ∃ v : ℝ,
      body d e t c (shiftT (c.slit d.K d.w d.g).log τ) 1 2 v

/-- **65.1 with a countable set of cuts which is fixed before the sample.** -/
def Strong : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∃ C : Set BoundaryTurn, C.Countable ∧ (∀ τ ∈ C, τ.valid ∧ ∃ s : Side, τ.θ = s.θ ∧ τ.atTie = s) ∧
    ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      ∀ e : Side, ∀ t ∈ (rootedArm d e).lapContacts ∩ Iio (beforeFoot d e),
        coverOut u (upp d ((rootedArm d e).run t)) ∈ range realPt → witnessIn C d e t

theorem witness_of_in {C : Set BoundaryTurn} {d : Fusion} {e : Side} {t : ℝ} (h : witnessIn C d e t) : parentWitness d e t := by
  obtain ⟨h1, h2, c, hc, hb, τ, -, v, h3⟩ := h
  exact ⟨h1, h2, c, hc, hb, _, 1, 2, v, h3⟩

/-- **The strong form gives the statement.** -/
theorem open65_1_of_strong (h : Strong) : Open65_1 := by
  intro K w u hK hw hu
  obtain ⟨C, -, -, hC⟩ := h K w u hK hw hu
  filter_upwards [hC] with g hg d e t ht hx
  exact witness_of_in (hg e t ht hx)

end IGBlueprint.Lib.N65_1Fin
