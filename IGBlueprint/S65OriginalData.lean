import IGBlueprint.S64DiskData
import IGBlueprint.S63EndData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace Fusion

/-- The actual branch in the parent's outward chart. The
perimeter parameter is still measured in the intrinsic cover. -/
def parentArm (d : Fusion) (s : Side) :=
  (d.joined s).map (coverOut d.u)

def originalSteps (d : Fusion) := d.w.outerSteps d.K

def originalField (d : Fusion) := centeredOut (dual d.K) d.g

/-- Shore means the shore of the stopped representative, independently
of the colour of its extremal. The initial connector fixes the cut. -/
def nativeOn (d : Fusion) (c : Candidate) (x : Sph) :=
  let z := coverOut d.u x
  (value z).re ≠ c.root ∧
    lapOf x ∈ (c.direction z).select (Ioo 0 1) (Ioo (-1) 0)

def oldNativeSheets (d : Fusion) :=
  ∀ s : Side, ∀ t ∈ Ioo (0 : ℝ) 1,
    let A := (d.oldBanks s).part t 1
    ∃ c ∈ radialComparisons d.K d.w d.u, d.before c ∧
      (A.map (coverOut d.u)).suffixOf (c.front d.K d.w d.g s) ∧
      ∀ x ∈ A.trace, coverOut d.u x ∈ range realPt → d.nativeOn c x

/-- Run the stopped extremal, then a held turn at its actual tip.
The admissible first instruction and the fresh active stage are
separate. Their angle difference can exceed π. -/
def parentWitness (d : Fusion) (e : Side) (t : ℝ) :=
  let k := dual d.K
  let a := d.rootedArm e
  let b := d.forwardGap e (a.number t)
  let x := coverOut d.u (d.up (a.run t))
  let σ := d.side
  0 < b ∧ b < 2*lam d.K ∧
  ∃ c ∈ radialComparisons d.K d.w d.u, d.before c ∧
    ∃ (cut : BoundaryTurn) (n m : ℕ) (v : ℝ),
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
      H₀.finish ∈ (d.lap.map (coverOut d.u)).openTrace ∧
      x ∉ (c.stem d.K d.w d.g).trace ∪ H₀.trace ∧
      q.state.past.StrictPrefix (run m).state.past ∧
      x = F (q.state.chart (realPt v)) ∧ v ∈ σ.opp.ray ∧ v ∉ q.state.w.marks ∧
      (q.state.turn k i.θ).cum σ.opp |v| = avoid k + k*s/4 + b/lam k ∧
      s < -4*b/(k*lam k) ∧
      ∃ r ∈ Ico 0 t, ∃ l ∈ Ioc t (d.beforeFoot e),
        (((a.part r l).map d.up).map (coverOut d.u)).subarc A

def genuineSheets (d : Fusion) :=
  d.oldNativeSheets ∧
  ∀ e : Side,
    let A := d.rootedArm e
    let T := {t ∈ A.lapContacts ∩ Iio (d.beforeFoot e) |
      coverOut d.u (d.up (A.run t)) ∈ range realPt}
    StrictAntiOn (fun t => d.side.sign * lapOf (d.up (A.run t))) T ∧
    ∀ t ∈ T,
      let x := d.up (A.run t)
      let m : ℝ := 1 + ⌊A.number t⌋
      let y := d.up (lapAt (A.number t - m))
      y ∈ d.lap.openTrace ∧ coverOut d.u y = coverOut d.u x ∧
        d.side.sign * lapOf y ∈ Ioo 0 1 ∧
        lapOf x = lapOf y + d.side.sign * m ∧ d.parentWitness e t

def originalPassages (d : Fusion) :=
  ∀ e : Side,
    let k := dual d.K
    let v := e.select d.rPlus d.q
    let X := d.joined (d.side.orient e)
    let Y := (e.select d.Z d.retained).map (coverOut d.u)
    coverOut d.u v ∈ half ∧
    let s := d.side.orient e
    ∃ (i : ℕ) (j : ℤ) (t : ℝ),
      let z := planeList i
      let θ := s.θ + j * fullTurn
      let b := d.originalSteps
      let F := halfRay k θ b z
      let R := Passage.ray hWin z (F d.originalField) k θ
      z ∈ H ∧ HalfVersion k θ b z F ∧ X.run t = v ∧ t ∈ Ioo 0 1 ∧
      ∃ α β γ : ℝ, α < β ∧ β < γ ∧ Icc α γ ⊆ R.I ∧
        ContinuousOn R.pos (Icc α γ) ∧ InjOn R.pos (Icc α γ) ∧
        liftedSecants (Icc α γ) R.pos R.arg ∧ R.offset = -θ * chi k ∧
        pt (R.pos β) = coverOut d.u v ∧
        ∃ p ∈ Ioo 0 t, ∃ q ∈ Ioo t 1,
          (X.part p t).map (coverOut d.u) = R.piece α β ∧
          (X.part t q).map (coverOut d.u) = R.piece β γ ∧
          (R.piece β γ).subarc Y ∧
          ∃ c ∈ radialComparisons d.K d.w d.u, c.valid d.K d.w ∧ d.before c ∧
            let L := c.slit d.K d.w d.g
            let a := foreverTurn s.θ s
            let run := Outward.atStage k (L.stepMean k) [a] L.state.h
            ∃ δ ∈ Ioo β γ, ∃ n : ℕ,
              let r := run n
              r.index = 0 ∧ r.state.runs k s.θ ∧ run (n+1) = r.flow k a ∧
              (R.piece δ γ).subarc (c.front d.K d.w d.g s) ∧
              (R.piece δ γ).subarc
                (((run (n+1)).state.past.after r.state.past).map (c.outward ∘ L.state.chart))

/-- s is a physical colour. joined performs the relative reindexing.
The continuation uses the actual attachment and the original marked tails. -/
def actualParentBanks (d : Fusion) :=
  (∀ s,
        let X := d.parentArm s
        X.start = pt (-d.u⁻¹) ∧ X.finish = pole ∧
        X.through (frontier half) =
          (outwardArrival d.K d.w d.u (s.θ + π) d.g).stem) ∧
  d.genuineSheets ∧ d.originalPassages ∧ d.oldWords

end Fusion

def parentExitCode (K : ℝ) (w : Word) (u : ℂ) (s : Side)
    (U : Window) (g : HField) :=
  ((fusedAt K w g u).parentArm s).through (onSphere U)ᶜ

end IGBlueprint
