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
  (d.joined (d.side.orient s)).map (coverOut d.u)

def originalSteps (d : Fusion) := d.w.outerSteps d.K

def originalField (d : Fusion) := centeredOut (dual d.K) d.g

def parentWitness (d : Fusion) (e : Side) (t : ℝ) :=
  let k := dual d.K
  let a := d.rootedArm e
  let b := d.forwardGap e (a.number t)
  let x := coverOut d.u (d.up (a.run t))
  0 < b ∧ b < 2*lam d.K ∧
  ∃ (p : BoundaryPlan) (n : ℕ) (i : BoundaryTurn) (v : ℝ),
    let q := Outward.atStage k d.originalSteps p d.originalField n
    let A := (Outward.result k d.originalSteps p d.originalField).state.past
    let s := (q.tipWord d.K).cum .right |v|
    i ∈ p ∧ i.θ = q.state.last-b/chi k ∧
    q.state.past.Nontrivial ∧ q.state.past.finish ∈ (d.retained.map (coverOut d.u)).trace ∧
    x = q.state.chart (realPt v) ∧ v < 0 ∧ v ∉ q.state.w.marks ∧
    (q.state.turn k i.θ).cum .left |v| = avoid k + k*s/4 + b/lam k ∧
    s < -4*b/(k*lam k) ∧
    ∃ r ∈ Ico 0 t, ∃ l ∈ Ioc t 1,
      (((a.part r l).map d.up).map (coverOut d.u)).subarc A

def oldNativeSheets (d : Fusion) :=
  ∀ s : Side, ∀ t ∈ Ioo (0 : ℝ) 1,
    let A := d.oldBanks s
    let x := A.run t
    coverOut d.u x ∈ range realPt → x ≠ d.rPlus →
      lapOf x ∈ s.select (Ioo 0 1) (Ioo (-1) 0)

def genuineSheets (d : Fusion) :=
  d.oldNativeSheets ∧
  ∀ s : Side,
    let A := d.rootedArm s
    let T := {t ∈ A.lapContacts ∩ Iio (d.beforeFoot s) |
      coverOut d.u (d.up (A.run t)) ∈ range realPt}
    StrictAntiOn (fun t => lapOf (d.up (A.run t))) T ∧
    ∀ t ∈ T, ∃ y ∈ d.retained.trace,
      let x := d.up (A.run t)
      let m := (1 : ℝ) + ⌊A.number t⌋
      coverOut d.u y = coverOut d.u x ∧ lapOf y ∈ Ioo 0 1 ∧
        lapOf x = m + lapOf y ∧ d.parentWitness s t

def originalPassages (d : Fusion) :=
  ∀ e : Side,
    let k := dual d.K
    let v := e.select d.rPlus d.q
    let X := d.joined (d.side.orient e)
    let Y := (e.select d.Z d.retained).map (coverOut d.u)
    coverOut d.u v ∈ half ∧
    ∃ (p : BoundaryPlan) (t : ℝ),
      let A := (Outward.result k d.originalSteps p d.originalField).state.past
      X.run t = v ∧ t ∈ Ioo 0 1 ∧
        X.throughVisit t (coverOut d.u) A ∧
        ∃ q ∈ Ioo t 1, ((X.part t q).map (coverOut d.u)).subarc Y

def actualParentBanks (d : Fusion) :=
  (∀ s, d.parentArm s =
    (Outward.result (dual d.K) d.originalSteps
      [foreverTurn (d.side.orient s).θ (d.side.orient s)] d.originalField).state.past) ∧
  d.genuineSheets ∧ d.originalPassages ∧
  ∀ e : Side, ∀ t ∈ Ioo (0 : ℝ) 1,
    let X := d.parentArm e
    let k := dual d.K
    ∀ U : Window, X.run t ∈ closure (onSphere U) →
      ∃ (p : BoundaryPlan) (n : ℕ), ∃ r ∈ Ico 0 t, ∃ v ∈ Ioc t 1,
        let A := X.part r v
        let S := Outward.atStage k d.originalSteps p d.originalField n
        let Y := (Outward.result k d.originalSteps p d.originalField).state.past
        let U₀ := onSphere U
        A.trace ⊆ closure U₀ ∧ A.subarc Y ∧
        S.state.past.Prefix (Y.through {A.start}) ∧
        ∀ g' : HField, restrictField U g' = restrictField U d.originalField →
          let S' := Outward.atStage k d.originalSteps p g' n
          let Y' := (Outward.result k d.originalSteps p g').state.past
          S'.state.past = S.state.past → S'.state.w = S.state.w →
          S'.state.last = S.state.last → S'.state.chart = S.state.chart →
          ((Y'.after S'.state.past).through (closure U₀)ᶜ) =
            ((Y.after S.state.past).through (closure U₀)ᶜ)

end Fusion

def parentExitCode (K : ℝ) (w : Word) (u : ℂ) (s : Side)
    (U : Window) (g : HField) :=
  ((fusedAt K w g u).parentArm s).through (closure (onSphere U))ᶜ

end IGBlueprint
