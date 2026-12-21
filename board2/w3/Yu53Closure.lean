import IGBlueprint.Lib.N5_3RectangleReduction
import IGBlueprint.Lib.N3_2Orders

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib YuWays

/-- Exact zero-power Yu rectangle for the frozen arbitrary-word inputs.
This wrapper uses the existing named external External.Yu.prop_2_1
through N3_2.rectangle, with no added external assumption. -/
theorem all_word_rectangle {k d : ℝ} (hk : flowing k) (hd : 0 < d)
    {w v : Word} (hw : w.legal) (hv : v.legal) (h : DiffBy k d w v)
    {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ c in A, holderDraw k v .right (d/lam k-2) c B ∂chordal k w) =
      ∫⁻ y in B, holderDraw k w .left (d/lam k-2) y A ∂chordal k v :=
  all_word_rectangle_of hk hd hw hv h (fun {u} hu hl hr ht {A B} hA hB =>
    N3_2.rectangle hk hu hl hr (sep_weight_gt hk.1 hd) ht hA hB) hA hB

end IGBlueprint.Lib.N5_3

open Lean Elab Command

/-- The constants in the dependency closure of `root` whose own type or value mentions `sorryAx`. -/
def ownModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    [`IGBlueprint, `InteractingSLE, `QuantumZipper, `LQGMetric, `LQGDimension, `BrownianMotion, `MathFin,
      `SupercriticalConformalCovariance, `SmallGammaGeodesics, `GaussianLQG].any (·.isPrefixOf m)

/-- Pruned to our package and Leo's libraries (Mathlib and core are sorry-free); a sorryAx from elsewhere would leave
the list empty, and an empty list never counts as proved or as proved modulo. -/
def sorryCarriers (env : Environment) (root : Name) : Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : Array Name := #[root]
  let mut out : Array Name := #[]
  while stack.size > 0 do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | continue
    let mut consts := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then consts := consts ++ v.getUsedConstants
    if let .inductInfo d := ci then consts := consts ++ d.ctors.toArray
    if consts.contains ``sorryAx then out := out.push n
    for c in consts do
      unless visited.contains c || !ownModule env c do stack := stack.push c
  return out


#print axioms IGBlueprint.Lib.N5_3.all_word_rectangle
#eval show CommandElabM Unit from do
  let env ← getEnv
  for c in sorryCarriers env `IGBlueprint.Lib.N5_3.all_word_rectangle do
    let mod := match env.getModuleIdxFor? c with
      | some i => toString env.header.moduleNames[i.toNat]!
      | none => "-"
    IO.println s!"S IGBlueprint.Lib.N5_3.all_word_rectangle {c} {mod}"
