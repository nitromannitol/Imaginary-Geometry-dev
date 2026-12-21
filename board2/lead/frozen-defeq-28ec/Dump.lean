import IGBlueprint.S27Arrival
import IGBlueprint.Arrivals
import IGBlueprint.S28Loops
import IGBlueprint.S27Order
import IGBlueprint.WallArrival

open Lean Meta Elab Command

def names : List Name :=
  [`IGBlueprint.Passage.confinedHelper, `IGBlueprint.Passage.firstAt,
   `IGBlueprint.PlaneRay.clean, `IGBlueprint.RecordCap.valid, `IGBlueprint.WallCollar.sector]

run_cmd liftTermElabM do
  let env ← getEnv
  let mut out := "import IGBlueprint\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n"
  let opts := fun (o : Options) => ((o.setBool `pp.all true).setBool `pp.fullNames true).set `format.width (1000000 : Nat)
  for n in names do
    let some (.defnInfo d) := env.find? n | throwError m!"missing definition {n}"
    IO.println s!"C {n} def {d.type.hash} {d.value.hash}"
    let ty := (← withOptions opts (ppExpr d.type)).pretty 1000000
    let val := (← withOptions opts (ppExpr d.value)).pretty 1000000
    let us := if d.levelParams.isEmpty then "" else ".{" ++ ", ".intercalate (d.levelParams.map toString) ++ "}"
    out := out ++ s!"-- {n}\nexample{us} : (@{n} : {ty}) = ({val} : {ty}) := rfl\n\n"
  IO.FS.writeFile "../../frozen-defeq-28ec/Check.lean" out
