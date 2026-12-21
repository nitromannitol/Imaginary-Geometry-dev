import IGBlueprint.CommonGate
import IGBlueprint.Profiles
import IGBlueprint.S27Common
import IGBlueprint.RegularStarts
import IGBlueprint.S28Returns
import Lean

open Lean Elab Command

set_option maxHeartbeats 2000000 in
run_cmd do
  let env ← getEnv
  let targets : List Name :=
    [`IGBlueprint.CommonGate, `IGBlueprint.Profiles, `IGBlueprint.S27Common,
      `IGBlueprint.RegularStarts, `IGBlueprint.S28Returns]
  let moduleNames := env.header.moduleNames
  let rows := env.constants.toList.filterMap fun (n, c) =>
    (env.getModuleIdxFor? n).bind fun idx =>
      let m := moduleNames[idx.toNat]!
      if targets.contains m then
        some (n.toString, Json.compress (Json.mkObj [
          ("module", toJson m.toString), ("name", toJson (reprStr n)),
          ("universes", toJson (reprStr c.levelParams)), ("type", toJson (reprStr c.type))]))
      else none
  let rows := rows.mergeSort (fun a b => a.1 ≤ b.1)
  liftIO <| IO.FS.writeFile "../types-current.jsonl" (String.intercalate "\n" (rows.map Prod.snd) ++ "\n")
  liftIO <| IO.FS.writeFile "../import-context-current.txt" (String.intercalate "\n" (moduleNames.toList.map Name.toString) ++ "\n")
  logInfo m!"Serialized {rows.length} elaborated declarations in the five changed modules."
