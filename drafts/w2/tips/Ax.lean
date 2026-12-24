import Lean
import IGBlueprint.Lib.N77_2FinPrc
open Lean Elab Command in
elab "#find_sorry " n:ident : command => do
  let env ← getEnv
  let rec go (ns : List Name) (seen : NameSet) (out : List (Name × Name)) (fuel : Nat) : List (Name × Name) :=
    match fuel, ns with
    | 0, _ => out
    | _, [] => out
    | f+1, m :: rest =>
      if seen.contains m then go rest seen out f else
        let seen := seen.insert m
        match env.find? m with
        | none => go rest seen out f
        | some ci =>
          let cs := ci.type.getUsedConstants ++ (match ci.value? true with | some v => v.getUsedConstants | none => #[])
          if cs.contains ``sorryAx then
            go rest seen ((m, (env.getModuleIdxFor? m).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD .anonymous) :: out) f
          else go (cs.toList ++ rest) seen out f
  logInfo m!"{go [n.getId] {} [] 100000000}"
#find_sorry IGBlueprint.Lib.N77_2Fin.resampling_rev
