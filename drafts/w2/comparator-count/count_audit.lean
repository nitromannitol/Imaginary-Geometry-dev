import IGBlueprintAudit.II1_1.Solution
import IGBlueprintAudit.III1_1.Solution
import IGBlueprintAudit.IV1_2.Solution
import IGBlueprintAudit.IV1_20.Solution
import IGBlueprintAudit.IV1_16_19.Solution
import Lean
open Lean Elab Command

/- For each theorem: every declaration outside Lean, Mathlib and its packages which the statement uses, down to Mathlib.
Mode `defs`: types, and values of everything but theorems. Mode `full`: the proofs of the theorems met are followed too,
which is what a copy of the definitions would have to contain in order to compile. Writes one row per declaration. -/

def outer : List Name := [`Mathlib, `Init, `Std, `Lean, `Lake, `Batteries, `Aesop, `Qq, `ProofWidgets, `ImportGraph,
  `LeanSearchClient, `Plausible, `Cli]

def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `_here

def next (full : Bool) (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ match ci with
    | .thmInfo i => if full then i.value.getUsedConstants else #[]
    | .defnInfo i => i.value.getUsedConstants
    | .opaqueInfo i => i.value.getUsedConstants
    | .inductInfo i => i.ctors.toArray
    | .ctorInfo i => #[i.induct]
    | .recInfo i => i.all.toArray
    | _ => #[]

/-- The declaration, or the nearest one enclosing it by name, which has a place in a file. -/
partial def place (c : Name) : CommandElabM (Option (Name × DeclarationRanges)) := do
  match ← findDeclarationRanges? c with
  | some r => pure (some (c, r))
  | none => if c.getPrefix.isAnonymous then pure none else place c.getPrefix

def roots : List Name := [`IGBlueprintAudit.ii_1_1_below_four, `IGBlueprintAudit.ii_1_1_at_four,
  `IGBlueprintAudit.iii_1_1, `IGBlueprintAudit.iv_1_2, `IGBlueprintAudit.iv_1_20, `IGBlueprintAudit.iv_1_16_19_forms,
  `IGBlueprintAudit.iv_1_16_19_reversal, `IGBlueprintAudit.iv_1_16_19_graph]

run_cmd do
  let env ← getEnv
  let mut out := ""
  for root in roots do
    let some r := env.find? root | throwError "missing {root}"
    for full in [false, true] do
      let mut seen : Std.HashSet Name := {}
      let mut todo : Array Name := r.type.getUsedConstants
      while !todo.isEmpty do
        let c := todo.back!
        todo := todo.pop
        if seen.contains c then continue
        seen := seen.insert c
        let m := moduleOf env c
        if outer.contains m.getRoot then continue
        let some ci := env.find? c | continue
        let kind := match ci with
          | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive"
          | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque" | _ => "other"
        let mode := if full then "full" else "defs"
        -- the statement definitions of the audit folder are written out by the generator, not copied
        if m.getRoot == `IGBlueprintAudit then
          todo := todo ++ next full ci
          continue
        match ← place c with
        | some (p, d) =>
          -- an auxiliary constant is made by elaborating `p`, so a copy needs all of `p` and what `p` uses
          if p != c then todo := todo.push p
          out := out ++ s!"{root}\t{mode}\t{m}\t{d.range.pos.line}\t{d.range.endPos.line}\t{kind}\t{c}\t{p}\n"
        | none => out := out ++ s!"{root}\t{mode}\t{m}\t0\t0\t{kind}\t{c}\t-\n"
        todo := todo ++ next full ci
    IO.println s!"done {root}"
  IO.FS.writeFile "rows_audit.tsv" out
