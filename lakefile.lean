import Lake
open Lake DSL

package ig_blueprint

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
    "a4c8ef0a69f52ec80525d5086bb3542f4660faaf"

require «lean-formalizations» from git
  "https://github.com/leobon12/lean-formalizations.git" @
    "23c02d638310bc8c2c53764eb3f7d89e0e101410"

@[default_target] lean_lib IGBlueprint

/-- Written by the group of the mating of trees repository (companion/README.md). -/
@[default_target]
lean_lib MoT where
  srcDir := "companion"
  globs := #[.submodules `MoT]

/-- Statements 76.2 and 76.3, proved with the help of `MoT`; from the same repository. -/
@[default_target]
lean_lib MoTWeld where
  srcDir := "companion"
  globs := #[.submodules `MoTWeld]

/-- Files which join the companion's theorems to the statements of this library. -/
@[default_target]
lean_lib IGWeld where
  globs := #[.submodules `IGWeld]
