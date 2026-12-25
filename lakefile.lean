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
