import Lake
open Lake DSL

package ig_blueprint

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
    "a4c8ef0a69f52ec80525d5086bb3542f4660faaf"

/- The upstream libraries (private repository). This package declares `LQGDimension`, `QuantumZipper`,
`LQGMetric`, `SupercriticalConformalCovariance`, `SmallGammaGeodesics` and `GaussianLQG`. -/
require lqg_dimension_limit from git
  "https://github.com/leobon12/lean-research.git" @
    "0ffd58f86b0b856a455afb227d0d551721456bed" / "formalizations/lqg_dimension_limit"

/-- The other upstream libraries are built from the same checkout. -/
def upstreamInteractingSLE : System.FilePath :=
  ".lake/packages/lqg_dimension_limit/formalizations/interacting_sle"

lean_lib BrownianMotion where
  srcDir := upstreamInteractingSLE / "vendor/brownian-motion"
lean_lib MathFin where
  srcDir := upstreamInteractingSLE / "vendor/formal-mathfin"
lean_lib InteractingSLE where
  srcDir := upstreamInteractingSLE
@[default_target] lean_lib IGBlueprint
