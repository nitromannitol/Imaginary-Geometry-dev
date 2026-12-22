import Lake
open Lake DSL

package ig_blueprint

/- The upstream libraries (private repository `leobon12/lean-research`). The requirement pins the
commit and fetches the checkout. Its top-level package declares only `LeanResearch`, which we do not
use; the libraries below are built from the checkout by this package. -/
require LeanResearch from git
  "https://github.com/leobon12/lean-research.git" @
    "0ffd58f86b0b856a455afb227d0d551721456bed"

-- Mathlib is required last, so that its revisions of the shared dependencies take precedence.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
    "a4c8ef0a69f52ec80525d5086bb3542f4660faaf"

def upstream : System.FilePath := ".lake/packages/LeanResearch/formalizations"

lean_lib LQGDimension where
  srcDir := upstream / "lqg_dimension_limit"
lean_lib QuantumZipper where
  srcDir := upstream / "quantum_zipper"
lean_lib LQGMetric where
  srcDir := upstream / "lqg_metric"
lean_lib BrownianMotion where
  srcDir := upstream / "interacting_sle/vendor/brownian-motion"
lean_lib MathFin where
  srcDir := upstream / "interacting_sle/vendor/formal-mathfin"
lean_lib InteractingSLE where
  srcDir := upstream / "interacting_sle"
lean_lib SupercriticalConformalCovariance where
  srcDir := upstream / "supercritical_conformal_covariance"
lean_lib SmallGammaGeodesics where
  srcDir := upstream / "small_gamma_geodesics"
lean_lib GaussianLQG where
  srcDir := upstream / "gaussian_lqg_distance"
@[default_target] lean_lib IGBlueprint
