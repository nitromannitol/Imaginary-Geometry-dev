import Lake
open Lake DSL

package ig_blueprint

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
    "a4c8ef0a69f52ec80525d5086bb3542f4660faaf"

lean_lib LQGDimension where
  srcDir := "ig/lqg_dimension_limit"
lean_lib QuantumZipper where
  srcDir := "ig/quantum_zipper"
lean_lib LQGMetric where
  srcDir := "ig/lqg_metric"
lean_lib BrownianMotion where
  srcDir := "ig/interacting_sle/vendor/brownian-motion"
lean_lib MathFin where
  srcDir := "ig/interacting_sle/vendor/formal-mathfin"
lean_lib InteractingSLE where
  srcDir := "ig/interacting_sle"
lean_lib SupercriticalConformalCovariance where
  srcDir := "ig/supercritical_conformal_covariance"
lean_lib SmallGammaGeodesics where
  srcDir := "ig/small_gamma_geodesics"
lean_lib GaussianLQG where
  srcDir := "ig/gaussian_lqg_distance"
@[default_target] lean_lib IGBlueprint
