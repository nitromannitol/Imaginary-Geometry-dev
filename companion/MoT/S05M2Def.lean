import IGBlueprint.Lib.N25_6WindowReadMeas

/-!
# Words for piece M2 (text §7, "Domains and accesses")

A random open set is a measurable map into `Window` (the σ-algebra of the imaginary geometry library).
The components, the normalized disk maps and their inverses are defined for every open set and every base
point, with default values where they do not exist, so that they are functions on `Window × ℂ × ℂ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ComplexOrder Classical

namespace MoT.S05M2

/-- The point with rational coordinates `q`. -/
def rpt (q : ℚ × ℚ) : ℂ := ⟨(q.1 : ℝ), (q.2 : ℝ)⟩

/-- The component of `U` which contains `z` (empty if `z ∉ U`). -/
def cpt (U : Window) (z : ℂ) : Window :=
  ⟨connectedComponentIn (points U) z, U.isOpen.connectedComponentIn⟩

/-- `e n` is the first point of the sequence `e` in its component of `U`: so the components are enumerated. -/
def Lead (e : ℕ → ℂ) (U : Window) (n : ℕ) : Prop :=
  e n ∈ points U ∧ ∀ j < n, e j ∉ points (cpt U (e n))

/-- The component of `z` in `U` exists, is simply connected, and is not the whole plane. -/
def Disky (U : Window) (z : ℂ) : Prop :=
  z ∈ points U ∧ IsSimplyConnected (points (cpt U z)) ∧ points (cpt U z) ≠ univ

/-- `f` maps the unit disk conformally onto the component of `z`, with `f 0 = z` and `f' 0 > 0`. -/
def IsNorm (U : Window) (z : ℂ) (f : ℂ → ℂ) : Prop :=
  IsConformalBijection f (ball 0 1) (points (cpt U z)) ∧ f 0 = z ∧ 0 < deriv f 0

/-- The normalized Riemann map of the component of `z` in `U`; `0` off the unit disk, and everywhere if the
component is not simply connected and proper. -/
def rmap (U : Window) (z : ℂ) : ℂ → ℂ :=
  if Disky U z then (ball 0 1).indicator (Classical.epsilon (IsNorm U z)) else 0

/-- The inverse of `rmap U z` on the component; `0` elsewhere. -/
def rinv (U : Window) (z : ℂ) : ℂ → ℂ :=
  if Disky U z then (points (cpt U z)).indicator (Function.invFunOn (rmap U z) (ball 0 1)) else 0

/-- The boundary value at `ζ` of a function on the unit disk: its limit at `ζ` from inside the disk (a fixed
default value if there is no limit). -/
def bval {Y : Type*} [TopologicalSpace Y] [Nonempty Y] (g : ℂ → Y) (ζ : ℂ) : Y :=
  limUnder (𝓝[ball 0 1] ζ) g

/-- The prime end of the component of `z` specified by the sequence `w`, as a point of the unit circle: the
limit of `w` in the normalized chart. -/
def pend (U : Window) (z : ℂ) (w : ℕ → ℂ) : ℂ := limUnder atTop fun n => rinv U z (w n)

/-- The sequence `w` specifies a prime end of the component of `z`: it is finally in the component, and its
image in the normalized chart converges to a point of the unit circle. -/
def IsPend (U : Window) (z : ℂ) (w : ℕ → ℂ) : Prop :=
  Disky U z ∧ (∀ᶠ n in atTop, w n ∈ points (cpt U z)) ∧
    ∃ ζ ∈ sphere (0 : ℂ) 1, Tendsto (fun n => rinv U z (w n)) atTop (𝓝 ζ)

end MoT.S05M2
