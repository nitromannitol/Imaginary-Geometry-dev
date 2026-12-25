import MoT.S03F1Def
import MoT.SrfBase

/-!
# The forced finite slit (text §11.2 "The forced finite slit"): setting of 11.2, 11.3, 11.4

Text: "In its terminal frame we have a simple boundary-avoiding forward `SLE_k(ρ;0)` from zero through the
last visit of its absolute gap to one ... We may keep the whole forward process, sampling the joint law by
this disintegration, and use the independent terminal Gaussian part." So the sample is a whole forward
chord, given by its stage (driver `W`, force point `V`, trace), and an independent pinned free field; the
slit is the chord up to the last time at which the gap `W - V` is one, and `f` is the inverse of the
centered forward map at that time. That `f` is in law the centered reverse map `F_{0,T}` at the first
collision is case 1 of §7; it is not used in the words.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- `T`: the last time at which the gap between the driver and the force point on the left is one. -/
def lastVisit (a : Stage) : ℝ≥0 := sSup {t : ℝ≥0 | a.W t - a.V .left 0 t = 1}

/-- `f : ℍ → ℍ ∖ η[0,T]`, the inverse of the centered map; `f` takes `0` to the tip `η(T)`. -/
def slitMap (a : Stage) : ℂ → ℂ := QuantumZipper.fwdMapInv a.realDriver (lastVisit a)

/-- Boundary value at the real point `x` of a map defined on `ℍ`. -/
def bdry (f : ℂ → ℂ) (x : ℝ) : ℂ := limUnder (𝓝[H] (x : ℂ)) f

/-- `α = r/γ` with `r = k + 2 - w`. -/
def alphaS (γ w : ℝ) : ℝ := (γ ^ 2 + 2 - w) / γ

/-- `θ_* = α - 2/γ`. -/
def thetaS (γ w : ℝ) : ℝ := alphaS γ w - 2 / γ

/-- `K₀ = G - θ_* log|z|`, the terminal field. -/
def fieldK (γ w : ℝ) (G : HField) : HField := G + regular hWin fun z => -thetaS γ w * Real.log ‖z‖

/-- `m(z) = (2/γ) log|z| - α log|z + 1|`: the force point is `x = -1`. -/
def meanS (γ w : ℝ) (z : ℂ) : ℝ := 2 / γ * Real.log ‖z‖ - alphaS γ w * Real.log ‖z + 1‖

/-- `C = (f^* K₀ - m, σ)`. -/
def pinC (γ w : ℝ) (σ : Test hWin) (a : Stage) (G : HField) : ℝ :=
  (chg γ hWin (slitMap a) (fieldK γ w G) - regular hWin (meanS γ w)) σ

/-- `H = f^* K₀ - C`. -/
def fieldS (γ w : ℝ) (σ : Test hWin) (a : Stage) (G : HField) : HField :=
  shift (chg γ hWin (slitMap a) (fieldK γ w G)) (-pinC γ w σ a G)

/-- `J = K₀ - C`, so that `H = f^* J`. -/
def fieldJ (γ w : ℝ) (σ : Test hWin) (a : Stage) (G : HField) : HField :=
  shift (fieldK γ w G) (-pinC γ w σ a G)

/-- **The sample of §11.2**: a forward chord `SLE_k(w-2; 0)` with its driving data, an independent free field
pinned on the unit semicircle, and "a smooth probability `σ` supported in a ball above height four". -/
structure SlitSample {Ω : Type} [MeasurableSpace Ω] (γ w : ℝ) (P : Measure Ω) (S : Ω → Stage)
    (G : Ω → HField) (σ : Test hWin) : Prop where
  chord : HasLawOn P S (stageLaw (γ ^ 2) (.adjacent (w - 2) 0))
  field : S03F1.IsGauss hWin (S03F1.pinKer S03F1.kerH S03F1.semi) P G
  indep : IndepFun S G P
  nonneg : ∀ z, 0 ≤ σ z
  mass : ∫ z, σ z = 1
  high : tsupport σ ⊆ {z : ℂ | 4 < z.im}

end MoT.Anc
