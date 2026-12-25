import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N76_1FinRefl
import MoT.S03F2Def
import MoT.S03F1B

/-!
# Change of law: finite energy, the pairing `(h, u)_∇`, the density (text §3.4 "Gaussian changes of law")

The energy is `‖u‖² = (2π)⁻¹ ∫ |∇u|²`. A function of finite energy is a limit, in energy and against
tests, of regular functions of finite energy (`FinE V U u G`; `G` is the gradient of `u`, `V` the class of
the regular functions). For a free boundary the regular functions are all `C¹` functions on `U` with
finite energy (`freeDir`), so `u` runs through all of `W^{1,2}` (Meyers and Serrin). In a cell they are
the Lipschitz functions which vanish near the artificial boundary (`cellDir`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F4

open MoT.S03F1 MoT.S03F2

/-! ## Finite energy -/

/-- `(2π)⁻¹ ∫_U |G|²`; for `G = ∇ v` this is `IGBlueprint.energy U v` (`S03F4A.gradE_gradient`). -/
def gradE (U : Window) (G : ℂ → ℂ) : ℝ := (2 * π)⁻¹ * ∫ z in points U, ‖G z‖ ^ 2

/-- `u` is a function on `U` of finite energy with gradient `G`: the limit, in energy and against tests,
of functions `v n` of the class `V`. Every member `v` of `V` is one, with `G = ∇ v`
(`S03F4A.FinE.of_mem`). -/
structure FinE (V : Set (ℂ → ℝ)) (U : Window) (u : ℂ → ℝ) (G : ℂ → ℂ) : Prop where
  loc : LocallyIntegrableOn u (points U)
  grad : MemLp G 2 (volume.restrict (points U))
  lim : ∃ v : ℕ → ℂ → ℝ, (∀ n, v n ∈ V) ∧
    Tendsto (fun n => eLpNorm (fun z => gradient (v n) z - G z) 2 (volume.restrict (points U)))
      atTop (𝓝 0) ∧
    ∀ φ : Test U, Tendsto (fun n => ∫ z, v n z * φ z) atTop (𝓝 (∫ z, u z * φ z))

/-- The `C¹` functions of finite energy on `U`, without any condition at the boundary. -/
def freeDir (U : Window) : Set (ℂ → ℝ) :=
  {v | ContDiffOn ℝ 1 v (points U) ∧ MemLp (gradient v) 2 (volume.restrict (points U))}

/-- The Lipschitz functions which vanish near the circle of the cell. In a half-disk there is no
condition on the flat side: neither the values nor the normal derivative vanish there. -/
def cellDir (C : Cell) : Set (ℂ → ℝ) :=
  {v | (∃ L, LipschitzWith L v) ∧ HasCompactSupport v ∧ tsupport v ⊆ points C.full}

/-! ## The pairing and the density -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- `X = (h, u)_∇`: `X` is an `L²` limit of pairings of `h` with tests of `S`, and has the reproducing
property `E (h, u)_∇ (h, φ) = (u, φ)`. These two properties determine `X` almost surely
(`S03F4B.IsDir.unique`). `S = neutral U` for fields modulo constants, `S = ⊤` for fields. -/
structure IsDir {U : Window} (S : Submodule ℝ (Test U)) (P : Measure Ω) (h : Ω → Fld U) (u : ℂ → ℝ)
    (X : Ω → ℝ) : Prop where
  meas : AEMeasurable X P
  lim : ∃ φ : ℕ → Test U, (∀ n, φ n ∈ S) ∧
    Tendsto (fun n => eLpNorm (fun ω => h ω (φ n) - X ω) 2 P) atTop (𝓝 0)
  cov : ∀ φ ∈ S, ∫ ω, X ω * h ω φ ∂P = ∫ z, u z * φ z

/-- The density `exp (X - E/2)`. -/
def dens (X : Ω → ℝ) (E : ℝ) (ω : Ω) : ℝ := Real.exp (X ω - E / 2)

/-- The law with this density. -/
def tilt (P : Measure Ω) (X : Ω → ℝ) (E : ℝ) : Measure Ω :=
  P.withDensity fun ω => ENNReal.ofReal (dens X E ω)

/-- A field modulo constants: its pairings with the tests of mass zero. -/
def modConst {U : Window} (h : Fld U) : neutral U → ℝ := fun φ => h φ.1

/-- Two laws with the same null sets. -/
def Equi {β : Type*} [MeasurableSpace β] (μ ν : Measure β) : Prop := μ ≪ ν ∧ ν ≪ μ

/-- `c = (u, σ)`, the average of `u` over the pin `σ`: the limit of the averages of `u` over smooth
probability densities which tend to `σ`. For `u` continuous up to the boundary this is `∫ u dσ`
(`S03F4.mean_cont`), and it exists for every `u` of finite energy (`S03F4.mean_exists`). -/
def IsAvg {U : Window} (K : ℂ → ℂ → ℝ) (σ : Measure ℂ) (u : ℂ → ℝ) (c : ℝ) : Prop :=
  ∀ ρ : ℕ → Test U, Averages K σ ρ → Tendsto (fun n => ∫ z, u z * ρ n z) atTop (𝓝 c)

end MoT.S03F4

namespace MoT.S03F2

/-- The radius of a cell. -/
def Cell.rad : Cell → ℝ
  | disk _ r => r
  | half _ r => r

/-- The concentric cell of the same kind with radius `s`. -/
def Cell.conc : Cell → ℝ → Cell
  | disk z _, s => disk z s
  | half x _, s => half x s

/-- The cell with its flat side, without its circle. -/
def Cell.body : Cell → Set ℂ
  | disk z r => Metric.ball z r
  | half x r => {z ∈ Metric.ball (x : ℂ) r | 0 ≤ z.im}

/-- `g` is regular in the cell up to its flat side: locally Lipschitz there. Every `C¹` function in the
cell up to the flat side, with any normal derivative, is regular (`S03F4.reg_of_contDiffOn`); the
growth of `g` at the circle is arbitrary. -/
def Cell.Reg (C : Cell) (g : ℂ → ℝ) : Prop := LocallyLipschitzOn C.body g

end MoT.S03F2
