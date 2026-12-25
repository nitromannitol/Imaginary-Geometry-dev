import MoT.S03F1Def
import MoT.SrfBase

/-!
# Words for the modes of a field on the strip (piece O2, text Lemma 6.1)

The strip `S = ℝ × (0, π)` is `IGBlueprint.quantumStrip`. The coefficient `a_n` of a field `h` on `S` is
defined for **every** distribution `h`, from the open strip: `mode n h x` is the limit of the pairings of
`h` with `ρ_k(x - t) χ_k(y) c_n cos(n y)`, where `ρ_k` is an average over `(x - 2^{-k}, x)`, strictly to
the left of `x`, and `χ_l` is the cutoff of the text. (If there is no limit the value is junk.)
`ModeGood h` is a Borel condition on `h` which makes these definitions meaningful.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O2

/-! ## Tests -/

/-- The test `f(x) q(y)` on the strip. -/
def prodTest (f q : ℝ → ℝ) : Test quantumStrip := asTest quantumStrip fun z => f z.re * q z.im

/-- A smooth function with values in `[0,1]`, zero for `u ≤ 0`, one for `u ≥ 1`. -/
def step (u : ℝ) : ℝ := Real.smoothTransition u

/-- The fixed cutoffs of the text: "equal to one at distance at least `2^{-l}` from the edges and zero at
distance at most `2^{-l-1}`". -/
def chi (l : ℕ) (y : ℝ) : ℝ := step (2 ^ (l + 1) * y - 1) * step (2 ^ (l + 1) * (π - y) - 1)

/-- `c_n cos (n y)` with `c_0 = 1/π`, `c_n = 2/π` for `n ≥ 1`. -/
def wave (n : ℕ) (y : ℝ) : ℝ := (if n = 0 then 1 / π else 2 / π) * Real.cos (n * y)

/-- A smooth probability density with support in `[1/4, 3/4]`. -/
def bump : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- `ρ_k(s) = 2^k ρ(2^k s)`, with support in `(0, 2^{-k})`. -/
def rho (k : ℕ) (s : ℝ) : ℝ := 2 ^ k * bump.normed volume (2 ^ k * s)

/-- The test `ψ(x) χ_l(y) c_n cos (n y)`. -/
def bandTest (n l : ℕ) (ψ : ℝ → ℝ) : Test quantumStrip := prodTest ψ fun y => chi l y * wave n y

/-- The value at `x` of the truncated coefficient, averaged over a short interval to the left of `x`. -/
def pre (n k l : ℕ) (h : Fld quantumStrip) (x : ℝ) : ℝ := h (bandTest n l fun t => rho k (x - t))

/-! ## Modes -/

/-- **The mode** `a_n` of a field on the strip: the coefficient of `cos (n y)`; `a_0` is the vertical
average. Text (6.1): `a_0(x) = (1/π) ∫ H(x+iy) dy`, `a_n(x) = (2/π) ∫ H(x+iy) cos (n y) dy`. -/
def mode (n : ℕ) (h : Fld quantumStrip) (x : ℝ) : ℝ := limUnder atTop fun k => pre n k k h x

/-- Size of a function on `[j, j+1]`. -/
def bandSup (f : ℝ → ℝ) (j : ℤ) : ℝ≥0∞ := ⨆ x ∈ Icc (j : ℝ) (j + 1), ‖f x‖ₑ

/-- `sup |a_0| + ∑_{n ≥ 1} n^{-2} sup |a_n|` on `[j, j+1]`. -/
def bandSize (h : Fld quantumStrip) (j : ℤ) : ℝ≥0∞ :=
  bandSup (mode 0 h) j + ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ 2)⁻¹ * bandSup (mode (n + 1) h) j

/-- The truncated and averaged coefficients converge, uniformly on `[j, j+1]`: in the width of the
average uniformly in the cutoff, and in the cutoff uniformly in the width. -/
def Tame (h : Fld quantumStrip) (n : ℕ) (j : ℤ) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ,
    (∀ k ≥ N, ∀ k' ≥ N, ∀ l, ∀ x ∈ Icc (j : ℝ) (j + 1), |pre n k l h x - pre n k' l h x| ≤ 1 / ((m : ℝ) + 1)) ∧
    ∀ l ≥ N, ∀ l' ≥ N, ∀ k, ∀ x ∈ Icc (j : ℝ) (j + 1), |pre n k l h x - pre n k l' h x| ≤ 1 / ((m : ℝ) + 1)

/-- The field has modes, with the growth of the text. -/
structure ModeGood (h : Fld quantumStrip) : Prop where
  tame : ∀ n j, Tame h n j
  size : ∃ C : ℕ, ∀ j : ℤ, bandSize h j ≤ C * (1 + (j.natAbs : ℝ≥0∞)) ^ 3

/-! ## Component fields -/

/-- `H = G ∘ F + Q log |F'| + ∑_{j < m} c_j log |F - p_j| + A` on the strip. -/
def compFld (γ : ℝ) {U : Window} (F : ℂ → ℂ) (m : ℕ) (p : ℕ → ℂ) (c : ℕ → ℝ) (A : ℝ) (G : Fld U) :
    Fld quantumStrip :=
  chg γ quantumStrip F G +
    regular quantumStrip fun z => (∑ j ∈ Finset.range m, c j * Real.log ‖F z - p j‖) + A

/-! ## Translations, the field to the left of a cut, harmonic extension -/

/-- `h(· + x₀)`. -/
def moveX (x₀ : ℝ) (h : Fld quantumStrip) : Fld quantumStrip :=
  S03F1.comp quantumStrip (fun z => z + x₀) h

/-- The part of the strip to the left of `x₀`. -/
def leftStrip (x₀ : ℝ) : Window :=
  ⟨stripArea ∩ {z | z.re < x₀}, (isOpen_lt continuous_const Complex.continuous_im |>.inter
    (isOpen_lt Complex.continuous_im continuous_const)).inter
      (isOpen_lt Complex.continuous_re continuous_const)⟩

/-- `P_u(x,y) = ∑_{n ≥ 1} a_n(u) e^{-n(x-u)} cos (n y)`. -/
def harmExt (a : ℕ → ℝ → ℝ) (u : ℝ) (z : ℂ) : ℝ :=
  ∑' n : ℕ, a (n + 1) u * Real.exp (-((n + 1 : ℕ) : ℝ) * (z.re - u)) * Real.cos (((n + 1 : ℕ) : ℝ) * z.im)

end MoT.S06O2
