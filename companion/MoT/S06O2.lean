import MoT.S06O2X
import MoT.S06O2H

/-!
# O2: the modes of a component field (text Lemma 6.1)

What differs from the plan: `D` is any of the three models `ℂ, ℍ, 𝔻` (the text has the three); the field
`G` is free with an arbitrary, also random, additive constant, which contains all pinned fields. "Almost
surely" is membership in one Borel set of distributions, `ModeGood`, which has all the properties of
the lemma; so countably many fields at once are no extra statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O2

/-! ## The set of good fields -/

theorem measurableSet_modeGood : MeasurableSet {h : Fld quantumStrip | ModeGood h} := measurableSet_modeGood'

/-- `a_n(x)` is a Borel function of the field and of `x`, defined for all fields. -/
theorem measurable_mode (n : ℕ) : Measurable fun p : Fld quantumStrip × ℝ => mode n p.1 p.2 := measurable_mode' n

theorem ModeGood.continuous {h : Fld quantumStrip} (hh : ModeGood h) (n : ℕ) : Continuous (mode n h) :=
  tame_continuous (hh.tame n)

/-- The modes are read from the open strip, for all horizontal tests at once:
`∫ a_n ψ = lim_l (h, ψ(x) χ_l(y) c_n cos (n y))`. -/
theorem ModeGood.tendsto {h : Fld quantumStrip} (hh : ModeGood h) (n : ℕ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) :
    Tendsto (fun l => h (bandTest n l ψ)) atTop (𝓝 (∫ x, mode n h x * ψ x)) :=
  tame_pairing (hh.tame n) ⟨hψ, hc⟩

/-- The continuous function with this property is unique. -/
theorem ModeGood.unique {h : Fld quantumStrip} (hh : ModeGood h) (n : ℕ) {a : ℝ → ℝ} (ha : Continuous a)
    (hl : ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      Tendsto (fun l => h (bandTest n l ψ)) atTop (𝓝 (∫ x, a x * ψ x))) : a = mode n h :=
  hh.unique' n ha fun ψ h => hl ψ h.smooth h.cpt

/-- The bound (6.2) of the text: `sup |a_0| + ∑_{n ≥ 1} n^{-2} sup |a_n| ≤ C₀ (1 + |j|)³` on `[j, j+1]`. -/
theorem ModeGood.growth {h : Fld quantumStrip} (hh : ModeGood h) : ∃ C₀ : ℝ, ∀ j : ℤ,
    Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ * ⨆ x : Icc (j : ℝ) (j + 1), |mode (n + 1) h x|) ∧
    (⨆ x : Icc (j : ℝ) (j + 1), |mode 0 h x|) +
      ∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹ * ⨆ x : Icc (j : ℝ) (j + 1), |mode (n + 1) h x| ≤
        C₀ * (1 + |(j : ℝ)|) ^ 3 := by
  obtain ⟨C₀, -, h1⟩ := hh.growth'
  exact ⟨C₀, h1⟩

/-- The modes commute with all translations at once, for every field. -/
theorem mode_moveX (n : ℕ) (h : Fld quantumStrip) (x₀ x : ℝ) : mode n (moveX x₀ h) x = mode n h (x + x₀) :=
  mode_moveX' n h x₀ x

theorem modeGood_moveX {h : Fld quantumStrip} (hh : ModeGood h) (x₀ : ℝ) : ModeGood (moveX x₀ h) := modeGood_moveX' hh x₀

/-- The modes at a cut are read from the field strictly to its left. -/
theorem mode_left (n : ℕ) (x₀ : ℝ) : ∃ Φ : Fld (leftStrip x₀) → ℝ, Measurable Φ ∧
    ∀ h : Fld quantumStrip, mode n h x₀ = Φ (restrictField (leftStrip x₀) h) := mode_left' n x₀

/-- `P_u` is harmonic to the right of `u`. -/
theorem ModeGood.harmonic {h : Fld quantumStrip} (hh : ModeGood h) (u : ℝ) :
    Harmonic {z | u < z.re} (harmExt (fun n => mode n h) u) := hh.harmonic' u

/-- `P_u → 0` as `u → -∞`, with all derivatives, uniformly on bands `b₁ ≤ x ≤ b₂`. -/
theorem ModeGood.harmExt_tendsto {h : Fld quantumStrip} (hh : ModeGood h) (N : ℕ) (b₁ b₂ : ℝ) :
    TendstoUniformlyOn (fun u z => iteratedFDeriv ℝ N (harmExt (fun n => mode n h) u) z) (fun _ => 0) atBot
      {z | b₁ ≤ z.re ∧ z.re ≤ b₂} := hh.harmExt_tendsto' N b₁ b₂

/-! ## The fields which are good -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **O2, modes of a component field.** `F` a conformal map of the strip into `D = ℂ, ℍ, 𝔻`, not onto
`ℂ`, `p_j ∉ F(S)`, `G` free on `D`. Almost surely, for every constant `A` (so for random `A`), the field
`G ∘ F + Q log|F'| + ∑ c_j log|F - p_j| + A` has modes with the growth of the text. -/
theorem ae_modeGood {U : Window} {K : ℂ → ℂ → ℝ} (hM : S03F1.Model U K) {G : Ω → Fld U}
    (hG : S03F1.IsFree U K P G) (γ : ℝ) {F : ℂ → ℂ} (hF : Conf F quantumStrip U)
    (hC : F '' stripArea ≠ univ) (m : ℕ) (p : ℕ → ℂ) (hp : ∀ j < m, p j ∉ F '' stripArea) (c : ℕ → ℝ) :
    ∀ᵐ ω ∂P, ∀ A : ℝ, ModeGood (compFld γ F m p c A (G ω)) :=
  ae_modeGood' hM hG γ hF hC m p hp c

/-- The thick wedge of L4 on the strip (`x = log |z|`), every weight, the critical one included. -/
theorem ae_modeGood_thick (γ W : ℝ) :
    ∀ᵐ h ∂thickField γ W, ModeGood (chg γ quantumStrip Complex.exp h) := ae_modeGood_thick' γ W

/-- The bead measure `n_w` of C1 (and the disks), an infinite measure: almost everywhere. -/
theorem ae_modeGood_bead (γ c : ℝ) :
    ∀ᵐ h ∂beadMeasure γ c, ModeGood (chg γ quantumStrip Complex.exp h) := ae_modeGood_bead' γ c

end MoT.S06O2
