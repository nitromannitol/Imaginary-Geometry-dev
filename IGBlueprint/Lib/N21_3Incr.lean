import IGBlueprint.Lib.N21_3Cut
import IGBlueprint.Lib.N21_3Char

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory

/-! # Node 21.3: Gaussian increments from conditional characters

IG.tex 9180-9184: "By harmonic averaging `P_t(p) = 1`, so `G_pp = G_0(p,p) − t`. Thus
`exp(iξN_t + ξ²t/2)` is a martingale for `ξ ∈ ωℤ` by `Z_{ξp}`."

The abstract step (`condExp_exp_increment`): if the conditional characters of one integrable
`f` at `G₁ ≤ G₂` are `charGaussian (mᵢ) (vᵢ)` and the variances drop by a constant,
`v₂ = v₁ − c` a.e., then

  `E[exp(i m₂) | G₁] = exp(i m₁ − c/2)`  a.e.,

i.e. the increment `m₂ − m₁` is conditionally Gaussian with variance `c` at the frequency of the
test. No measurability of the means is assumed: it is read off the characters. With
`greenCov_outside_sub` (`c = (∫ a)² (t − s)`) and `condExp_character_piecewise` this is the
printed step for tests chosen at the cut. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

theorem norm_charGaussian (m v : ℝ) : ‖charGaussian m v‖ = Real.exp (-v / 2) := by
  rw [charGaussian, Complex.norm_exp]
  congr 1
  simp [Complex.sub_re, Complex.mul_re]
  ring

theorem charGaussian_mul_exp (m v c : ℝ) :
    (Real.exp (v / 2 - c / 2) : ℂ) * charGaussian m v = Complex.exp (Complex.I * m - c / 2) := by
  rw [charGaussian, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast; ring

/-- **Gaussian increment from two conditional characters.** -/
theorem condExp_exp_increment {Ω : Type} {G₁ G₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (h12 : G₁ ≤ G₂) (h2 : G₂ ≤ mΩ) {f : Ω → ℂ}
    {m₁ m₂ v₁ v₂ : Ω → ℝ}
    (hZ₁ : P[f | G₁] =ᵐ[P] fun x => charGaussian (m₁ x) (v₁ x))
    (hZ₂ : P[f | G₂] =ᵐ[P] fun x => charGaussian (m₂ x) (v₂ x)) {c : ℝ}
    (hv : ∀ᵐ x ∂P, v₂ x = v₁ x - c) :
    P[fun x => Complex.exp (Complex.I * m₂ x) | G₁] =ᵐ[P]
      fun x => Complex.exp (Complex.I * m₁ x - c / 2) := by
  set Z₁ := P[f | G₁]
  set Z₂ := P[f | G₂]
  -- the `G₁`-measurable factor `exp(v₁/2 − c/2)`, read off `‖Z₁‖ = exp(−v₁/2)`
  set g : Ω → ℂ := fun x => ((Real.exp (-c / 2) / ‖Z₁ x‖ : ℝ) : ℂ)
  have hg : StronglyMeasurable[G₁] g :=
    (Complex.continuous_ofReal.comp_stronglyMeasurable
      ((stronglyMeasurable_const.div stronglyMeasurable_condExp.norm)))
  have hgv : ∀ᵐ x ∂P, g x = (Real.exp (v₁ x / 2 - c / 2) : ℂ) := by
    filter_upwards [hZ₁] with x hx
    simp only [g, hx, norm_charGaussian]
    congr 1
    rw [div_eq_iff (Real.exp_pos _).ne', ← Real.exp_add]
    congr 1; ring
  -- `exp(i m₂) = g · Z₂`
  have he₂ : (fun x => Complex.exp (Complex.I * m₂ x)) =ᵐ[P] fun x => g x * Z₂ x := by
    filter_upwards [hgv, hZ₂, hv] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, charGaussian, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hZ₂int : Integrable Z₂ P := integrable_condExp
  have hmeas : AEStronglyMeasurable (fun x => g x * Z₂ x) P :=
    ((hg.mono (h12.trans h2)).aestronglyMeasurable).mul
      (stronglyMeasurable_condExp.mono h2).aestronglyMeasurable
  have hint : Integrable (fun x => g x * Z₂ x) P := by
    refine Integrable.of_bound (C := 1) hmeas ?_
    filter_upwards [he₂] with x hx
    rw [← hx, Complex.norm_exp]
    simp
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (m := G₁) (μ := P)
    (ContinuousLinearMap.mul ℝ ℂ) hg.aestronglyMeasurable (g := Z₂)
    (by simpa using hint) hZ₂int
  have htower : P[Z₂ | G₁] =ᵐ[P] Z₁ := condExp_condExp_of_le h12 h2
  refine (condExp_congr_ae he₂).trans ?_
  have hpull' : P[fun x => g x * Z₂ x | G₁] =ᵐ[P] fun x => g x * P[Z₂ | G₁] x := by
    simpa using hpull
  filter_upwards [hpull', htower, hgv, hZ₁] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, hx3, hx4, charGaussian_mul_exp]

/-- **The mean increment at a test chosen at the cut.** Under the conditional characters of
`exists_charMart` (in the record filtration), for a test `φ` chosen at the cut `s` with countably
many values and a variance drop `c` from `s` to `t ≥ s` (harmonic averaging), the paired mean has
the Gaussian increment of variance `c`:
`E[exp(i M_t φ) | F_s] = exp(i M_s φ − c/2)`. -/
theorem condExp_exp_mean_increment {p : Seed} (J : Measure (PlanePair p))
    [IsProbabilityMeasure J] (M : ℝ → PlanePair p → PlaneField)
    (hM : ∀ t, ModGreenGiven J (recFilt J p.ρ t) Prod.snd (M t) fun x => x.1.outside t)
    {s t : ℝ} (hst : s ≤ t) {ι : Type} [Countable ι] {B : ι → Set (PlanePair p)}
    (hB : ∀ i, MeasurableSet[recFilt J p.ρ s] (B i)) (hcov : ∀ᵐ x ∂J, ∃ i, x ∈ B i)
    (ψ : ι → PlaneTest) (hψ : ∀ i, resonant p.r (ψ i)) (φ : PlanePair p → PlaneTest)
    (hφ : ∀ i, ∀ x ∈ B i, φ x = ψ i) {c : ℝ}
    (hv : ∀ᵐ x ∂J, greenCov (x.1.outside t) (φ x) (φ x) =
      greenCov (x.1.outside s) (φ x) (φ x) - c) :
    J[fun x => Complex.exp (Complex.I * (M t x (φ x) : ℂ)) | recFilt J p.ρ s] =ᵐ[J]
      fun x => Complex.exp (Complex.I * (M s x (φ x) : ℂ) - c / 2) := by
  have hle : recFilt J p.ρ s ≤ recFilt J p.ρ t := (recFilt J p.ρ).mono hst
  have h₁ := condExp_character_piecewise ((recFilt J p.ρ).le s) (hM s) hB hcov ψ hψ φ hφ
  have h₂ := condExp_character_piecewise ((recFilt J p.ρ).le t) (hM t)
    (fun i => hle _ (hB i)) hcov ψ hψ φ hφ
  exact condExp_exp_increment hle ((recFilt J p.ρ).le t) h₁ h₂ hv

end IGBlueprint.Lib.N21_3
