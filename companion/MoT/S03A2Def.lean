import MoT.S03A1BDef

/-!
# Words for the good event of the class of fields and the rule of additions (text §3.3, Lemma 3.1)

`AreaGood γ h`: the limits exist for the one field `h`. It is `S03A1B.AreaEvent`, except that the circle averages are asked for
small radii only (locally uniformly): a large circle need not lie in one disk of the cover of `Anc.LocGFF`.
`AreaWeyl γ h`: this holds for `h + u`, for all continuous `u` at once, and the area of `h + u` is `e^{γu}` times the area of `h`.
At a flat edge the event is `S03A1B.EdgeEvent`; `EdgeWeyl γ J h` is the rule.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A2

open MoT.Anc MoT.S03A1B

/-- **The good event, area**, for one field `h` on `U`. `lim`: `A_j → qArea γ h` vaguely. `bands`: "the contributions with the same
weight from bands of width `2M` around `n_j, 2n_j` tend locally to zero". `circle`: on each compact set the averages over all small
dyadic circles exist, for almost every centre. `dyadic`: the measures DMS (1.1) along dyadic circles have the same limit. -/
structure AreaGood (γ : ℝ) {U : Window} (h : Fld U) : Prop where
  lim : QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h)
  bands : ∀ (M : ℝ) (K : Set ℂ), IsCompact K → K ⊆ points U →
    Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends M (2 ^ j), ∫⁻ z in K, ENNReal.ofReal (areaDens γ h s z)) atTop (𝓝 0)
  circle : ∀ K : Set ℂ, IsCompact K → K ⊆ points U → ∀ᶠ k : ℕ in atTop, ∀ᵐ z : ℂ, z ∈ K →
    Tendsto (fun n => h (circleTest (U := U) z ((2 : ℝ) ^ k)⁻¹ n)) atTop (𝓝 (quantumCircle h z ((2 : ℝ) ^ k)⁻¹))
  dyadic : dyadicVague (points U) (localArea γ h) (qArea γ h)

/-- **The rule of additions, area**, for one field `h`: for EVERY continuous `u` on `U` the limits exist for `h + u`, and
`μ_{h+u} = e^{γu} μ_h`. -/
structure AreaWeyl (γ : ℝ) {U : Window} (h : Fld U) : Prop where
  self : AreaGood γ h
  add : ∀ u : ℂ → ℝ, ContinuousOn u (points U) → AreaGood γ (h + regular U u)
  weyl : ∀ u : ℂ → ℝ, ContinuousOn u (points U) →
    qArea γ (h + regular U u) = (qArea γ h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z))

/-- **The rule of additions, length** on the flat edge `J` of `U`: for EVERY `u` which is continuous up to the edge the limit exists for
`h + u`, and `ν_{h+u} = e^{γu/2} ν_h`. -/
structure EdgeWeyl (γ : ℝ) {U : Window} (J : Set ℝ) (h : Fld U) : Prop where
  self : EdgeEvent γ J h
  add : ∀ u : ℂ → ℝ, ContinuousOn u (points U ∪ onLine J) → EdgeEvent γ J (h + regular U u)
  weyl : ∀ u : ℂ → ℝ, ContinuousOn u (points U ∪ onLine J) →
    edgeLen γ J (h + regular U u) = (edgeLen γ J h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x))

end MoT.S03A2
