import MoT.Sk04Join

/-!
# Section 4, the running text, part 2: one bead, one sphere (`06-levels.tex` lines 265 to 425 and 495 to 556)

The excursion, its symmetries, the tails (4.8), the laws of given size. Existence, disintegration and the given sizes themselves are in
`SrfOpen.lean` (`GEN.diskAt_spec`, `GEN.sphereAt_spec`, `GEN.diskField_disintegration`, `GEN.sphereField_disintegration`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **The two descriptions of the excursion**, `eq:excursion`. The measure is defined in `SrfLaws` by its maximum; here is the first-hit
description, for the radial path and the lateral field together: the mass of `{H ≥ r}` is `exp(-2cr/v)`, and seen from the first hit of `r` the path
is `r - R^{v,c}` before, and Brownian motion from `r` with drift `-c` after, independent. -/
theorem anc_4_text_excursion {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : Lat U G v) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    maxInt v c (Ici r) = ENNReal.ofReal (Real.exp (-(2 * c * r / v))) ∧
    HasLawOn (((fieldSample U G).prod (maxInt v c)).restrict {q | r ≤ q.2})
      (fun q => seenFrom (fun x => q.2 + hat v c q.1.1 x) q.1.2 (firstTime (fun x => q.2 + hat v c q.1.1 x) r) 0)
      (ENNReal.ofReal (Real.exp (-(2 * c * r / v))) • (fieldSample U G).map fun p => (toR (firstDown v c r p.1), p.2)) :=
  MoT.Sk04.excursion hv hc r

/-- **Symmetries of the bead**: "End reversal, interchanging banks as required for a conformal reversal, preserves `n_w` ... Reflection alone also
preserves it." `S_b` ("adding `b` to a field") multiplies it by `e^{cb}`. For the sphere: reversal, rotation, reflection; `S_b` gives `e^{2cb}`. -/
theorem anc_4_text_beadSymm {γ c : ℝ} (hγ : γ ∈ Ioo 0 2) (hc : 0 < c) :
    HasLawOn (beadMeasure γ c) (chg γ hWin fun z => -1 / z) (beadMeasure γ c) ∧
    HasLawOn (beadMeasure γ c) flipFld (beadMeasure γ c) ∧
    (∀ b : ℝ, (beadMeasure γ c).map (fun h => shift h b) = ENNReal.ofReal (Real.exp (c * b)) • beadMeasure γ c) ∧
    ∀ W : ℝ, 0 < W →
      HasLawOn (sphereField γ W) (fun h => chg γ deletedPlane (fun z => 1 / z) (restrictField deletedPlane h))
        ((sphereField γ W).map (restrictField deletedPlane)) ∧
      HasLawOn (sphereField γ W) (S03F1.conjFld ⊤) (sphereField γ W) ∧
      (∀ a : ℂ, ‖a‖ = 1 → HasLawOn (sphereField γ W) (chg γ ⊤ (mulChart a)) (sphereField γ W)) ∧
      ∀ b : ℝ, (sphereField γ W).map (fun h => shift h b) = ENNReal.ofReal (Real.exp (W / γ * b)) • sphereField γ W :=
  MoT.Sk04.beadSymm hγ hc

/-- **The tails**, `eq:tails`: `n(D > z) = K_D z^{-c/λ_D}`, `K_D = E D₀^{c/λ_D} ∈ (0,∞)`, `D₀` under the law with maximum `0`. For the length of a bank and for the
perimeter (`λ = γ/2`), `0 < c < 2/γ`; for the area (`λ = γ`), `0 < c < γ/2`; for the lifetime of the Bessel clock (`λ = γ`), all `c > 0`. The text has the thin
beads, `c = γ/2 - w/γ`; the longer range for lengths contains the disk of weight two. "The two bank constants coincide by symmetry."
"Area, each bank length and the lifetime are positive and finite almost everywhere", for all `c > 0`. -/
theorem anc_4_text_tails {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ c ∈ Ioo 0 (2 / γ), ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∀ s : Side, ∫⁻ h, bankTotal γ h s ^ (2 * c / γ) ∂maxZero γ c = K ∧
      ∀ z : ℝ, 0 < z → beadMeasure γ c {h | ENNReal.ofReal z < bankTotal γ h s} = K * ENNReal.ofReal (z ^ (-(2 * c / γ)))) ∧
    (∀ c ∈ Ioo 0 (2 / γ), ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧
      ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ (2 * c / γ) ∂maxZero γ c = K ∧
      ∀ z : ℝ, 0 < z → beadMeasure γ c {h | ENNReal.ofReal z < bankTotal γ h .left + bankTotal γ h .right} =
        K * ENNReal.ofReal (z ^ (-(2 * c / γ)))) ∧
    (∀ c ∈ Ioo 0 (γ / 2), ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∫⁻ h, qArea γ h univ ^ (c / γ) ∂maxZero γ c = K ∧
      ∀ z : ℝ, 0 < z → beadMeasure γ c {h | ENNReal.ofReal z < qArea γ h univ} = K * ENNReal.ofReal (z ^ (-(c / γ)))) ∧
    (∀ c : ℝ, 0 < c → ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∫⁻ b, lifetime γ c (b, 0) ^ (c / γ) ∂twoSided = K ∧
      ∀ z : ℝ, 0 < z → twoSided.prod (maxInt 2 c) {q | ENNReal.ofReal z < lifetime γ c q} =
        K * ENNReal.ofReal (z ^ (-(c / γ)))) ∧
    ∀ c : ℝ, 0 < c → (∀ᵐ h ∂beadMeasure γ c, 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧
        ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) ∧
      ∀ᵐ q ∂twoSided.prod (maxInt 2 c), 0 < lifetime γ c q ∧ lifetime γ c q < ⊤ :=
  MoT.Sk04.tails hγ

/-- **Disks of given perimeter, exactly**, `eq:diskexact`: the perimeter has the density `a E P₀^a l^{-a-1} dl`, `a = 2c/γ`; `P₀` has all moments of order
`q < 4/k`; the law of perimeter `l` is the law of perimeter one plus the constant `(2/γ) log l`. The ordinary disk is `W = 2`, `a = 4/k - 1`. -/
theorem anc_4_text_disk {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 < W) :
    (∀ q ∈ Ioo 0 (4 / γ ^ 2), 0 < ∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ q ∂maxZero γ (wedgeDrift γ W) ∧
      ∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ q ∂maxZero γ (wedgeDrift γ W) < ⊤) ∧
    (W < 2 + γ ^ 2 / 2 → diskField γ W = ((volume.restrict (Ioi 0)).withDensity fun l =>
      (∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ (2 * wedgeDrift γ W / γ) ∂maxZero γ (wedgeDrift γ W)) *
        ENNReal.ofReal (2 * wedgeDrift γ W / γ * l ^ (-(2 * wedgeDrift γ W / γ) - 1))).bind (diskAt γ W)) ∧
    ∀ l : ℝ, 0 < l → diskAt γ W l = (diskAt γ W 1).map fun h => shift h (2 / γ * Real.log l) :=
  MoT.Sk04.disk hγ hW

/-- **Spheres of given area, exactly**: "The sphere area has the same density with `A₀` in place of `P₀`", `a = 2c/γ = W/k`. The ordinary sphere is
`W = 4 - k`, `a = 4/k - 1`. The area is positive and finite for all `W > 0`. -/
theorem anc_4_text_sphere {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    (∀ᵐ h ∂sphereField γ W, 0 < planeArea γ h univ ∧ planeArea γ h univ < ⊤) ∧
    (∀ q ∈ Ioo 0 (4 / γ ^ 2), 0 < ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂maxZeroC γ (coneDrift γ W) ∧
      ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂maxZeroC γ (coneDrift γ W) < ⊤) ∧
    (W < 4 → sphereField γ W = ((volume.restrict (Ioi 0)).withDensity fun A =>
      (∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ (2 * coneDrift γ W / γ) ∂maxZeroC γ (coneDrift γ W)) *
        ENNReal.ofReal (2 * coneDrift γ W / γ * A ^ (-(2 * coneDrift γ W / γ) - 1))).bind (sphereAt γ W)) ∧
    ∀ A : ℝ, 0 < A → sphereAt γ W A = (sphereAt γ W 1).map fun h => shift h (γ⁻¹ * Real.log A) :=
  MoT.Sk04.sphere hγ hW

end MoT.Anc
