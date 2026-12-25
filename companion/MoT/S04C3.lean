import IGBlueprint.S76WeldingData
import MoT.S04C3I

/-!
# 4.C3: disks of given perimeter and spheres of given area (text 06-levels 404 to 498)

* `disk` (4.C3a): disks of given perimeter, the exact disintegration of the disk measure. Type of `S04C3.disk_aux`.
* `sphere` (4.C3b): spheres of given area; the area is positive and finite, moments up to order one. Type of `S04C3.sphere_aux`.
* `moments` (4.C3o): moments of order between `1` and `4/k`. Type of `S04C3.moments_aux`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C3

/-- **4.C3a, disks of given perimeter** (`eq:diskexact`). -/
theorem disk : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 < W),
    (∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ (2 * wedgeDrift γ W / γ) ∂Anc.maxZero γ (wedgeDrift γ W) < ⊤ →
      (∀ l : ℝ, 0 < l → IsProbabilityMeasure (diskAt γ W l) ∧ ∀ᵐ h ∂diskAt γ W l, perimeter γ h = l) ∧
      AEMeasurable (diskAt γ W) (volume.restrict (Ioi 0)) ∧
      diskField γ W = ((volume.restrict (Ioi 0)).withDensity fun l =>
        (∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ (2 * wedgeDrift γ W / γ) ∂Anc.maxZero γ (wedgeDrift γ W)) *
          ENNReal.ofReal (2 * wedgeDrift γ W / γ * l ^ (-(2 * wedgeDrift γ W / γ) - 1))).bind (diskAt γ W)) ∧
    ∀ l : ℝ, 0 < l → diskAt γ W l = (diskAt γ W 1).map fun h => shift h (2 / γ * Real.log l) := fun {_} hγ {_} hW => disk_aux hγ hW

/-- **4.C3b, spheres of given area.** -/
theorem sphere : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W),
    (∀ᵐ h ∂sphereField γ W, 0 < planeArea γ h univ ∧ planeArea γ h univ < ⊤) ∧
    (∀ᵐ h ∂Anc.maxZeroC γ (coneDrift γ W), 0 < planeArea γ h univ ∧ planeArea γ h univ < ⊤) ∧
    (∀ q ∈ Ioc (0 : ℝ) 1, 0 < ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂Anc.maxZeroC γ (coneDrift γ W) ∧
      ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂Anc.maxZeroC γ (coneDrift γ W) < ⊤) ∧
    (∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ (2 * coneDrift γ W / γ) ∂Anc.maxZeroC γ (coneDrift γ W) < ⊤ →
      (∀ A : ℝ, 0 < A → IsProbabilityMeasure (sphereAt γ W A) ∧ ∀ᵐ h ∂sphereAt γ W A, sphereArea γ h = A) ∧
      AEMeasurable (sphereAt γ W) (volume.restrict (Ioi 0)) ∧
      sphereField γ W = ((volume.restrict (Ioi 0)).withDensity fun A =>
        (∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ (2 * coneDrift γ W / γ) ∂Anc.maxZeroC γ (coneDrift γ W)) *
          ENNReal.ofReal (2 * coneDrift γ W / γ * A ^ (-(2 * coneDrift γ W / γ) - 1))).bind (sphereAt γ W)) ∧
    ∀ A : ℝ, 0 < A → sphereAt γ W A = (sphereAt γ W 1).map fun h => shift h (γ⁻¹ * Real.log A) := fun {_} hγ {_} hW => sphere_aux hγ hW

/-- **4.C3o, moments of order between `1` and `4/k`** for the banks, the perimeter and the area of the sphere. -/
theorem moments : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) {q : ℝ} (hq : 1 < q) (hq' : q < 4 / γ ^ 2),
    (∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∀ s : Side, ∫⁻ h, bankTotal γ h s ^ q ∂Anc.maxZero γ c = K) ∧
    (0 < ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c ∧
      ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c < ⊤) ∧
    0 < ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂Anc.maxZeroC γ c ∧
      ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂Anc.maxZeroC γ c < ⊤ := fun {_} hγ {_} hc {_} hq hq' => moments_aux hγ hc hq hq'

end MoT.S04C3
