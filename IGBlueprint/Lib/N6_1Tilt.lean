import IGBlueprint.Lib.N6_1Assembly
import IGBlueprint.Lib.N6_1Map
import IGBlueprint.Lib.N6_1Gir

/-!
# Node 6.1: the density bound from a tilted run

If the stopped law of `w` is the image of a probability `P` by a measurable map `f`, and the stopped
law of `v` is the image by the same map of the tilted measure `Z · P`, with `Z` a probability
density, positive a.s., with `E Z² ≤ e^b`, then `DensityBound` holds (`densityBound_of_tilt`, via
`map_density`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint InteractingSLE InteractingSLE.Girsanov

theorem densityBound_of_tilt {q : ℝ} {b : Boxes → Word → Word → ℝ → ℝ} {L : Boxes} {w v : Word}
    {δ : ℝ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZm : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∫ ω, Z ω ∂P = 1)
    (hZ2 : Integrable (fun ω => Z ω ^ 2) P) (hZb : ∫ ω, Z ω ^ 2 ∂P ≤ Real.exp (b L w v δ))
    (hZpos : ∀ᵐ ω ∂P, 0 < Z ω) {f : Ω → Curve} (hf : Measurable f)
    (hw : L.stopped q w = P.map f) (hv : L.stopped q v = (weight P Z).map f) :
    DensityBound q b L w v δ := by
  obtain ⟨ρ, -, hρ0, hρi, hρ2, hρ1, hρpos, hρeq, hρb⟩ := map_density P hZm hZ0 hZ1 hZ2 hZpos hf
  unfold DensityBound
  rw [hw, hv]
  exact ⟨ρ, hρ0, inferInstance, hρi, hρ2, hρ1, hρpos, hρeq,
    hρb.trans hZb⟩

/-- **The Girsanov setup** of item 1 with energy bound `e`: a run of `w` on a filtered probability
space with a Brownian motion `B`, a progressive drift `θ` of energy at most `e` on every path, and
the stopped curve `f`, with the stopped law of `w` the law of `f`, such that under every tilt `Z · P`
making `B + ∫ θ` a Brownian motion of the filtration, the law of `f` is the stopped law of `v`. -/
def GirsanovSetup (q : ℝ) (L : Boxes) (w v : Word) (e : ℝ) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (𝓕 : MeasureTheory.Filtration NNReal mΩ) (B θ : NNReal → Ω → ℝ) (f : Ω → Curve),
    IsFilteredBrownianReal 𝓕 B P ∧ (∀ᵐ ω ∂P, Continuous fun t => B t ω) ∧
    IsStronglyProgressive 𝓕 θ ∧ IsRiemannRegular P θ ∧
    (∀ ω (t : ℝ), IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω ^ 2) volume 0 t) ∧
    (∀ ω t, quadInt θ t ω ≤ e) ∧ Measurable f ∧ L.stopped q w = P.map f ∧
    ∀ Z : Ω → ℝ, Measurable Z → (∀ ω, 0 ≤ Z ω) → ∫ ω, Z ω ∂P = 1 → (∀ᵐ ω ∂P, 0 < Z ω) →
      IsFilteredBrownianReal 𝓕 (girsanovProcess B θ) (weight P Z) →
      L.stopped q v = (weight P Z).map f

theorem densityBound_of_setup {q : ℝ} {b : Boxes → Word → Word → ℝ → ℝ} {L : Boxes}
    {w v : Word} {δ : ℝ} (h : GirsanovSetup q L w v (b L w v δ)) : DensityBound q b L w v δ := by
  obtain ⟨Ω, mΩ, P, hP, 𝓕, B, θ, f, hBF, hBc, hθ, hreg, hint, hE, hf, hw, hv⟩ := h
  obtain ⟨Z, hZm, hZ0, -, hZ1, hZ2, hZb, hZpos, hZB⟩ :=
    girsanov_energy hBF hBc hθ hreg hint hE
  exact densityBound_of_tilt P hZm hZ0 hZ1 hZ2 hZb hZpos hf hw (hv Z hZm hZ0 hZ1 hZpos hZB)

/-- **Node 6.1 from the Girsanov setup** and an energy bound `b ≤ K δ²` for limited words. -/
theorem n6_1_of_setup (q : ℝ) (b : Boxes → Word → Word → ℝ → ℝ)
    (hset : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      GirsanovSetup q L w v (b L w v δ))
    (hb : ∀ (n : ℕ) (B : ℝ), 0 < B → ∃ K : ℝ, 0 ≤ K ∧ ∀ (L : Boxes) (w v : Word) (δ : ℝ),
      L.comparison w v δ → w.limited n B → v.limited n B → b L w v δ ≤ K * δ ^ 2) :
    (∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped q w) (L.stopped q v)) ∧
    ∀ (n : ℕ) (B : ℝ), 0 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ → w.limited n B → v.limited n B →
        tv (L.stopped q w) (L.stopped q v) ≤ C*δ :=
  n6_1_of_density q b (fun L w v δ h => densityBound_of_setup (hset L w v δ h)) hb

end IGBlueprint.Lib.N6_1
