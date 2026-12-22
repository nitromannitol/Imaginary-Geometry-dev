import IGBlueprint.S27OrderData
import IGBlueprint.S04Local
import IGBlueprint.Lib.N21_3Sph
import IGBlueprint.Lib.N4_6RestartActual
import InteractingSLE.Foundations.Loewner.HullKernel

/-!
# Node 27.4: the launch after a cut

The conformal transition of a stage at a positive time, read in the chart of a two-slit domain, with its
argument and its local coordinate in the half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)

theorem add_real_mem_H {z : ℂ} {x : ℝ} (hz : z ∈ QuantumZipper.H) : z + (x : ℂ) ∈ QuantumZipper.H := by
  have h : 0 < z.im := hz
  change 0 < (z + (x : ℂ)).im
  simpa using h

theorem sub_real_mem_H {z : ℂ} {x : ℝ} (hz : z ∈ QuantumZipper.H) : z - (x : ℂ) ∈ QuantumZipper.H := by
  have h : 0 < z.im := hz
  change 0 < (z - (x : ℂ)).im
  simpa using h

/-- The disintegration kernel of an observable sits on its fibers, if the observable has a measurable
injective code. -/
theorem ae_fiber_eq_of_code {Ω Z Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableEq Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → Z} (hF : Measurable F) {c : Z → Y} (hc : Measurable c) (hi : Function.Injective c) :
    ∀ᵐ z ∂P.map F, ∀ᵐ ω ∂condDistrib id F P z, F ω = z := by
  have hdiag : MeasurableSet {q : Z × Ω | F q.2 = q.1} := by
    have h : MeasurableSet {q : Z × Ω | c (F q.2) = c q.1} :=
      measurableSet_eq_fun (hc.comp (hF.comp measurable_snd)) (hc.comp measurable_fst)
    have he : {q : Z × Ω | F q.2 = q.1} = {q : Z × Ω | c (F q.2) = c q.1} := by
      ext q
      exact ⟨fun h => congrArg c h, fun h => hi h⟩
    rwa [he]
  have hall : ∀ᵐ q ∂(P.map F) ⊗ₘ condDistrib id F P, F q.2 = q.1 := by
    rw [compProd_map_condDistrib (μ := P) hF.aemeasurable aemeasurable_id]
    exact (ae_map_iff (hF.prodMk measurable_id).aemeasurable hdiag).2 (ae_of_all _ fun _ => rfl)
  exact Measure.ae_ae_of_ae_compProd hall

/-! ### 1. Post-cut conformal transition launch `postCutLaunch` and pulled-back future `postCutSeg` -/

/-- Continuous extension of the conformal transition `τ(z) = mapOut (fillH (a.track s)) (f_ext (z + x₀)) - a.W s`
on `closure (onSphere N.outer.inside)` as a `SphereMap` sending `pt 0 ↦ pt 0`, paired with its
derivative-argument lift `α_τ(z) = a₀ (z + x₀) + (canonDerivLog (fillH (a.track s)) (f₀ (z + x₀))).im`. -/
def postCutEmbed (a : Stage) (s : ℝ≥0) (f_ext : ℂ → ℂ) (x₀ : ℝ) : SphereMap :=
  let A := InteractingSLE.fillH (a.track s)
  fun p => match p with
  | OnePoint.infty => pole
  | OnePoint.some z =>
      if z = 0 then pt 0
      else if f_ext (z + (x₀ : ℂ)) ∈ QuantumZipper.H \ A then
        pt (ConformalImage.mapOut A (f_ext (z + (x₀ : ℂ))) - (a.W s : ℂ))
      else
        pt (limUnder (𝓝[QuantumZipper.H] z) fun w =>
          ConformalImage.mapOut A (f_ext (w + (x₀ : ℂ))) - (a.W s : ℂ))

def postCutArg (a : Stage) (s : ℝ≥0) (f₀ : ℂ → ℂ) (a₀ : ℂ → ℝ) (x₀ : ℝ) (z : ℂ) : ℝ :=
  a₀ (z + (x₀ : ℂ)) + (InteractingSLE.Restart.canonDerivLog (InteractingSLE.fillH (a.track s)) (f₀ (z + (x₀ : ℂ)))).im

def postCutLaunch (w : Word) (a : Stage) (s : ℝ≥0) (f₀ f_ext : ℂ → ℂ) (a₀ : ℂ → ℝ) (x₀ : ℝ) : Launch :=
  ⟨a.reword w s, postCutEmbed a s f_ext x₀, postCutArg a s f₀ a₀ x₀⟩

/-- On `H`, `localCoord (postCutEmbed a s f_ext x₀) z = mapOut A (f₀ (z + x₀)) - a.W s = a.lchart s (f₀ (z + x₀))`
whenever `f₀` maps `H` into `H \ B ⊆ H \ A` and `EqOn f_ext f₀ H`. -/
theorem localCoord_postCutEmbed_eq {a : Stage} {s : ℝ≥0} {B : Set ℂ} {f₀ f_ext : ℂ → ℂ} {x₀ : ℝ}
    (hAB : InteractingSLE.fillH (a.track s) ⊆ B)
    (hf₀_maps : MapsTo f₀ QuantumZipper.H (QuantumZipper.H \ B))
    (hfext_eq : EqOn f_ext f₀ QuantumZipper.H)
    {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    localCoord (postCutEmbed a s f_ext x₀) z =
      ConformalImage.mapOut (InteractingSLE.fillH (a.track s)) (f₀ (z + (x₀ : ℂ))) - (a.W s : ℂ) := by
  have hz' : z + (x₀ : ℂ) ∈ QuantumZipper.H := by
    have h : 0 < z.im := hz
    change 0 < (z + (x₀ : ℂ)).im
    simpa using h
  have hz0 : z ≠ 0 := fun h => by
    have h1 : 0 < z.im := hz
    rw [h] at h1
    exact lt_irrefl (0 : ℝ) h1
  have hmem : f_ext (z + (x₀ : ℂ)) ∈ QuantumZipper.H \ InteractingSLE.fillH (a.track s) := by
    rw [hfext_eq hz']
    have hD := hf₀_maps hz'
    exact ⟨hD.1, fun h => hD.2 (hAB h)⟩
  change value (if z = 0 then pt 0
      else if f_ext (z + (x₀ : ℂ)) ∈ QuantumZipper.H \ InteractingSLE.fillH (a.track s) then
        pt (ConformalImage.mapOut (InteractingSLE.fillH (a.track s)) (f_ext (z + (x₀ : ℂ))) - (a.W s : ℂ))
      else
        pt (limUnder (𝓝[QuantumZipper.H] z) fun w =>
          ConformalImage.mapOut (InteractingSLE.fillH (a.track s)) (f_ext (w + (x₀ : ℂ))) - (a.W s : ℂ))) = _
  rw [if_neg hz0, if_pos hmem, hfext_eq hz']
  exact N21_3.value_pt _

end IGBlueprint.Lib.N27_4
