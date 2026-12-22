import IGBlueprint.Lib.ExtYuPull
import IGBlueprint.Lib.ExtYuLineLaw

/-!
# The conditional characteristic function of the pocket field at a fixed line

The formula of `ae_char_of_sideLimits` at one sample, read in a `Scene`, is the characteristic function `cfAt` of
the coupling with the driver of the curve in the pocket chart (the last clause asked by `law_of_line`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric MeasureTheory
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv logDerivFwd IsForwardSol chiC zeroGFFTestCov)
open LQGMetric (DistOn TestOn)
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart.DomainMarkov InteractingSLE.Sec7
open InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec7.Lemma71C MartChar.RealFlow

/-- The formula for the field given the union of a hull and a set, at one sample. -/
def CharAt {Ω : Type} [MeasurableSpace Ω] (κ : ℝ) {nL nR : ℕ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (h : Ω → DistOn upperHalfPlaneOpens)
    (s : ℝ≥0) (ω : Ω) (K Λ : Set ℂ) (m : ℂ → ℝ) (μ : Measure Ω) : Prop :=
  ∀ (c : Chart) (ℓ : ℂ → ℂ) (b : ℝ → ℝ) (J : Set ℝ) (G : ℂ → ℝ), c.IsConformal →
    (∃ z₀ ∈ H \ (K ∪ Λ), (c.dom : Set ℂ) = connectedComponentIn (H \ (K ∪ Λ)) z₀) →
    IsDerivLog c.1 ℓ c.dom → (∀ z ∈ c.dom, c.2.2 z = (ℓ z).im) → J.Finite → IsBoundedHarmonicExtension b J G →
    (∀ ξ : ℝ, ξ ∉ J → FacesHull κ ρL ρR W VL VR s ω (H \ (K ∪ Λ)) c b ξ ∨ FacesSet κ K Λ m c b ξ) →
    ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ c.dom →
      ∫ ω', Complex.exp (Complex.I * (h ω' φ : ℂ)) ∂μ =
        Complex.exp (Complex.I * ((∫ z, (G (c.1 z) - chiC κ * c.2.2 z) * φ z : ℝ) : ℂ)) *
          ((Real.exp (-(1 / 2) * zeroGFFTestCov c.dom φ φ) : ℝ) : ℂ)

/-- **The formula in the pocket.** -/
theorem Scene.charFun_eq_cfAt {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → HField} {κ : ℝ}
    {nL nR mL mR : ℕ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {s : ℝ≥0} {ω : Ω} {V : ℝ≥0 → Ω → ℝ} {r : Ω → ℝ≥0} {E E' Λ K : Set ℂ} {F A : ℂ → ℂ}
    (S : Scene (fun t => W t.toNNReal ω) s E (fun t => V t.toNNReal ω) (r ω) E' Λ F A)
    (hK : K = fwdHull (fun t => W t.toNNReal ω) s) {m : ℂ → ℝ}
    (hchar : CharAt κ ρL ρR W VL VR h s ω K Λ m μ) {aL : Fin nL → ℝ} {aR : Fin nR → ℝ}
    (hVL : ∀ i, VL i s ω = -rightImg (fun t => -W t.toNNReal ω) (aL i) s) (haL : ∀ i, 0 ≤ aL i)
    (hVR : ∀ j, VR j s ω = rightImg (fun t => W t.toNNReal ω) (aR j) s) (haR : ∀ j, 0 ≤ aR j)
    {pL yL : Fin mL → ℝ} {pR yR : Fin mR → ℝ}
    (hyL : ∀ i, yL i ≤ 0) (hyR : ∀ j, 0 ≤ yR j) {J₀ : Set ℝ} (hJ₀ : J₀.Finite) (hJy : forceJumpSet yL yR ⊆ J₀)
    (hm : ∀ x ∉ J₀, Tendsto (fun z => m (F z) - chiC κ * (A z).im) (𝓝[H] (x : ℂ))
      (𝓝 (forceBoundaryData κ pL pR yL yR x)))
    {ψ : HTest} (hψ : Disjoint (tsupport ψ) (fwdHull (fun t => V t.toNNReal ω) (r ω))) :
    ∫ ω', Complex.exp (Complex.I * (coordField hWin F (fun z => (A z).im) (chiC κ) (h ω') ψ : ℂ)) ∂μ =
      cfAt κ V (bheProc κ pL pR V
          (geomLW V fun _ => yL)
          (geomRW V fun _ => yR)) ψ 1 r ω := by
  subst hK
  obtain ⟨J, hJf, hJs, hJ⟩ := S.faces (ρL := ρL) (ρR := ρR) (pL := pL) (pR := pR) hVL haL hVR haR hyL hyR hJ₀ hJy hm
  set G : ℂ → ℝ := bheProc κ pL pR V
          (geomLW V fun _ => yL)
          (geomRW V fun _ => yR) ω (r ω) with hG
  have hGe := isBoundedHarmonicExtension_bheProc (κ := κ) (ρL := pL) (ρR := pR) (W := V)
          (VL := geomLW V fun _ => yL)
          (VR := geomRW V fun _ => yR) ω (r ω)
  have hGc : ContinuousOn G H := fun z hz => (hGe.1 z hz).1.continuousAt.continuousWithinAt
  have hGJ : IsBoundedHarmonicExtension (forceBoundaryData κ pL pR
      (fun i => -rightImg (fun t => -(fun t : ℝ => V t.toNNReal ω) t) (-yL i) (r ω) -
        (fun t : ℝ => V t.toNNReal ω) (r ω))
      (fun j => rightImg (fun t : ℝ => V t.toNNReal ω) (yR j) (r ω) -
        (fun t : ℝ => V t.toNNReal ω) (r ω))) J G := by
    have e1 : (fun t : ℝ => V t.toNNReal ω) (r ω : ℝ) = V (r ω) ω := by simp
    rw [e1]
    refine ⟨hGe.1, hGe.2.1, fun x hx => hGe.2.2 x fun h => hx (hJs ?_)⟩
    simp only [Real.toNNReal_coe]; exact h
  have key := S.char_transport (μ := μ) (h := h) (κ := κ) hGc
    (hchar _ _ _ _ _ S.isConformal_chart (by rw [S.dom_chart]; exact S.image_eq_component) S.isDerivLog_chart
      (fun z _ => lift_chart z) hJf hGJ hJ) hψ
  rw [key]
  unfold cfAt
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.ExtYu
