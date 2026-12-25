import MoT.S09HD
import MoT.S08G

/-!
# Piece 9h: Theorem 9.1 in the words of `SrfCut`, for the inward curve read from `0` to `∞`

Text: `paper/parts/12-inward.tex`, lines 1 to 13 and 164 to 173 ("Cut along the curve and order the marked components from zero to infinity").
The, word for word.

* `w ≥ k/2`: almost surely `coneCut` is the one component of the slit plane;
* `w < k/2`: almost surely `coneCut` is the ordered chain of the components of the gaps; the component closed last comes first.

Proof. A strip chart `G` of a component, with its limits along the ray, gives the chart `G ∘ log` from `(ℍ; 0, ∞)`; the upper edge is the left bank, and the
curve runs along both banks outwards (parts A, B, C). So every gap gives a piece, and by 8d no component is missed and none comes twice. The order of the
opening times of the left banks is the order of the closing contacts. Then 13.C0 gives `coneCut` (part D). No reflection is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09H

open Anc Anc6 Anc7 Anc8 Sk09

/-- Almost surely the inward curve has a clock, and points visited once are dense in time along it. -/
theorem ae_clock {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) :
    ∀ᵐ a ∂wpLaw k (w - 2) 0, S13C0.OnceDense (inwardCurve a) ∧ ∃ τ, Clock a τ := by
  have hp : (⟨k, w - 2, 0⟩ : Seed).good := ⟨hk0, by show -2 < w - 2; linarith⟩
  have h1 := S08C.ae_ln hp hk
  have h2 := Lib.N24_5.planeLaw_rayLaw hp
  rw [show (⟨k, w - 2, 0⟩ : Seed).rayLaw = wpLaw k (w - 2) 0 by simp [Seed.rayLaw, Seed.μ]] at h1 h2
  have h2' : PlaneLaw k (w - 2) 0 (wpLaw k (w - 2) 0) := by simpa [Seed.μ] using h2
  have h3 : ∀ᵐ a ∂wpLaw k (w - 2) 0, ∀ q : ℚ, a.X q ∈ Ioo 0 (2 * π) :=
    ae_all_iff.2 fun q => Lib.N28_1Fin.ae_interior hk0 (by linarith) h2' q
  filter_upwards [h1, h3] with a ha hX using exists_clock ha fun _ _ h => S08S1.once_dense_ray ha hX h

/-- Almost surely, for `w < k/2`, the ray has the geometry of 8d. -/
theorem ae_gapGeom {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) (hw' : w < k / 2) : ∀ᵐ a ∂wpLaw k (w - 2) 0, GapGeom a := by
  have h1 := S08C.ae_ln (p := ⟨k, w - 2, 0⟩) ⟨hk0, by show -2 < w - 2; linarith⟩ hk
  rw [show (⟨k, w - 2, 0⟩ : Seed).rayLaw = wpLaw k (w - 2) 0 by simp [Seed.rayLaw, Seed.μ]] at h1
  filter_upwards [h1, S08D.components_gaps hk0 hk hw] with a ha hg
  obtain ⟨-, h2, h3, h4⟩ := (hg a.tipLog ha.fine.cont ha.fine.exp).1 hw'
  exact ⟨ha, h2, fun x hx y hy g => (h3 x hx y hy g).2.2.2.2, h4⟩

/-- **9h, the final form in the words of `SrfCut`.** Let `(h, a)` be the cone of weight `w` with an independent ray `SLE_k(w-2)`, `k = γ²`. Almost surely
`coneCut`, for the inward curve read from `0` to `∞`, is the one component of the slit plane if `w ≥ k/2`; if `w < k/2` it is the ordered chain of the
components of the gaps, each with its field in a lens chart, the component closed last first. -/
theorem final_form {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) :
    (γ ^ 2 / 2 ≤ w → ∀ᵐ p ∂coneRay γ w,
      coneCut γ (p.1, fun _ => inwardCurve p.2) = plainBeads γ (RawChain.single (slitField γ p.2 p.1))) ∧
    (w < γ ^ 2 / 2 → ∀ᵐ p ∂coneRay γ w, ∀ C : Chain (Bead γ),
      IsChainOf SlitGap.before (fun g : SlitGap p.2 => Bead.of γ (gapField γ p.1 g)) C →
        coneCut γ (p.1, fun _ => inwardCurve p.2) = C) := by
  have hk0 : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hk : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hprob : IsProbabilityMeasure (wpLaw (γ ^ 2) (w - 2) 0) := (Lib.N73_1Fin.wp_law (ρ := w - 2) 0 hk0 (by linarith)).1
  have hc := ae_clock hk0 hk hw
  have up : ∀ {q : PlaneRay → Prop}, (∀ᵐ a ∂wpLaw (γ ^ 2) (w - 2) 0, q a) → ∀ᵐ p ∂coneRay γ w, q p.2 := fun h => by
    unfold coneRay; exact Measure.quasiMeasurePreserving_snd.ae h
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [up hc, up (S08G.noncolliding hk0 hk h).1] with p ⟨hO, τ, c⟩ ⟨h1, h2⟩
    exact thick_chain c hO γ p.1 h1 fun ψ hψ => (h2 ψ hψ).2.1
  · filter_upwards [up hc, up (ae_gapGeom hk0 hk hw h)] with p ⟨hO, τ, c⟩ G C hC
    exact thin_chain G c hO γ p.1 C hC

end MoT.S09H
