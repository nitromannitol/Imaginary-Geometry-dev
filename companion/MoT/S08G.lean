import MoT.S08GK
import MoT.S08GL
import MoT.S08DB
import MoT.S08GH

/-!
# Piece 8g : the case `w ≥ k/2`, without collisions

Text: `paper/parts/11-geometry.tex`, last paragraph of "Two translates in the disk problem" ("For `w ≥ k/2` there is just one component
with marks zero and infinity ..."), and the last paragraph of "The observation filtrations".
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped NNReal Real

namespace MoT.S08G
open Anc7 Anc8

/-- **8g, the noncolliding case.** Let `a` be the whole-plane ray `SLE_k(w-2)` from `0` to `∞`, `0 < k < 4`, `w ≥ k/2`; the inward ray is
`1 / a.η`. Almost surely the slit plane has a strip chart `ψ` with `-∞ ↦ 0`, `+∞ ↦ ∞`, and for each such chart:
1. `ψ` is bounded on `{x ≤ c}` for each `c`;
2. there are wall coordinates `x₁`, `x₂`; and for each such pair `m = max x₁ x₂` runs continuously and strictly through the line;
3. for each inward time `v` the chart `F = Φ_{-v}⁻¹ ∘ ψ` in the current disk has the properties of `CutChart`: its image is the disk without
   the future ray and zero; what is drawn by the time `v` is on the circle and the rest on the future ray; cut at `m v` it has the free end
   of Lemma 6.2 at the force.
For each deterministic time `v` the chart cut at `m v` is a Borel function of the marked driver at the inward times `≥ v` (the reverse
times `≤ -v`), jointly with the point of the strip. The plan asserts this for `v = 0`. -/
theorem noncolliding {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : k / 2 ≤ w) :
    (∀ᵐ a ∂wpLaw k (w - 2) 0, (∃ ψ, SlitChart a ψ) ∧ ∀ ψ, SlitChart a ψ →
      (∀ c : ℝ, Bornology.IsBounded (ψ '' {z ∈ S | z.re ≤ c})) ∧
      (∃ x₁ x₂, Walls a ψ x₁ x₂) ∧
      ∀ x₁ x₂, Walls a ψ x₁ x₂ → Descends (fun s => max (x₁ s) (x₂ s)) ∧ ∀ v, ∃ F, CutChart a ψ x₁ x₂ v F) ∧
    ∀ v : ℝ, ∃ G : PlaneRay × ℂ → ℂ, Measurable[(drivenBy (-v)).prod (borel ℂ)] G ∧
      ∀ᵐ a ∂wpLaw k (w - 2) 0, ∀ ψ x₁ x₂ F, SlitChart a ψ → Walls a ψ x₁ x₂ → CutChart a ψ x₁ x₂ v F →
        ∀ z ∈ S, F (z + (max (x₁ v) (x₂ v) : ℝ)) = G (a, z) := by
  have hp : (⟨k, w - 2, 0⟩ : Seed).good := ⟨hk0, by show -2 < w - 2; linarith⟩
  have hlaw : (⟨k, w - 2, 0⟩ : Seed).rayLaw = wpLaw k (w - 2) 0 := by simp [Seed.rayLaw, Seed.μ]
  have hfree : ∀ᵐ a ∂wpLaw k (w - 2) 0, Free a := by
    rw [← hlaw]
    filter_upwards [S08C.ae_ln hp hk, S08D.ae_none hp hk (by show k / 2 - 2 ≤ w - 2; linarith)] with a h1 h2 using ⟨h1, h2⟩
  refine ⟨hfree.mono fun a h => half_one h, fun v => ?_⟩
  obtain ⟨G, hG, hGv⟩ := @exists_borel PlaneRay (drivenBy (-v)) (fun a => tipR v a) (fun a => rayForce a (-v)) (meas_tipR v) (meas_force v)
  refine ⟨G, hG, hfree.mono fun a h ψ x₁ x₂ F _ hw hF z hz => ?_⟩
  exact hGv a _ (by rw [tipR_eq h v]; exact cut_of h hw hF) z hz

end MoT.S08G
