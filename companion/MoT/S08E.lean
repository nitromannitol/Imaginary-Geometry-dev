import MoT.S08EG

/-!
# Piece 8e : the component in the current disk

Text: `paper/parts/11-geometry.tex`, Lemma 8.1 (`l:access`) and the lines after its proof.
The words are those of the numbered statement `Anc_8_1` (`Anc8.LensChart`, `Anc8.Consecutive`, `Anc6.FreeEnd`), so that the numbered statement is a special case.
The gap is given by two consecutive contacts of the ray with its translate, as in 8d.

`component_in_disk` is the statement; `closing_wall` is its last item, (5) of the plan, which the numbered statement does not write out.

Difference from the plan: `w < k/2` is not needed (for `w ≥ k/2` there are no contacts, and the statement is empty).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S08E

open Anc7 Anc8

/-- **8e, the component in the current disk.** Let `a` be the whole-plane ray `SLE_k(w-2)`, `0 < k < 4`, `w > 0`, `l` a continuous
injective lift, and `(sᵢ, uᵢ)`, `i = 0, 1`, two consecutive contacts, `vᵢ = max sᵢ uᵢ`. Almost surely, for all of these: `s₁ ≠ u₁`; the
component has strip charts; and for each strip chart `Ψ` with wall coordinates `x₁`, `x₂` and each cut `v` with `v₀ < v < v₁` there is
`F : S → 𝔻` with `Φ_{-v} ∘ F = exp ∘ Ψ` and
1. there is no collision in `(v, v₁)`, there is one at `v₁`; `F(S)` is a component of the disk minus the future arc through `v₁`,
   does not contain `0`, and is in the domain of `0` at each earlier time;
2. at a wall point of time `≤ v` the chart `F` has a limit on the circle, at one of time `s > v` the limit is the point of the future arc
   at time `s`, which is in the open disk; the future arc is simple up to `v₁`;
3. beyond the larger coordinate `m(v)` both walls are on the circle, free of the tip and the force, `+∞` is the force, and `F` extends
   conformally across `+∞` in the coordinate `e^{-z}` (`FreeEnd`);
4. the end `-∞` is the point of the future arc at time `v₁`, as a limit in the closed disk.
Moreover `m` is a decreasing homeomorphism of `(v₀, v₁)` onto `ℝ`. -/
theorem component_in_disk {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) :
    ∀ᵐ a ∂wpLaw k (w - 2) 0, ∀ l : ℝ → ℂ, Continuous l → Function.Injective l →
      (∀ t, Complex.exp (l t) = a.η t) → ∀ s₀ u₀ s₁ u₁, Consecutive l s₀ u₀ s₁ u₁ →
      s₁ ≠ u₁ ∧ (∃ Ψ x₁ x₂, LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂) ∧
      ∀ Ψ x₁ x₂, LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂ →
        (∀ v ∈ Ioo (max s₀ u₀) (max s₁ u₁),
          let r := a.inward v
          let rest : ℝ → ℝ≥0 := fun s => (s - v).toNNReal
          ∃ F : ℂ → ℂ,
            (∀ z ∈ S, F z ∈ D ∧ rayChart a (-v) (F z) = Complex.exp (Ψ z)) ∧
            ((∀ s ∈ Ioo v (max s₁ u₁), s ∉ collisions a) ∧ max s₁ u₁ ∈ collisions a ∧
              IsComp (D \ r.tip '' Icc 0 (rest (max s₁ u₁))) (F '' S) ∧ (0 : ℂ) ∉ F '' S ∧
              ∀ s ∈ Ioo v (max s₁ u₁), F '' S ⊆ r.dom (rest s)) ∧
            ((∀ s ∈ Ioo s₀ s₁, (s ≤ v → ∃ ζ ∈ circle, Tendsto F (edge (x₁ s) 0) (𝓝 ζ)) ∧
                (v < s → Tendsto F (edge (x₁ s) 0) (𝓝 (r.tip (rest s))))) ∧
              (∀ u ∈ Ioo u₀ u₁, (u ≤ v → ∃ ζ ∈ circle, Tendsto F (edge (x₂ u) π) (𝓝 ζ)) ∧
                (v < u → Tendsto F (edge (x₂ u) π) (𝓝 (r.tip (rest u))))) ∧
              (∀ s ∈ Ioo v (max s₁ u₁), r.tip (rest s) ∈ D) ∧
              InjOn (fun s => r.tip (rest s)) (Ico v (max s₁ u₁))) ∧
            Anc6.FreeEnd .disk (fun z => F (z + cutCoord x₁ x₂ s₁ u₁ v))
              (rayTip a (-v)) (rayForce a (-v)) ∧
            Tendsto F endNeg (𝓝 (r.tip (rest (max s₁ u₁))))) ∧
        Runs (cutCoord x₁ x₂ s₁ u₁) (max s₀ u₀) (max s₁ u₁) := by
  have hae := S08C.ae_ln (p := ⟨k, w - 2, 0⟩) ⟨hk0, by show -2 < w - 2; linarith⟩ hk
  rw [show Seed.rayLaw ⟨k, w - 2, 0⟩ = wpLaw k (w - 2) 0 by simp [Seed.rayLaw, Seed.μ]] at hae
  filter_upwards [hae] with a h l hl _ he s₀ u₀ s₁ u₁ c
  have hcol : collisions a = S08C.repeatTimes a.η := (S08C.repeatTimes_eq h).symm
  refine ⟨(S08C.pair_ne h hl he c.second).symm, exists_lensChart h hl he c.first c.second (gap_of_consecutive h hl he c).2,
    fun Ψ x₁ x₂ ch => ⟨fun v hv => ?_, runs_cut ch.run₁ ch.run₂⟩⟩
  have C : Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ v := ⟨h, hl, he, c, ch, hv⟩
  obtain ⟨F, h1, h2, h3, h4⟩ := C.exists_F
  have B : Chart a Ψ v F := ⟨h1, h2, h3, h4⟩
  refine ⟨F, fun z hz => ⟨h3 hz, B.rayChart_val hz⟩, ⟨fun s hs => ?_, ?_, B.isComp C, B.zero_notMem C, fun s hs => B.sub_dom C hs⟩,
    ⟨fun s hs => ⟨fun hsv => ?_, B.low_tip C hs⟩, fun u hu => ⟨fun huv => ?_, B.up_tip C hu⟩, fun s hs => C.tip_mem hs, ?_⟩,
    B.freeEnd C, B.neg C⟩
  · rw [hcol]; exact C.gap.free s ⟨hv.1.trans hs.1, hs.2⟩
  · rw [hcol]; exact C.gap.right
  · obtain ⟨ζ, e1, -, e2⟩ := B.low_circle C hs hsv
    exact ⟨ζ, e1, e2⟩
  · obtain ⟨ζ, e1, -, e2⟩ := B.up_circle C hu huv
    exact ⟨ζ, e1, e2⟩
  · intro s hs s' hs' hst
    have e : a.η s = a.η s' := OnePoint.coe_injective
      ((C.inv_tip hs.1).symm.trans ((congrArg (fun ζ => a.inv v (pt ζ)) hst).trans (C.inv_tip hs'.1)))
    rcases lt_trichotomy s s' with hlt | heq | hlt
    · exact absurd e (C.fresh ⟨hv.1.trans_le hs'.1, hs'.2⟩ hlt)
    · exact heq
    · exact absurd e.symm (C.fresh ⟨hv.1.trans_le hs.1, hs.2⟩ hlt)

end MoT.S08E
