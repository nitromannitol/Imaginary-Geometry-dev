import IGBlueprint.Lib.N78_Myp

/-!
# Node 78.1, `HeadWordStep`: the values off the edge, read in the chart at the tip

`chart_lim`: the boundary values of the head chart `f₁` (`VanishStep`) are carried by the transition map `φ` to the chart `f` at the tip. The argument of `f` is that of `f₁` at `φ`
plus the turning of `φ`, and the turning tends to 0 at every real point off the edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mzb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Myp
open IGBlueprint.Lib.N78_Myp.Pic (Z)

attribute [-instance] IGBlueprint.curveTopology

theorem chart_lim {y : Curve} {E D V : Set Sph} {f₁ f : SphereMap} {φ : ℂ → ℂ} {b : ℝ → ℝ} (P : Pic y E D V f₁ f) (T : Tr E f₁ f φ b) {R : Set ℂ}
    (hVr : V ⊆ pt '' (H \ R)) {q : ℝ} {w₁ : Word} {a₁ : ℂ → ℝ} (ha₁ : Lift H (localCoord f₁) a₁) {g : ℂ → ℝ}
    (hbv : ∀ x r : ℝ, 0 < r → (∀ u ∈ H, ‖u - x‖ < r → localCoord f₁ u ∉ R) →
      Tendsto (fun u => g (localCoord f₁ u) - chi q * a₁ u - w₁.mean q u) (𝓝[H] (x : ℂ)) (𝓝 0)) :
    ∃ a : ℂ → ℝ, Lift H (localCoord f) a ∧ ∀ t ∈ Z E f,
      (b t ∉ w₁.marks → Tendsto (fun z => g (localCoord f z) - chi q * a z) (𝓝[H] (t : ℂ)) (𝓝 (w₁.heights q (b t)))) ∧
      (Tendsto a₁ (𝓝[H] (b t : ℂ)) (𝓝 0) → Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0)) := by
  have VT := T.toVal
  obtain ⟨d₁, i₁, m₁, p₁⟩ := chart_facts P.dh P.e₁
  obtain ⟨d, i, m, p⟩ := chart_facts P.vh P.e
  have hFφ : ∀ u ∈ H, localCoord f₁ (φ u) = localCoord f u := fun u hu => congrArg value (T.tr u hu)
  obtain ⟨ω, o1, o2, o3⟩ := VT.ed.exists_turn ⟨0, T.z⟩
  have hL : Lift H (localCoord f₁ ∘ φ) (fun z => a₁ (φ z) + ω z) :=
    N14_1.lift_comp_on QuantumZipper.isOpen_H QuantumZipper.isOpen_H d₁ VT.ed.diff VT.ed.maps ha₁ ⟨o1, o2⟩
  refine ⟨fun z => a₁ (φ z) + ω z, N6_4Fin.lift_congr hL fun z hz => (hFφ z hz).symm, fun t ht => ⟨fun hbm => ?_, fun h0 => ?_⟩⟩
  · have h1 := VT.opn (Or.inr ⟨t, ht, rfl⟩ : (t : ℂ) ∈ Wh (Z E f)) one_pos
    rw [ext_real] at h1
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 := (hbv (b t) r hr fun z hz hzr => ?_).comp (VT.lim t ht)
    · have h4 := ((N37_3.mean_spec q w₁).2.2 (b t) hbm).comp (VT.lim t ht)
      have h5 := (h3.add h4).sub ((o3 t ht).const_mul (chi q))
      rw [zero_add, mul_zero, sub_zero] at h5
      refine h5.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [Function.comp_apply]
      rw [hFφ u hu]
      ring
    · obtain ⟨u, ⟨-, hu⟩, rfl⟩ := h2 z (mem_ball_iff_norm.2 hzr) (show 0 < z.im from hz).le
      have hu' : u ∈ H := VT.im_pos hu hz
      rw [VT.up hu', hFφ u hu']
      obtain ⟨z', ⟨-, h5⟩, e⟩ := hVr (P.e.1.2.2.1.mapsTo ⟨u, hu', rfl⟩)
      rw [← p u hu'] at e
      rwa [← OnePoint.coe_injective e]
  · simpa using (h0.comp (VT.lim t ht)).add (o3 t ht)

end IGBlueprint.Lib.N78_Mzb
