import IGBlueprint.Lib.N4_1GapFlat
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N30_2Trace

/-! # Node 4.1, fact 7: the ends of the edge of a cap are not tangential

`edge_left`, `edge_right`: the edge of a valid cap tends to its end point inside the half plane and in a
direction whose angle is in `(0, π)`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N4_1Field

open IGBlueprint IGBlueprint.Lib.N4_1

/-- Points above the axis along a path with a derivative that is not real: the angles converge. -/
theorem angle_limit {γ : ℝ → ℂ} {L : Filter ℝ} [L.NeBot] {c D : ℂ} {ρ : ℝ → ℝ} (hc : c.im = 0)
    (hρ : ∀ᶠ u in L, 0 < ρ u) (hD : D.im ≠ 0)
    (hd : Tendsto (fun u => ((ρ u)⁻¹ : ℝ) • (γ u - c)) L (𝓝 D)) (hu : ∀ᶠ u in L, 0 < (γ u).im) :
    ∃ θ ∈ Ioo 0 π, Tendsto (fun u => arg (γ u - c)) L (𝓝 θ) := by
  have h0 : 0 ≤ D.im := by
    refine ge_of_tendsto ((Complex.continuous_im.tendsto D).comp hd) ?_
    filter_upwards [hρ, hu] with u h1 h2
    simp only [Function.comp_apply, real_smul, im_ofReal_mul, sub_im, hc, sub_zero]
    positivity
  have h1 : 0 < D.im := h0.lt_of_ne hD.symm
  refine ⟨arg D, ⟨?_, arg_lt_pi_iff.2 (Or.inr hD)⟩, ?_⟩
  · refine (arg_nonneg_iff.2 h0).lt_of_ne fun h => hD ?_
    exact (arg_eq_zero_iff.1 h.symm).2
  · have h2 := (continuousAt_arg (x := D) (Or.inr hD)).tendsto.comp hd
    refine h2.congr' ?_
    filter_upwards [hρ] with u h3
    simp only [Function.comp_apply, real_smul]
    exact arg_real_mul _ (inv_pos.2 h3)

variable {C : Cap}

theorem edge_curve (hC : C.valid) : ∃ γ : ℝ → ℂ, ContinuousOn γ unitInterval ∧
    γ 0 = C.l ∧ γ 1 = C.r ∧ (∀ u ∈ Ioo (0 : ℝ) 1, 0 < (γ u).im ∧ pt (γ u) ∈ C.edge.trace) ∧
    (derivWithin γ unitInterval 0).im ≠ 0 ∧ (derivWithin γ unitInterval 1).im ≠ 0 := by
  obtain ⟨-, -, ⟨⟨-, ho, -, -⟩, γ, hγ, hinj, he, -, h0, h1⟩, hs, hf, -⟩ := id hC
  have hc : ContinuousOn (pt ∘ γ) unitInterval := OnePoint.continuous_coe.comp_continuousOn hγ
  have hfin : (Curve.ofFun (pt ∘ γ)).finish = pt (γ 1) := by
    show (Curve.ofRaw _).finish = _
    rw [N4_3Rep.finish_ofRaw]
    exact N1_2.ofFun_spec hc 1
  have e0 : γ 0 = C.l := by
    rw [he, N4_3Rep.start_ofFun hc] at hs
    exact N4_1Gap.pt_inj hs
  have e1 : γ 1 = C.r := by
    rw [he, hfin] at hf
    exact N4_1Gap.pt_inj hf
  refine ⟨γ, hγ, e0, e1, fun u hu => ?_, h0, h1⟩
  have hu' : u ∈ unitInterval := Ioo_subset_Icc_self hu
  have htr : pt (γ u) ∈ C.edge.trace := by
    rw [he, N30_2Trace.trace_ofFun hc]
    exact ⟨u, hu', rfl⟩
  refine ⟨?_, htr⟩
  obtain ⟨t, ht, hte⟩ := htr
  rcases ht.1.eq_or_lt with h | h
  · subst h
    have h2 : pt (γ u) = pt (γ 0) := by rw [← hte, e0]; exact hs
    exact absurd (hinj hu' (left_mem_Icc.2 zero_le_one) (N4_1Gap.pt_inj h2)) hu.1.ne'
  rcases ht.2.eq_or_lt with h' | h'
  · subst h'
    have h2 : pt (γ u) = pt (γ 1) := by rw [← hte, e1]; exact hf
    exact absurd (hinj hu' (right_mem_Icc.2 zero_le_one) (N4_1Gap.pt_inj h2)) hu.2.ne
  · obtain ⟨z, hz, hzx⟩ := ho ⟨t, ⟨h, h'⟩, hte⟩
    rw [← N4_1Gap.pt_inj hzx]
    exact hz

/-- An approach to the real point `c` along the edge. -/
def EdgePath (C : Cap) (c : ℝ) : Prop :=
  ∃ (L : Filter ℝ) (p : ℝ → ℂ) (θ : ℝ), L.NeBot ∧ θ ∈ Ioo 0 π ∧
    Tendsto p L (𝓝[QuantumZipper.H] (c : ℂ)) ∧ Tendsto (fun u => arg (p u - c)) L (𝓝 θ) ∧
      ∀ᶠ u in L, pt (p u) ∈ C.edge.trace

theorem edge_left (hC : C.valid) : EdgePath C C.l := by
  obtain ⟨γ, hγ, e0, -, hin, h0, -⟩ := edge_curve hC
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[unitInterval \ {0}] 0 :=
    nhdsWithin_le_iff.2 (mem_of_superset hev fun u hu => ⟨Ioo_subset_Icc_self hu, hu.1.ne'⟩)
  have hdd : DifferentiableWithinAt ℝ γ unitInterval 0 := by
    by_contra h
    rw [derivWithin_zero_of_not_differentiableWithinAt h] at h0
    exact h0 rfl
  have h1 := (hasDerivWithinAt_iff_tendsto_slope.1 hdd.hasDerivWithinAt).mono_left hle
  obtain ⟨θ, hθ, h2⟩ := angle_limit (γ := γ) (L := 𝓝[>] (0 : ℝ)) (c := (C.l : ℂ)) (ρ := id) (by simp)
    self_mem_nhdsWithin h0 (h1.congr fun u => by simp [slope, e0]) (hev.mono fun u hu => (hin u hu).1)
  refine ⟨𝓝[>] 0, γ, θ, inferInstance, hθ, tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun u hu =>
    (hin u hu).1⟩, h2, hev.mono fun u hu => (hin u hu).2⟩
  have h3 := (hγ 0 (left_mem_Icc.2 zero_le_one)).tendsto
  rw [e0] at h3
  exact h3.mono_left (hle.trans (nhdsWithin_mono _ sdiff_subset))

theorem edge_right (hC : C.valid) : EdgePath C C.r := by
  obtain ⟨γ, hγ, -, e1, hin, -, h0⟩ := edge_curve hC
  have hev : ∀ᶠ u in 𝓝[<] (1 : ℝ), u ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[unitInterval \ {1}] 1 :=
    nhdsWithin_le_iff.2 (mem_of_superset hev fun u hu => ⟨Ioo_subset_Icc_self hu, hu.2.ne⟩)
  have hdd : DifferentiableWithinAt ℝ γ unitInterval 1 := by
    by_contra h
    rw [derivWithin_zero_of_not_differentiableWithinAt h] at h0
    exact h0 rfl
  have h1 := ((hasDerivWithinAt_iff_tendsto_slope.1 hdd.hasDerivWithinAt).mono_left hle).neg
  obtain ⟨θ, hθ, h2⟩ := angle_limit (γ := γ) (L := 𝓝[<] (1 : ℝ)) (c := (C.r : ℂ))
    (ρ := fun u => 1 - u) (by simp)
    (by filter_upwards [self_mem_nhdsWithin] with u hu using sub_pos.2 hu)
    (by simpa using h0) (h1.congr fun u => by
      rw [slope, vsub_eq_sub, e1, ← neg_smul, ← inv_neg, neg_sub]) (hev.mono fun u hu => (hin u hu).1)
  refine ⟨𝓝[<] 1, γ, θ, inferInstance, hθ, tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun u hu =>
    (hin u hu).1⟩, h2, hev.mono fun u hu => (hin u hu).2⟩
  have h3 := (hγ 1 (right_mem_Icc.2 zero_le_one)).tendsto
  rw [e1] at h3
  exact h3.mono_left (hle.trans (nhdsWithin_mono _ sdiff_subset))

end IGBlueprint.Lib.N4_1Field
