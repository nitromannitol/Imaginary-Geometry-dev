import IGBlueprint.Lib.N79_1FedPsdPts
import IGBlueprint.Lib.N79_1CloEdg

/-!
# `PathSide` of node 79.1: the walls are linked

`wall_linked`: a wall of a curve which begins on the real line is connected with the complement of the open half ball. So the components of the half ball off the
wall are simply connected.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedPsd

open IGBlueprint

theorem out_preconnected (o : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : IsPreconnected {ζ : ℂ | 0 < ζ.im ∧ ‖ζ - o‖ < ρ}ᶜ := by
  have h1 : IsPreconnected {ζ : ℂ | ζ.im ≤ 0} := by
    have : {ζ : ℂ | ζ.im ≤ 0} = Complex.imLm ⁻¹' Iic 0 := rfl
    rw [this]; exact ((convex_Iic (0:ℝ)).linear_preimage _).isPreconnected
  have h2 : IsPreconnected {ζ : ℂ | ρ ≤ ‖ζ - o‖} := by
    have h3 : {ζ : ℂ | ρ ≤ ‖ζ - o‖} = (fun q : ℝ × ℝ => (o : ℂ) + q.1 * Complex.exp (q.2 * Complex.I)) '' (Ici ρ ×ˢ univ) := by
      ext ζ
      constructor
      · intro h
        exact ⟨(‖ζ - o‖, (ζ - o).arg), ⟨h, mem_univ _⟩, by simp only [Complex.norm_mul_exp_arg_mul_I]; ring⟩
      · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
        have hr' : ρ ≤ r := hr
        show ρ ≤ ‖(o : ℂ) + r * Complex.exp (θ * Complex.I) - o‖
        rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ.trans_le hr')]
        exact hr'
    rw [h3]
    exact (isPreconnected_Ici.prod isPreconnected_univ).image _ (by fun_prop)
  have h4 : {ζ : ℂ | 0 < ζ.im ∧ ‖ζ - o‖ < ρ}ᶜ = {ζ : ℂ | ζ.im ≤ 0} ∪ {ζ : ℂ | ρ ≤ ‖ζ - o‖} := by
    ext ζ
    simp only [mem_compl_iff, mem_ofPred_eq, mem_union, not_and_or, not_lt]
  rw [h4]
  refine h1.union ((o + ρ : ℝ) : ℂ) (by simp) ?_ h2
  show ρ ≤ ‖((o + ρ : ℝ) : ℂ) - o‖
  rw [← Complex.ofReal_sub, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]

/-- **The wall of a curve from a real point is linked with the outside.** -/
theorem wall_linked {M : Curve} {a : ℝ} (h0 : M.run 0 = pt (a : ℂ)) (o : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : Linked (wallOf M o ρ) o ρ := by
  set Q : Set ℂ := {ζ : ℂ | 0 < ζ.im ∧ ‖ζ - o‖ < ρ} with hQ
  have hQo : IsOpen Q := (isOpen_lt continuous_const Complex.continuous_im).inter 
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hQb : Q ⊆ closedBall (o : ℂ) ρ := fun ζ hζ => mem_closedBall_iff_norm.2 hζ.2.le
  have hP := OnePoint.isOpenEmbedding_coe (X := ℂ)
  have hO : IsOpen (pt '' Q) := hP.isOpenMap _ hQo
  have hc := N17_2Window.continuous_run M
  have haQ : (a : ℂ) ∉ Q := fun h => by have := h.1; simp at this
  refine isPreconnected_of_forall (a : ℂ) fun z hz => ?_
  by_cases hzQ : z ∈ Q
  swap
  · exact ⟨Qᶜ, subset_union_right, haQ, hzQ, out_preconnected o hρ⟩
  obtain ⟨-, s, hs, e⟩ : z ∈ wallOf M o ρ := hz.resolve_right fun h => h hzQ
  -- the last time outside before `s`
  set T : Set ℝ := Icc 0 s ∩ M.run ⁻¹' (pt '' Q)ᶜ with hT
  have hTc : IsCompact T := isCompact_Icc.inter_right (hO.isClosed_compl.preimage hc)
  have h0T : (0:ℝ) ∈ T := ⟨⟨le_rfl, hs.1⟩, by
    rintro ⟨w, hw, e'⟩
    rw [h0] at e'
    exact haQ (OnePoint.coe_injective e' ▸ hw)⟩
  obtain ⟨u, hu, hmax⟩ := hTc.exists_isGreatest ⟨0, h0T⟩
  have hin : ∀ v ∈ Ioc u s, M.run v ∈ pt '' Q := fun v hv => by
    by_contra hn
    exact absurd (hmax ⟨⟨hu.1.1.trans hv.1.le, hv.2⟩, hn⟩) (not_le.2 hv.1)
  have hus : u < s := lt_of_le_of_ne hu.1.2 fun h => hu.2 (by rw [h]; exact ⟨z, hzQ, e.symm⟩)
  have hcl : ∀ v ∈ Icc u s, M.run v ∈ pt '' closedBall (o : ℂ) ρ := by
    have h1 : IsClosed (M.run ⁻¹' (pt '' closedBall (o : ℂ) ρ)) :=
      (((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed).preimage hc
    have h2 := closure_minimal (show Ioc u s ⊆ M.run ⁻¹' (pt '' closedBall (o : ℂ) ρ) from fun v hv => image_mono hQb (hin v hv)) h1
    rwa [closure_Ioc hus.ne] at h2
  have hv : ∀ v ∈ Icc u s, M.run v = pt (value (M.run v)) := fun v hv => by
    obtain ⟨w, -, e'⟩ := hcl v hv
    rw [← e']; rfl
  have hvc : ContinuousOn (fun v => value (M.run v)) (Icc u s) := hP.isInducing.continuousOn_iff.2 (hc.continuousOn.congr fun v h => (hv v h).symm)
  have hsub : (fun v => value (M.run v)) '' Icc u s ⊆ wallOf M o ρ := by
    rintro _ ⟨v, h, rfl⟩
    obtain ⟨w, hw, e'⟩ := hcl v h
    refine ⟨?_, v, ⟨hu.1.1.trans h.1, h.2.trans hs.2⟩, hv v h⟩
    show value (M.run v) ∈ _
    rw [← e']; exact hw
  have huQ : value (M.run u) ∈ Qᶜ := fun h => hu.2 ⟨_, h, (hv u ⟨le_rfl, hus.le⟩).symm⟩
  refine ⟨(fun v => value (M.run v)) '' Icc u s ∪ Qᶜ, union_subset_union_left _ hsub, Or.inr haQ, Or.inl ⟨s, ⟨hus.le, le_rfl⟩, ?_⟩,
    (isPreconnected_Icc.image _ hvc).union _ ⟨u, ⟨le_rfl, hus.le⟩, rfl⟩ huQ (out_preconnected o hρ)⟩
  show value (M.run s) = z
  rw [e]; rfl

end IGBlueprint.Lib.N79_1FedPsd
