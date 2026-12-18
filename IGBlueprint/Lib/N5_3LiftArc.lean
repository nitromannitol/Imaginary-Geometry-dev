import IGBlueprint.Lib.N5_3LiftTransport

/-! Calibration and transport of a divided-difference lift along a directed boundary arc. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N5_3LiftArc

open IGBlueprint IGBlueprint.Lib.N4_2 IGBlueprint.Lib.N5_3LiftBase
open IGBlueprint.Lib.N5_3LiftDivide IGBlueprint.Lib.N5_3LiftTransport

/-- Calibration at one boundary pair, including a diagonal with a nonzero derivative,
fixes the boundary divided-difference argument throughout any connected family of pairs. -/
theorem boundary_dd_lift_eq_of_calibration {E : Type*} [TopologicalSpace E]
    {P : Set E} (hP : IsPreconnected P) {p₀ : E} (hp₀ : p₀ ∈ closure P)
    {D : Set ℂ} (hD : Convex ℝ D) (ho : IsOpen D)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hfc : ContinuousOn f (closure D))
    (hfi : InjOn f (closure D)) {b : ℂ × ℂ → ℝ} (hb : ContinuousOn b (D ×ˢ D))
    (hb' : ∀ p ∈ D ×ˢ D, ArgOf (b p) (dd f p.1 p.2))
    {c : E → ℂ × ℂ} (hc : ContinuousOn c P) (hc₀ : ContinuousWithinAt c P p₀)
    (hmap : ∀ p ∈ P, c p ∈ distinctClosurePairs D) (hcD : c p₀ ∈ closure (D ×ˢ D))
    {a : E → ℝ} (ha : ContinuousOn a P)
    (ha' : ∀ p ∈ P, ArgOf (a p) (dd f (c p).1 (c p).2)) {A : ℝ}
    (haL : Tendsto a (𝓝[P] p₀) (𝓝 A))
    (hbL : Tendsto b (𝓝[D ×ˢ D] (c p₀)) (𝓝 A)) :
    EqOn (fun p => extendFrom (D ×ˢ D) b (c p)) a P := by
  let S := distinctClosurePairs D ∪ {c p₀}
  have hS : S ⊆ closure (D ×ˢ D) := by
    rintro p (hp | h)
    · rw [closure_prod_eq]
      exact ⟨hp.1,hp.2.1⟩
    · rw [mem_singleton_iff.1 h]
      exact hcD
  have hScont : ContinuousOn (extendFrom (D ×ˢ D) b) S := by
    refine continuousOn_extendFrom hS ?_
    rintro p (hp | h)
    · obtain ⟨B, -, hB⟩ := dd_boundary_limit hD ho hf hfc hb hb' hp.1 hp.2.1 hp.2.2
        (fun h => hp.2.2 (hfi hp.1 hp.2.1 h))
      exact ⟨B,hB⟩
    · rw [mem_singleton_iff.1 h]
      exact ⟨A,hbL⟩
  have hval : extendFrom (D ×ˢ D) b (c p₀) = A := extendFrom_eq hcD hbL
  have ht : Tendsto c (𝓝[P] p₀) (𝓝[S] (c p₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hc₀.tendsto, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact Or.inl (hmap p hp)
  have hL := (hScont (c p₀) (Or.inr rfl)).tendsto.comp ht
  rw [hval] at hL
  have he := continuous_extended_dd_lift hD ho hf hfc hfi hb hb'
  exact arg_lifts_eq_of_boundary_limit hP (he.1.comp hc hmap) ha
    (fun p hp => he.2 (c p) (hmap p hp)) ha' hp₀ hL haL

/-- The continuous argument of the forward secants along an increasing-real-part arc
is principal throughout its ordered parameter triangle. -/
theorem increasing_arc_principal {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (hm : StrictMonoOn (fun t => (γ t).re) (Icc 0 1)) :
    ContinuousOn (fun p => arg (secant γ p)) orderedTriangle ∧
      ∀ p ∈ orderedTriangle, ArgOf (arg (secant γ p)) (secant γ p) := by
  have hs (p : ℝ × ℝ) (hp : p ∈ orderedTriangle) : p.1 ∈ Icc (0 : ℝ) 1 :=
    ⟨hp.1,hp.2.1.le.trans hp.2.2⟩
  have ht (p : ℝ × ℝ) (hp : p ∈ orderedTriangle) : p.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨hp.1.trans hp.2.1.le,hp.2.2⟩
  have hpos (p : ℝ × ℝ) (hp : p ∈ orderedTriangle) : 0 < (secant γ p).re := by
    exact sub_pos.2 (hm (hs p hp) (ht p hp) hp.2.1)
  refine ⟨continuousOn_arg.comp ?_ (fun p hp => mem_slitPlane_iff.2 (Or.inl (hpos p hp))), ?_⟩
  · exact (hγ.comp continuous_snd.continuousOn ht).sub (hγ.comp continuous_fst.continuousOn hs)
  · exact fun p hp => argOf_arg (fun h => (hpos p hp).ne' (by simp [h]))

/-- Transport through a chart on the closed domain, including its genuine and skipped
boundary arcs. A single correctly calibrated pair fixes the lift on the full chord. -/
theorem secant_transport_chart {D : Set ℂ} (hD : Convex ℝ D) (ho : IsOpen D)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hfc : ContinuousOn f (closure D))
    (hfi : InjOn f (closure D)) {b : ℂ × ℂ → ℝ} (hb : ContinuousOn b (D ×ˢ D))
    (hb' : ∀ p ∈ D ×ˢ D, ArgOf (b p) (dd f p.1 p.2))
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hγD : MapsTo γ (Icc 0 1) (closure D))
    (hi : InjOn γ (Icc 0 1)) {u v : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u orderedTriangle) (hv : ContinuousOn v orderedTriangle)
    (hu' : ∀ p ∈ orderedTriangle, ArgOf (u p) (secant γ p))
    (hv' : ∀ p ∈ orderedTriangle, ArgOf (v p) (secant (f ∘ γ) p))
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ orderedTriangle)
    (h₀ : v p₀ = u p₀ + extendFrom (D ×ˢ D) b (γ p₀.1, γ p₀.2)) :
    EqOn v (fun p => u p + extendFrom (D ×ˢ D) b (γ p.1, γ p.2)) orderedTriangle := by
  have hs (p : ℝ × ℝ) (hp : p ∈ orderedTriangle) : p.1 ∈ Icc (0 : ℝ) 1 :=
    ⟨hp.1,hp.2.1.le.trans hp.2.2⟩
  have ht (p : ℝ × ℝ) (hp : p ∈ orderedTriangle) : p.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨hp.1.trans hp.2.1.le,hp.2.2⟩
  have hm (p : ℝ × ℝ) (hp : p ∈ orderedTriangle) : (γ p.1, γ p.2) ∈ distinctClosurePairs D :=
    ⟨hγD (hs p hp),hγD (ht p hp),fun h => hp.2.1.ne (hi (hs p hp) (ht p hp) h)⟩
  have hc : ContinuousOn (fun p : ℝ × ℝ => (γ p.1, γ p.2)) orderedTriangle :=
    (hγ.comp continuous_fst.continuousOn hs).prodMk (hγ.comp continuous_snd.continuousOn ht)
  have he := continuous_extended_dd_lift hD ho hf hfc hfi hb hb'
  refine secant_transport hu hv (he.1.comp hc hm) hu' hv' ?_ hp₀ h₀
  intro p hp
  have h := he.2 (γ p.1, γ p.2) (hm p hp)
  change ArgOf (extendFrom (D ×ˢ D) b (γ p.1,γ p.2))
    ((f (γ p.2) - f (γ p.1)) / (γ p.2 - γ p.1))
  rw [dd, if_neg (hm p hp).2.2] at h
  rwa [← neg_sub (f (γ p.2)) (f (γ p.1)), ← neg_sub (γ p.2) (γ p.1), neg_div_neg_eq] at h

end IGBlueprint.Lib.N5_3LiftArc
