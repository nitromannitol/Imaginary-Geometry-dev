import IGBlueprint.Lib.N27_1MapBack
import IGBlueprint.Lib.N27_1HullRead
import IGBlueprint.Lib.N4_6ChartCode

/-! # 27.1 board draft (igc-c2): the measurable map-back code

CapStep's map-back `F : Curve → C(K, Sph)` must be measurable in the prefix curve and equal to
`x ↦ e.inv s (pt (o.f (value x)))` on every valid prefix. The stop chart is read by
`HullRead.exists_prefix_chart_read`, a jointly measurable `G (c, z)`. It is continuous in `z` only
on valid prefixes (`Extended` of the true exterior inverse). `N4_6ChartCode.exists_continuous_code`
turns the pointwise measurable candidate `c ↦ G (c, o.f (value x))` into a measurable
`C(K, Sph)`-valued code. The code agrees with the candidate on every continuous fibre, so no
measurability of the set of valid prefixes is needed.

`K` is any compact set of finite closed-upper-half-plane points (`hKH`). Board only, not compiled
before the ticket after b65. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

namespace MapBack

/-- The opening map composed with `value` is continuous on finite closed-upper-half-plane points
and lands in the closed disc. -/
theorem continuousOn_fvalue (o : Opening) (hz : 0 < o.z.im) {K : Set Sph}
    (hKH : ∀ x ∈ K, ∃ w : ℂ, x = pt w ∧ 0 ≤ w.im) :
    ContinuousOn (fun x : Sph => pt (o.f (value x))) K ∧
      ∀ x ∈ K, o.f (value x) ∈ closure D := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨w, rfl, hw⟩ := hKH x hx
    have hf : ContinuousAt o.f (value (pt w)) := OpeningLift.continuousAt_f o hz hw
    exact (hpt.continuousAt.comp (hf.comp (N1_1.continuousAt_value w))).continuousWithinAt
  · obtain ⟨w, rfl, hw⟩ := hKH x hx
    show o.f w ∈ closure (Metric.ball (0 : ℂ) 1)
    rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]
    exact OpeningLift.norm_f_le_one o hz hw

/-- **The measurable map-back code.** -/
theorem exists_mapBack_code (o : Opening) (hz : 0 < o.z.im) {K : Set Sph} (hK : IsCompact K)
    (a : K) (hKH : ∀ x ∈ K, ∃ w : ℂ, x = pt w ∧ 0 ≤ w.im) :
    ∃ F : Curve → C(K, Sph), Measurable F ∧
      ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ x : K, F c x = e.inv s (pt (o.f (value (x : Sph)))) := by
  obtain ⟨G, hG, hGe⟩ := exists_prefix_chart_read
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  haveI : Nonempty K := ⟨a⟩
  have hFr : ∀ x : K, Measurable fun c : Curve => G (c, o.f (value (x : Sph))) := fun x =>
    hG.comp (measurable_id.prodMk measurable_const)
  obtain ⟨F, hF, hFe⟩ := N4_6ChartCode.exists_continuous_code (X := K) (Y := Sph)
    (F := fun (c : Curve) (x : K) => G (c, o.f (value (x : Sph)))) hFr
  obtain ⟨hcont, hmem⟩ := continuousOn_fvalue o hz hKH
  refine ⟨F, hF, fun e hg s c hc h0 x => ?_⟩
  have heq : ∀ y : K, G (c, o.f (value (y : Sph))) = e.inv s (pt (o.f (value (y : Sph)))) :=
    fun y => hGe e hg s c hc h0 _ (hmem y y.2)
  have hext : ContinuousOn (e.inv s) (closure disc) := (N74_1Ray.atTip_of_generated hg s).1.1.2
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hsub : pt '' closure D ⊆ closure (pt '' D) := image_closure_subset_closure_image hpt
  have hmaps : MapsTo (fun x : Sph => pt (o.f (value x))) K (closure disc) := fun y hy => by
    have h1 : pt (o.f (value y)) ∈ pt '' closure D := mem_image_of_mem pt (hmem y hy)
    exact hsub h1
  have hc1 : Continuous fun y : K => e.inv s (pt (o.f (value (y : Sph)))) :=
    (hext.comp hcont hmaps).restrict
  have hc2 : Continuous fun y : K => G (c, o.f (value (y : Sph))) := by
    have e2 : (fun y : K => G (c, o.f (value (y : Sph)))) =
        fun y : K => e.inv s (pt (o.f (value (y : Sph)))) := funext heq
    rw [e2]
    exact hc1
  rw [hFe c hc2 x]
  exact heq x

/-- **The cap map-back on a valid prefix is the ray portion.** The decoded edge curve, mapped back
by the code `F` at a valid prefix `c` of stop `s`, is the ray portion from `s` to `s + T`. -/
theorem mapBack_code_portion (o : Opening) (hz : 0 < o.z.im) (N : Nest) {K : Set Sph}
    {F : Curve → C(K, Sph)}
    (hFe : ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ x : K, F c x = e.inv s (pt (o.f (value (x : Sph)))))
    {e : PlaneRay} (hg : e.generated) (s : ℝ) {c : Curve} (hc : c.trace = pt '' e.trace s)
    (h0 : c.run 0 = pt 0)
    (hne : ∀ t ≤ o.exitClock N (e.inward s), (e.inward s).tip t ≠ o.poleImage)
    (hK : ∀ u, edgeRaw o N (e.inward s) (continuous_inward_tip hg s) hne u ∈ K)
    (hL : 0 < Curve.clock (edgeRaw o N (e.inward s) (continuous_inward_tip hg s) hne) 1) :
    Curve.ofRaw (N4_6RandomMap.rawImage (F c) (o.toEdge N (e.inward s))) =
      e.portion s (s + (o.exitClock N (e.inward s) : ℝ)) :=
  mapped_toEdge_portion o hz N hg s hne (F c) hK (hFe e hg s c hc h0) hL

end MapBack

end IGBlueprint.Lib.N27_1
