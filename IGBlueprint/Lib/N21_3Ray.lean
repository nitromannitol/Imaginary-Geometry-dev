import IGBlueprint.Lib.N21_3Clopen

set_option autoImplicit false
noncomputable section

open Set Filter Topology TopologicalSpace Metric Function

open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open QuantumZipper (zeroGFFTestCov)
open SmallGammaGeodesics.CC (confPullFun confPullFun_of_mem confPullFun_of_notMem)

/-! # Node 21.3: harmonic averaging along a plane ray

IG.tex 9160-9171 (harmonic averaging, `G_pp = G_0(p, p) − t`). Fix a base time `s` and push a
radial test `a ≥ 0` in an annulus `δ₀ ≤ |w| ≤ δ` by the exterior chart of `inv s`; this gives one
plane test `p`, independent of the later time. As long as the hull at time `t ≥ s` has not met
the chart image of `B̄(0, δ)` (`hfar`), the kernel of 21.2 drops by exactly the capacity increment:

  `greenCov (outside s) p p − greenCov (outside t) p p = (∫ a)² (t − s)`
  (`greenCov_outside_sub`).

Inputs: the comparison map (`N21_3Cmp`), the open-and-closed reduction from `outside` to the
unbounded component (`N21_3Clopen`), and `closedBall_subset_cmpDom` below (the annulus stays in
the comparison domain while the hull is away from it). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

theorem trace_mono (e : PlaneRay) {s t : ℝ} (hst : s ≤ t) : e.trace s ⊆ e.trace t :=
  insert_subset_insert (image_mono (Iic_subset_Iic.2 hst))

theorem zero_mem_trace (e : PlaneRay) (t : ℝ) : (0 : ℂ) ∈ e.trace t := mem_insert _ _

/-- **The annulus stays in the comparison domain** while the later hull avoids the chart image
of `B̄(0, δ)`. -/
theorem closedBall_subset_cmpDom {Ks Kt : Set ℂ} {s t : ℝ} {fs ft : SphereMap}
    (hs : reciprocalDisk Ks s fs) (ht : reciprocalDisk Kt t ft) (hK : Ks ⊆ Kt)
    (h0 : (0 : ℂ) ∈ Ks) {δ : ℝ} (hδ1 : δ < 1)
    (hfar : ∀ w ∈ closedBall (0 : ℂ) δ, w ≠ 0 → chart fs w ∉ Kt) :
    closedBall 0 δ ⊆ cmpDom fs ft := by
  intro w hw
  have hwB : w ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hδ1 hw
  by_cases hw0 : w = 0
  · rw [hw0]; exact zero_mem_cmpDom hs ht hK h0
  have hwP := mem_puncDisc hwB hw0
  -- the image of the closed ball is a connected set through `∞` avoiding the later hull
  have hdisc : pt '' closedBall (0 : ℂ) δ ⊆ closure disc := fun x hx => subset_closure (by
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, closedBall_subset_ball hδ1 hy, rfl⟩)
  have hconn : IsPreconnected (fs '' (pt '' closedBall (0 : ℂ) δ)) :=
    ((convex_closedBall (0 : ℂ) δ).isPreconnected.image _
      OnePoint.continuous_coe.continuousOn).image _ (hs.1.2.mono hdisc)
  have hpole : pole ∈ fs '' (pt '' closedBall (0 : ℂ) δ) :=
    ⟨pt 0, ⟨0, mem_closedBall_self (dist_nonneg.trans hw), rfl⟩, hs.2.1⟩
  have hsub : fs '' (pt '' closedBall (0 : ℂ) δ) ⊆ (pt '' Kt)ᶜ := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ ⟨k, hk, hky⟩
    by_cases hy0 : y = 0
    · rw [hy0, hs.2.1] at hky; exact pt_ne_pole k hky
    have hyP := mem_puncDisc (closedBall_subset_ball hδ1 hy) hy0
    rw [chart_spec hs hyP] at hky
    exact hfar y hy hy0 (pt_injective hky ▸ hk)
  have hmem : pt (chart fs w) ∈ unboundedComp Kt := by
    refine hconn.subset_connectedComponentIn hpole hsub ?_
    rw [← chart_spec hs hwP]; exact ⟨pt w, ⟨w, hw, rfl⟩, rfl⟩
  obtain ⟨v, hvP, hv⟩ := (isConformalBijection_chart ht).2.surjOn
    (show chart fs w ∈ (planePart (unboundedComp Kt) ht.1.1.2.1.1 : Set ℂ) from hmem)
  have hg : recipChart fs w = recipChart ft v := by
    rw [recipChart_eq hs hwP, recipChart_eq ht hvP, hv]
  exact ⟨hwB, v, hvP.1, hg.symm⟩

/-- The push of a test supported in the comparison domain vanishes off the later domain. -/
theorem confPushTest_eq_zero_of_notMem {Ks Kt : Set ℂ} {s t : ℝ} {fs ft : SphereMap}
    (hs : reciprocalDisk Ks s fs) (ht : reciprocalDisk Kt t ft) (hK : Ks ⊆ Kt)
    (h0 : (0 : ℂ) ∈ Ks) (aP : LQGMetric.TestOn puncDisc)
    (hts : tsupport aP ⊆ cmpDom fs ft \ {0}) {z : ℂ}
    (hz : z ∉ (planePart (unboundedComp Kt) ht.1.1.2.1.1 : Set ℂ)) :
    confPushTest (isConformalBijection_chart hs) aP z = 0 := by
  have hF := isConformalBijection_chart hs
  change confPullFun (invFunOn (chart fs) (puncDisc : Set ℂ))
    (planePart (unboundedComp Ks) hs.1.1.2.1.1) aP z = 0
  by_cases hzs : z ∈ (planePart (unboundedComp Ks) hs.1.1.2.1.1 : Set ℂ)
  · rw [confPullFun_of_mem hzs]
    have hex : ∃ x ∈ (puncDisc : Set ℂ), chart fs x = z := hF.2.surjOn hzs
    have hx : invFunOn (chart fs) (puncDisc : Set ℂ) z ∉ tsupport aP := fun h => hz (by
      rw [← image_chart_cmpDom hs ht hK h0]
      exact ⟨_, hts h, invFunOn_eq hex⟩)
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · rw [confPullFun_of_notMem hzs]

/-- **Harmonic averaging along a plane ray.** -/
theorem greenCov_outside_sub (e : PlaneRay) {s t : ℝ} (hst : s ≤ t)
    (hs : reciprocalDisk (e.trace s) s (e.inv s)) (ht : reciprocalDisk (e.trace t) t (e.inv t))
    (hKs : IsClosed (e.trace s)) (hKt : IsClosed (e.trace t)) {δ₀ δ : ℝ} (hδ₀ : 0 < δ₀)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hfar : ∀ w ∈ closedBall (0 : ℂ) δ, w ≠ 0 → chart (e.inv s) w ∉ e.trace t) {a : ℂ → ℝ}
    (hac : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (ha0 : ∀ x, 0 ≤ a x)
    (hsupp : ∀ x, δ < ‖x‖ → a x = 0) (hin : ∀ x, ‖x‖ < δ₀ → a x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y) :
    ∃ p : ℂ → ℝ,
      greenCov (e.outside s) p p - greenCov (e.outside t) p p = (∫ x, a x) ^ 2 * (t - s) ∧
      ∃ aP : LQGMetric.TestOn puncDisc, ⇑aP = a ∧
        p = ⇑(confPushTest (isConformalBijection_chart hs) aP) := by
  have hK := trace_mono e hst
  have h0 := zero_mem_trace e s
  have hB := closedBall_subset_cmpDom hs ht hK h0 hδ1 hfar
  obtain ⟨p, hp, aP, haP, rfl⟩ :=
    zeroGFFTestCov_harmonic_avg hs ht hK h0 hδ₀ hδ hB hac ha0 hsupp hin hrad
  refine ⟨_, ?_, aP, haP, rfl⟩
  have hts : tsupport aP ⊆ cmpDom (e.inv s) (e.inv t) \ {0} := by
    rw [haP]
    intro x hx
    have hx' := tsupport_subset_annulus hsupp hin hx
    refine ⟨hB hx'.1, fun h => ?_⟩
    have h2 : δ₀ ≤ ‖x‖ := hx'.2
    rw [mem_singleton_iff.1 h, norm_zero] at h2
    linarith
  have hvt : ∀ z ∉ (planePart (e.domain t) ht.1.1.2.1.1 : Set ℂ),
      confPushTest (isConformalBijection_chart hs) aP z = 0 :=
    fun z hz => confPushTest_eq_zero_of_notMem hs ht hK h0 aP hts hz
  have hvs : ∀ z ∉ (planePart (e.domain s) hs.1.1.2.1.1 : Set ℂ),
      confPushTest (isConformalBijection_chart hs) aP z = 0 := fun z hz =>
    hvt z fun h => hz (unboundedComp_anti hK h)
  rw [greenCov_outside_eq e s hKs hs.1.1.2.1.1 hvs, greenCov_outside_eq e t hKt ht.1.1.2.1.1 hvt]
  exact hp

end IGBlueprint.Lib.N21_3
