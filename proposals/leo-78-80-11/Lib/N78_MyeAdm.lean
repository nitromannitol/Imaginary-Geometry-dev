import IGBlueprint.Lib.N78_MhdDef
import IGBlueprint.Lib.N79_1Cut
import IGBlueprint.Lib.SphereTopology

/-!
# Node 78.1, the means: the domains off the held path and off both paths are admissible

Taken over from the other group (team/w3, commit 627cb14e, `Lib/N78_1MeansAdm.lean`), text and names unchanged, in the name space of this prefix.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N78_Mye

open IGBlueprint IGBlueprint.E3

/-- A window which misses a connected set through a point of the plane and the point at infinity. -/
theorem zbAdmissible_of_connected {V : TopologicalSpace.Opens ℂ} {K : Set Sph} (hK : IsPreconnected K) {z₀ : ℂ}
    (h0 : pt z₀ ∈ K) (h1 : pole ∈ K) (hV : ∀ z ∈ (V : Set ℂ), pt z ∉ K) : LQGMetric.ZBAdmissible V := by
  refine IGBlueprint.Lib.N79_1Cut.zbAdmissible_of_circles (z₀ := z₀) (r := 1) one_pos fun ρ hρ _ => ?_
  by_contra hc
  push Not at hc
  have hoe : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  have hA : IsOpen (pt '' Metric.ball z₀ ρ) := hoe.isOpenMap _ Metric.isOpen_ball
  have hB : IsOpen ((pt '' Metric.closedBall z₀ ρ)ᶜ) :=
    ((isCompact_closedBall z₀ ρ).image hoe.continuous).isClosed.isOpen_compl
  have hsub : K ⊆ pt '' Metric.ball z₀ ρ ∪ (pt '' Metric.closedBall z₀ ρ)ᶜ := by
    intro q hq
    rcases eq_or_ne q pole with rfl | hq'
    · refine Or.inr fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hq'
    rcases lt_trichotomy (dist z z₀) ρ with h | h | h
    · exact Or.inl ⟨z, h, rfl⟩
    · refine absurd (show ‖z - z₀‖ = ρ by rwa [← dist_eq_norm]) (hc z fun hz => hV z hz hq)
    · refine Or.inr fun ⟨z', hz', e⟩ => ?_
      rw [hoe.injective e] at hz'
      exact absurd (Metric.mem_closedBall.1 hz') (not_le.2 h)
  obtain ⟨q, _, hqA, hqB⟩ := hK _ _ hA hB hsub ⟨pt z₀, h0, z₀, Metric.mem_ball_self hρ, rfl⟩
    ⟨pole, h1, fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz⟩
  exact hqB (image_mono Metric.ball_subset_closedBall hqA)

lemma isPreconnected_trace (c : Curve) : IsPreconnected c.trace :=
  (convex_Icc (0 : ℝ) 1).isPreconnected.image _ (IGBlueprint.Lib.N1_2.continuousOn_run c)

lemma isCompact_trace (c : Curve) : IsCompact c.trace :=
  isCompact_Icc.image_of_continuousOn (IGBlueprint.Lib.N1_2.continuousOn_run c)

lemma finish_mem_trace (c : Curve) : c.finish ∈ c.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

lemma isOpen_outerRegion (o : OuterObservation) : IsOpen o.region :=
  ((isCompact_trace _).isClosed.union (isCompact_trace _).isClosed).isOpen_compl.connectedComponentIn

/-- One outer line reaches a point of the plane: the region is not the whole plane. -/
theorem exists_outer_point (o : OuterObservation) (ho : o.good) :
    ∃ c : Curve, (c = o.paths.1 ∨ c = o.paths.2) ∧ c.finish = pole ∧ ∃ z₀ : ℂ, pt z₀ ∈ c.trace := by
  obtain ⟨h1, h2, -, hE, -⟩ := ho
  by_contra hc
  have ht : ∀ z : ℂ, pt z ∉ o.paths.1.trace ∪ o.paths.2.trace := fun z hz =>
    hz.elim (fun h => hc ⟨_, Or.inl rfl, h1, z, h⟩) (fun h => hc ⟨_, Or.inr rfl, h2, z, h⟩)
  have hreg : o.region = range pt := by
    have e : (o.paths.1.trace ∪ o.paths.2.trace)ᶜ = range pt := by
      ext q
      refine ⟨fun hq => ?_, fun ⟨z, hz⟩ => hz ▸ ht z⟩
      refine OnePoint.ne_infty_iff_exists.1 fun h => hq (Or.inl ?_)
      rw [h, show (OnePoint.infty : Sph) = o.paths.1.finish from h1.symm]
      exact finish_mem_trace _
    change connectedComponentIn _ (pt 0) = _
    rw [e]
    exact (isPreconnected_range OnePoint.continuous_coe).connectedComponentIn ⟨0, rfl⟩
  obtain ⟨⟨-, -, hb, -, hd⟩, -⟩ := hE
  have hmem : ∀ z ∈ D, pt z ∈ disc := fun z hz => ⟨z, hz, rfl⟩
  have hfin : ∀ z ∈ D, ∃ w : ℂ, o.diskChart (pt z) = pt w := fun z hz => by
    have h := hb.mapsTo (hmem z hz)
    rw [hreg] at h
    obtain ⟨w, hw⟩ := h
    exact ⟨w, hw.symm⟩
  set g := localCoord o.diskChart with hg
  have hgv : ∀ z ∈ D, pt (g z) = o.diskChart (pt z) := fun z hz => by
    obtain ⟨w, hw⟩ := hfin z hz
    have : g z = w := by
      change value (o.diskChart (pt z)) = w
      rw [hw]; rfl
    rw [this, hw]
  have hD : IsOpen D := Metric.isOpen_ball
  have hgd : DifferentiableOn ℂ g D := fun z hz => by
    refine (hd z (hmem z hz) fun h => ?_).differentiableWithinAt
    obtain ⟨w, hw⟩ := hfin z hz
    exact OnePoint.coe_ne_infty w (hw.symm.trans h)
  have hgi : InjOn g D := fun x hx y hy e => by
    have h := hb.injOn (hmem x hx) (hmem y hy) (by rw [← hgv x hx, ← hgv y hy, e])
    exact OnePoint.coe_injective h
  have hgs : ∀ w : ℂ, w ∈ g '' D := fun w => by
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hb.surjOn (show pt w ∈ o.region by rw [hreg]; exact ⟨w, rfl⟩)
    exact ⟨z, hz, OnePoint.coe_injective ((hgv z hz).trans e)⟩
  obtain ⟨-, hinv⟩ := IGBlueprint.Lib.N79_1Cut.isOpen_image_and_inverse hD hgd hgi
  have hk : Differentiable ℂ (Function.invFunOn g D) := fun w =>
    (hinv w (hgs w)).differentiableAt
      ((IGBlueprint.Lib.N79_1Cut.isOpen_image_and_inverse hD hgd hgi).1.mem_nhds (hgs w))
  have hkD : ∀ w, Function.invFunOn g D w ∈ D := fun w => Function.invFunOn_mem (hgs w)
  have hbd : Bornology.IsBounded (range (Function.invFunOn g D)) :=
    Metric.isBounded_ball.subset (range_subset_iff.2 hkD)
  have e := hk.apply_eq_apply_of_bounded hbd (g 0) (g (1 / 2))
  have h0D : (0 : ℂ) ∈ D := by change (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1; simp
  have h2D : (1 / 2 : ℂ) ∈ D := by
    change (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1
    rw [Metric.mem_ball, dist_zero_right]
    norm_num
  rw [hgi.leftInvOn_invFunOn h0D, hgi.leftInvOn_invFunOn h2D] at e
  norm_num at e

/-- An open set of the plane inside the region between the outer lines carries its field. -/
theorem admissible_of_subset_outer (o : OuterObservation) (ho : o.good) {V : Set ℂ} (hV : IsOpen V)
    (hsub : V ⊆ pt ⁻¹' o.region) : ∃ h : IsOpen V, LQGMetric.ZBAdmissible ⟨V, h⟩ := by
  obtain ⟨c, hc, hf, z₀, hz₀⟩ := exists_outer_point o ho
  refine ⟨hV, zbAdmissible_of_connected (isPreconnected_trace c) hz₀ (hf ▸ finish_mem_trace c) ?_⟩
  intro z hz ht
  have h := connectedComponentIn_subset _ _ (hsub hz)
  exact h (hc.elim (fun e => Or.inl (e ▸ ht)) (fun e => Or.inr (e ▸ ht)))

lemma isOpen_cutRegion (I : AnnularCut) (hI : I.marked) : IsOpen I.region :=
  (isOpen_outerRegion _).sdiff hI.2.2.1.isClosed

theorem held_admissible (I : AnnularCut) (hI : I.marked) (F : Curve) (o : OuterObservation) :
    ∃ h : IsOpen (heldDomain (o, I, F)), LQGMetric.ZBAdmissible ⟨heldDomain (o, I, F), h⟩ := by
  refine admissible_of_subset_outer I.outer hI.1 ?_ fun z hz => hz.1.1
  exact ((isOpen_cutRegion I hI).sdiff (isCompact_trace F).isClosed).preimage OnePoint.continuous_coe

/-- The image in the region of a crossing which stays in the closed strip and away from infinity is closed. -/
theorem isClosed_inRegion (I : AnnularCut) (hI : I.marked) (A : Curve) (h1 : pole ∉ A.trace)
    (h2 : A.trace ⊆ closure I.strip) : IsClosed (inRegion I A) := by
  have hoe : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  have hfin : ∀ s ∈ A.trace, pt (value s) = s := fun s hs => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (show s ≠ OnePoint.infty from fun h => h1 (by rw [← show s = pole from h]; exact hs))
    rw [← hz]; rfl
  set K : Set ℂ := pt ⁻¹' A.trace with hK
  have hKc : IsCompact K := by
    refine hoe.isInducing.isCompact_preimage' (isCompact_trace A) fun s hs => ⟨value s, hfin s hs⟩
  have hvK : value '' A.trace = K := by
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      change pt (value s) ∈ A.trace
      rwa [hfin s hs]
    · intro hz
      exact ⟨pt z, hz, rfl⟩
  have hKs : K ⊆ closure I.openStrip := by
    have e : pt ⁻¹' closure I.strip = closure I.openStrip := by
      rw [hoe.isOpenMap.preimage_closure_eq_closure_preimage OnePoint.continuous_coe]
      change closure (pt ⁻¹' (pt '' I.openStrip)) = _
      rw [preimage_image_eq _ hoe.injective]
    rw [← e]
    exact preimage_mono h2
  have himg : inRegion I A = I.logPoint '' K := by
    change (fun s => I.logPoint (value s)) '' A.trace = _
    rw [← hvK, image_image]
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hexp : MapsTo (fun w : ℂ => exp (w - (I.modulus : ℂ))) (closure I.openStrip) (closure (AnnularCut.ring I.modulus)) :=
    MapsTo.closure (fun w (hw : w.re ∈ Ioo 0 I.modulus) => by
      change Real.exp (-I.modulus) < ‖exp (w - (I.modulus : ℂ))‖ ∧ ‖exp (w - (I.modulus : ℂ))‖ < 1
      rw [Complex.norm_exp, sub_re, ofReal_re]
      exact ⟨Real.exp_lt_exp.2 (by linarith [hw.1]), Real.exp_lt_one_iff.2 (by linarith [hw.2])⟩)
      (Complex.continuous_exp.comp (continuous_id.sub continuous_const))
  have hcont : ContinuousOn I.logPoint K := by
    have hc : ContinuousOn I.map (closure (pt '' AnnularCut.ring I.modulus)) := hI.2.2.2.2.1.2
    refine hc.comp (s := K) (f := fun w : ℂ => pt (exp (w - (I.modulus : ℂ))))
      (OnePoint.continuous_coe.comp
        (Complex.continuous_exp.comp (continuous_id.sub continuous_const))).continuousOn fun w hw => ?_
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, hexp (hKs hw), rfl⟩
  rw [himg]
  exact (hKc.image_of_continuousOn hcont).isClosed

theorem pair_admissible (I : AnnularCut) (hI : I.marked) (X : DirectedPair) (hX : I.ordered X)
    (h1 : pole ∉ X.1.trace) (h2 : pole ∉ X.2.trace) :
    ∃ h : IsOpen (pairDomain (I, X)), LQGMetric.ZBAdmissible ⟨pairDomain (I, X), h⟩ := by
  refine admissible_of_subset_outer I.outer hI.1 ?_ fun z hz => hz.1.1
  have c1 := isClosed_inRegion I hI X.1 h1 (hX.1 false).2.2.2.1
  have c2 := isClosed_inRegion I hI X.2 h2 (hX.1 true).2.2.2.1
  exact ((isOpen_cutRegion I hI).sdiff (c1.union c2)).preimage OnePoint.continuous_coe

end IGBlueprint.Lib.N78_Mye
