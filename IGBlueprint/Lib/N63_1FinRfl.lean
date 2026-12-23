import IGBlueprint.Lib.N63_1FinDat
import IGBlueprint.Lib.N28_2P2bBase
import IGBlueprint.Lib.N4_6PositiveReal
import IGBlueprint.Lib.N7_3FinSeen

/-!
# Node 63.1: a map of the half-plane near a point where it is real

`half_local`: a map of a half ball which is injective in the open half ball and real on the diameter is injective and increasing near the
centre, and the image of a small closed half ball is a neighbourhood in the closed half-plane. `Inc Φ`: the map `Φ` of the closed half-plane is
injective in the open one. `Inc.near`, `Inc.mono`, `Inc.sep`: the same on the sphere.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_inj realPt_not_half closed_cases)

/-- **A map of a half ball near the centre.** -/
theorem half_local {φ : ℂ → ℂ} {x δ : ℝ} (hδ : 0 < δ) (hc : ContinuousOn φ (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ φ (ball (x : ℂ) δ ∩ {z | 0 < z.im})) (hr : ∀ z ∈ ball (x : ℂ) δ, z.im = 0 → (φ z).im = 0)
    (hu : ∀ z ∈ ball (x : ℂ) δ, 0 < z.im → 0 < (φ z).im) (hi : InjOn φ (ball (x : ℂ) δ ∩ {z | 0 < z.im})) :
    ∃ r > 0, r < δ ∧ InjOn φ (closedBall (x : ℂ) r ∩ {z | 0 ≤ z.im}) ∧
      (∀ s > 0, s ≤ r → φ '' (closedBall (x : ℂ) s ∩ {z | 0 ≤ z.im}) ∈ 𝓝[{z | 0 ≤ z.im}] (φ x)) ∧
      ∃ d > 0, HasDerivAt (fun y : ℝ => (φ y).re) d x := by
  obtain ⟨g, hg, hgu, hgl⟩ := N4_1.reflection_conj φ x δ hδ hc hd hr
  have hx0 : (x : ℂ).im = 0 := Complex.ofReal_im x
  have hxm : (x : ℂ) ∈ ball (x : ℂ) δ := mem_ball_self hδ
  have hgr : ∀ z ∈ ball (x : ℂ) δ, z.im = 0 → (g z).im = 0 := fun z hz h => by rw [hgu z hz h.ge]; exact hr z hz h
  obtain ⟨d, hd0, hdg⟩ := N4_6PositiveReal.reflected_deriv_positive hδ hg hgr
    (fun z hz => by
      show 0 < (g z).im
      rw [hgu z hz.1 (le_of_lt hz.2)]; exact hu z hz.1 hz.2)
    (fun z hz w hw e => by
      rw [hgu z hz.1 (le_of_lt hz.2), hgu w hw.1 (le_of_lt hw.2)] at e
      exact hi ⟨hz.1, hz.2⟩ ⟨hw.1, hw.2⟩ e)
  have hA := hg.analyticOnNhd isOpen_ball
  have hS : HasStrictDerivAt g (deriv g x) (x : ℂ) := (hA _ hxm).hasStrictDerivAt
  have hne : deriv g x ≠ 0 := by rw [hdg]; exact_mod_cast hd0.ne'
  -- one ball on which the reflected map is injective
  have hS' := hS.hasStrictFDerivAt_equiv hne
  have e1 : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ (hS'.toOpenPartialHomeomorph g).source :=
    (hS'.toOpenPartialHomeomorph g).open_source.mem_nhds hS'.mem_toOpenPartialHomeomorph_source
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff_ball.1 e1
  set r := min η δ / 2 with hrdef
  have hm0 : 0 < min η δ := lt_min hη hδ
  have hr0 : 0 < r := by positivity
  have hrη : closedBall (x : ℂ) r ⊆ ball (x : ℂ) η := closedBall_subset_ball (by have := min_le_left η δ; linarith)
  have hrδ : closedBall (x : ℂ) r ⊆ ball (x : ℂ) δ := closedBall_subset_ball (by have := min_le_right η δ; linarith)
  have hgi : InjOn g (closedBall (x : ℂ) r) := fun z hz w hw e =>
    (hS'.toOpenPartialHomeomorph g).injOn (H z (hrη hz)) (H w (hrη hw)) e
  refine ⟨r, hr0, by have := min_le_right η δ; linarith, ?_, ?_, ?_⟩
  · intro z hz w hw e
    refine hgi hz.1 hw.1 ?_
    rw [hgu z (hrδ hz.1) hz.2, hgu w (hrδ hw.1) hw.2, e]
  · intro s hs hsr
    have hsb : ball (x : ℂ) s ⊆ closedBall (x : ℂ) r := ball_subset_closedBall.trans (closedBall_subset_closedBall hsr)
    have hop : IsOpen (g '' ball (x : ℂ) s) :=
      SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball (hg.mono (hsb.trans hrδ)) (hgi.mono hsb)
    have hxg : φ x = g x := (hgu _ hxm hx0.ge).symm
    refine mem_nhdsWithin.2 ⟨g '' ball (x : ℂ) s, hop, ⟨x, mem_ball_self hs, hxg.symm⟩, ?_⟩
    rintro _ ⟨⟨z, hz, rfl⟩, hzi⟩
    have hz' : 0 ≤ z.im := by
      by_contra hneg
      exact not_lt.2 (show 0 ≤ (g z).im from hzi) (N4_1.im_neg_of_lower hu hgl (hrδ (hsb hz)) (not_le.1 hneg))
    exact ⟨z, ⟨ball_subset_closedBall hz, hz'⟩, (hgu z (hrδ (hsb hz)) hz').symm⟩
  · refine ⟨d, hd0, ?_⟩
    have h1 : HasDerivAt (fun y : ℝ => (g y).re) (deriv g x).re x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hS.hasDerivAt.comp_ofReal
    rw [hdg, Complex.ofReal_re] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(Complex.continuous_ofReal.tendsto x).eventually (isOpen_ball.mem_nhds hxm)] with y hy
    show (φ y).re = (g y).re
    rw [hgu _ hy (Complex.ofReal_im y).ge]

/-- A map of the closed half-plane which is injective in the open one. -/
structure Inc (Φ : SphereMap) : Prop where
  cont : ContinuousOn Φ (closure half)
  up : MapsTo Φ half half
  inj : InjOn Φ half
  diff : DifferentiableOn ℂ (localCoord Φ) H

variable {Φ : SphereMap}

theorem Inc.maps (h : Inc Φ) : MapsTo Φ (closure half) (closure half) := fun p hp =>
  closure_mono h.up.image_subset (h.cont.image_closure ⟨p, hp, rfl⟩)

/-- **Near a point where the map is real.** -/
theorem Inc.near (h : Inc Φ) {y : ℝ} (hy : ∀ᶠ x in 𝓝 y, Φ (realPt x) ∈ range realPt) :
    (∃ r > 0, ∀ s > 0, s ≤ r → let B := pt '' (closedBall (y : ℂ) s ∩ closure H)
      ContinuousOn Φ B ∧ InjOn Φ B ∧ Φ '' B ∈ 𝓝[closure half] (Φ (realPt y))) ∧
    ∃ d > 0, HasDerivAt (fun x : ℝ => (value (Φ (realPt x))).re) d y := by
  obtain ⟨v, hv⟩ := hy.self_of_nhds
  have clH : ∀ z : ℂ, z ∈ closure H ↔ 0 ≤ z.im := fun z => N29_7Fin.mem_clH
  have hcl : ∀ z : ℂ, 0 ≤ z.im → pt z ∈ closure half := fun z hz => N4_5.pt_mem_closure_half hz
  -- a half ball on which the map is finite, and real on the diameter
  have hfin : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] (y : ℂ), Φ (pt z) ≠ pole := by
    have h1 : ContinuousWithinAt (Φ ∘ pt) {z : ℂ | 0 ≤ z.im} (y : ℂ) :=
      ContinuousWithinAt.comp (f := pt) (h.cont (pt (y : ℂ)) (realPt_mem y)) OnePoint.continuous_coe.continuousWithinAt fun z hz => hcl z hz
    refine h1.eventually (isOpen_compl_singleton.mem_nhds ?_)
    show Φ (realPt y) ≠ pole
    rw [← hv]; exact OnePoint.coe_ne_infty _
  obtain ⟨δ₁, h1, hf⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hfin)
  obtain ⟨δ₂, h2, hre⟩ := Metric.eventually_nhds_iff_ball.1 hy
  set δ := min δ₁ δ₂ with hδdef
  have hδ : 0 < δ := lt_min h1 h2
  have hval : ∀ z ∈ ball (y : ℂ) δ, 0 ≤ z.im → pt (localCoord Φ z) = Φ (pt z) := fun z hz hi =>
    N4_5.pt_value' (hf z (ball_subset_ball (min_le_left _ _) hz) hi)
  have hreq : ∀ z : ℂ, z.im = 0 → z = ((z.re : ℝ) : ℂ) := fun z hz => Complex.ext (by simp) (by simp [hz])
  obtain ⟨r, hr, hrδ, a, b, c⟩ := half_local (φ := localCoord Φ) hδ
    (fun z hz => by
      have h3 : ContinuousWithinAt (Φ ∘ pt) (ball (y : ℂ) δ ∩ {z | 0 ≤ z.im}) z :=
        (h.cont _ (hcl z hz.2)).comp OnePoint.continuous_coe.continuousWithinAt fun w hw => hcl w hw.2
      exact ContinuousAt.comp_continuousWithinAt (g := value) (f := Φ ∘ pt)
        (N4_5.continuousAt_value (hf z (ball_subset_ball (min_le_left _ _) hz.1) hz.2)) h3)
    (h.diff.mono fun z hz => hz.2)
    (fun z hz hi => by
      have h3 : z.re ∈ ball y δ₂ := by
        have h4 : |z.re - y| ≤ ‖z - (y : ℂ)‖ := by
          simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z - (y : ℂ))
        rw [mem_ball, Real.dist_eq]
        refine h4.trans_lt ?_
        have := mem_ball.1 hz
        rw [Complex.dist_eq] at this
        exact this.trans_le (min_le_right _ _)
      obtain ⟨w, hw⟩ := hre _ h3
      have h5 : Φ (pt z) = pt (w : ℂ) := by rw [hreq z hi]; exact hw.symm
      show (value (Φ (pt z))).im = 0
      rw [h5]; exact Complex.ofReal_im w)
    (fun z hz hi => by
      obtain ⟨w, hw, e⟩ := h.up (show pt z ∈ half from ⟨z, hi, rfl⟩)
      show 0 < (value (Φ (pt z))).im
      rw [← e]; exact hw)
    (fun z hz w hw e => by
      have h3 : Φ (pt z) = Φ (pt w) := by
        rw [← hval z hz.1 (le_of_lt hz.2), ← hval w hw.1 (le_of_lt hw.2), e]
      exact OnePoint.coe_injective (h.inj ⟨z, hz.2, rfl⟩ ⟨w, hw.2, rfl⟩ h3))
  have hsb : ∀ s ≤ r, closedBall (y : ℂ) s ⊆ ball (y : ℂ) δ := fun s hs => closedBall_subset_ball (hs.trans_lt hrδ)
  refine ⟨⟨r, hr, fun s hs hsr => ⟨?_, ?_, ?_⟩⟩, c⟩
  · exact h.cont.mono (by rintro _ ⟨z, hz, rfl⟩; exact hcl z ((clH z).1 hz.2))
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    have hz2 := (clH z).1 hz.2
    have hw2 := (clH w).1 hw.2
    refine congrArg pt (a ⟨closedBall_subset_closedBall hsr hz.1, hz2⟩ ⟨closedBall_subset_closedBall hsr hw.1, hw2⟩ ?_)
    exact congrArg value e
  · have h3 := b s hs hsr
    have hy0 : (0 : ℝ) ≤ (y : ℂ).im := (Complex.ofReal_im y).ge
    rw [show Φ (realPt y) = pt (localCoord Φ y) from (hval _ (mem_ball_self hδ) hy0).symm]
    obtain ⟨U, hU, hxU, hsub⟩ := mem_nhdsWithin.1 h3
    refine mem_nhdsWithin.2 ⟨pt '' U, OnePoint.isOpenEmbedding_coe.isOpenMap _ hU, ⟨_, hxU, rfl⟩, ?_⟩
    rintro _ ⟨⟨w, hw, rfl⟩, hcw⟩
    obtain ⟨z, hz, e⟩ := hsub ⟨hw, N1_1.mem_closure_half hcw⟩
    refine ⟨pt z, ⟨z, ⟨hz.1, (clH z).2 hz.2⟩, rfl⟩, ?_⟩
    rw [← hval z (hsb s hsr hz.1) hz.2, e]

variable {J : Set ℝ}

/-- **The map is increasing** on an interval where it is real. -/
theorem Inc.mono (h : Inc Φ) (ho : IsOpen J) (hJ : J.OrdConnected) (hr : ∀ y ∈ J, Φ (realPt y) ∈ range realPt) :
    StrictMonoOn (fun x : ℝ => (value (Φ (realPt x))).re) J := by
  have h1 : ∀ y ∈ J, ∃ d > 0, HasDerivAt (fun x : ℝ => (value (Φ (realPt x))).re) d y := fun y hy =>
    (h.near (Filter.mem_of_superset (ho.mem_nhds hy) hr)).2
  refine strictMonoOn_of_deriv_pos hJ.convex (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨d, -, hd⟩ := h1 y hy
    exact hd.continuousAt.continuousWithinAt
  · obtain ⟨d, hd0, hd⟩ := h1 y (interior_subset hy)
    rw [hd.deriv]; exact hd0

/-- **No other point has the value of such a point.** -/
theorem Inc.sep (h : Inc Φ) {y : ℝ} (hy : ∀ᶠ x in 𝓝 y, Φ (realPt x) ∈ range realPt) {p : Sph} (hp : p ∈ closure half)
    (hne : p ≠ realPt y) : Φ p ≠ Φ (realPt y) := by
  intro e
  obtain ⟨⟨r, hr, H⟩, -⟩ := h.near hy
  obtain ⟨δ, hδ, hre⟩ := Metric.eventually_nhds_iff_ball.1 hy
  -- a small closed half ball without the other point
  obtain ⟨s, hs, hsr, hsδ, hps⟩ : ∃ s > 0, s ≤ r ∧ s < δ ∧ p ∉ pt '' closedBall (y : ℂ) s := by
    rcases hc : p with _ | z
    · refine ⟨min r (δ / 2), lt_min hr (by linarith), min_le_left _ _, (min_le_right _ _).trans_lt (by linarith), ?_⟩
      rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw
    · have hz : 0 < dist z (y : ℂ) := dist_pos.2 fun e' => hne (by rw [hc]; exact congrArg pt e')
      have hm : 0 < min r (min (δ / 2) (dist z (y : ℂ) / 2)) := lt_min hr (lt_min (by linarith) (by linarith))
      refine ⟨_, hm, min_le_left _ _, ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith), ?_⟩
      rintro ⟨w, hw, e'⟩
      have e2 : w = z := OnePoint.coe_injective e'
      rw [e2, mem_closedBall] at hw
      have := hw.trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
  obtain ⟨-, -, hN⟩ := H s hs hsr
  have hcp : IsCompact (pt '' closedBall (y : ℂ) s) := (isCompact_closedBall _ _).image OnePoint.continuous_coe
  have h1 : ∀ᶠ q in 𝓝[half] p, q ∉ pt '' closedBall (y : ℂ) s :=
    nhdsWithin_le_nhds (hcp.isClosed.isOpen_compl.mem_nhds hps)
  have h2 : Tendsto Φ (𝓝[half] p) (𝓝[closure half] (Φ p)) :=
    tendsto_nhdsWithin_iff.2 ⟨(h.cont p hp).tendsto.mono_left (nhdsWithin_mono _ subset_closure),
      eventually_nhdsWithin_of_forall fun q hq => subset_closure (h.up hq)⟩
  rw [e] at h2
  haveI : (𝓝[half] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
  obtain ⟨q, hq1, hq2, hq⟩ := (h1.and ((h2.eventually hN).and self_mem_nhdsWithin)).exists
  obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := hq2
  rcases (N29_7Fin.mem_clH.1 hz.2).eq_or_lt with hi | hi
  · have h3 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← hi])
    have h4 : z.re ∈ ball y δ := by
      rw [mem_ball, Real.dist_eq]
      have h5 : |z.re - y| ≤ ‖z - (y : ℂ)‖ := by
        simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z - (y : ℂ))
      have h6 := mem_closedBall.1 hz.1
      rw [Complex.dist_eq] at h6
      linarith
    obtain ⟨w, hw⟩ := hre _ h4
    have h7 := h.up hq
    rw [← hz', h3] at h7
    exact realPt_not_half w (by rw [hw]; exact h7)
  · have h3 : pt z = q := h.inj ⟨z, hi, rfl⟩ hq hz'
    exact hq1 ⟨z, hz.1, h3⟩

end IGBlueprint.Lib.N63_1Fin
