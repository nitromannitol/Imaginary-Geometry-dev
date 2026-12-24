import IGBlueprint.Lib.N25_6JordanEnds
import IGBlueprint.Lib.N1_3Bare
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N35_3PolePush
import IGBlueprint.Tubes

/-!
# Node 11.4: a fixed domain inside a box

The image of the rectangle `(-1, r) × (-2, 2)` of a box frame under a homeomorphism into the half-plane
(followed by the change of the two ends) is a chord region with no marks, launched at the image of `r`
and aimed at the image of `-1`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric OnePoint
open InteractingSLE.WangWu InteractingSLE.Foundations.Schoenflies

namespace IGBlueprint.Lib.N11_4FC
open IGBlueprint IGBlueprint.Lib

/-- The rectangle of the fixed domain. -/
def rect (r : ℝ) : Set ℂ := {z | z.re ∈ Ioo (-1) r ∧ |z.im| < 2}

theorem rect_eq (r : ℝ) : rect r = Complex.reCLM ⁻¹' Ioo (-1) r ∩ Complex.imCLM ⁻¹' Ioo (-2) 2 := by
  ext z
  simp [rect, abs_lt]

theorem rect_open (r : ℝ) : IsOpen (rect r) := by
  rw [rect_eq]
  exact (isOpen_Ioo.preimage Complex.reCLM.continuous).inter
    (isOpen_Ioo.preimage Complex.imCLM.continuous)

theorem rect_convex (r : ℝ) : Convex ℝ (rect r) := by
  rw [rect_eq]
  exact ((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap)

theorem rect_bounded (r : ℝ) : Bornology.IsBounded (rect r) := by
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1 + |r| + 2)).subset fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  have h1 : |z.re| ≤ 1 + |r| :=
    abs_le.2 ⟨by linarith [hz.1.1, abs_nonneg r], by linarith [hz.1.2, le_abs_self r]⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [hz.2])

theorem rect_nonempty {r : ℝ} (hr : -1 < r) : (rect r).Nonempty := by
  refine ⟨⟨(r - 1) / 2, 0⟩, ⟨?_, ?_⟩, by norm_num⟩
  · show -1 < (r - 1) / 2
    linarith
  · show (r - 1) / 2 < r
    linarith

/-- The two marked points lie on the boundary of the rectangle. -/
theorem mem_frontier {r x : ℝ} (hr : -1 < r) (hx : x = r ∨ x = -1) :
    (⟨x, 0⟩ : ℂ) ∈ frontier (rect r) := by
  rw [(rect_open r).frontier_eq]
  refine ⟨?_, fun h => ?_⟩
  · rw [rect, Metric.mem_closure_iff]
    intro ε hε
    set d := min (ε / 2) ((r + 1) / 2) with hd
    have hd0 : 0 < d := lt_min (by linarith) (by linarith)
    have hdε : d < ε := (min_le_left _ _).trans_lt (by linarith)
    have hdr : d < r + 1 := (min_le_right _ _).trans_lt (by linarith)
    rcases hx with rfl | rfl
    · refine ⟨⟨x - d, 0⟩, ⟨⟨?_, ?_⟩, by norm_num⟩, ?_⟩
      · show -1 < x - d
        linarith
      · show x - d < x
        linarith
      · rw [Complex.dist_of_im_eq (show (⟨x, 0⟩ : ℂ).im = (⟨x - d, 0⟩ : ℂ).im from rfl), Real.dist_eq]
        simpa [abs_of_pos hd0] using hdε
    · refine ⟨⟨-1 + d, 0⟩, ⟨⟨?_, ?_⟩, by norm_num⟩, ?_⟩
      · show -1 < -1 + d
        linarith
      · show -1 + d < r
        linarith
      · rw [Complex.dist_of_im_eq (show (⟨-1, 0⟩ : ℂ).im = (⟨-1 + d, 0⟩ : ℂ).im from rfl),
          Real.dist_eq]
        simpa [abs_of_pos hd0] using hdε
  · rcases hx with rfl | rfl
    · exact lt_irrefl x h.1.2
    · exact lt_irrefl (-1 : ℝ) h.1.1

/-- The image of the rectangle is the inside of a Jordan curve. -/
theorem jordan_image (H : ℂ ≃ₜ ℂ) {r : ℝ} (hr : -1 < r) :
    LQGMetric.JordanMap.IsJordanCurve (H '' frontier (rect r)) ∧
      jordanIn (H '' frontier (rect r)) = H '' rect r := by
  obtain ⟨g, -, -, hg⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (rect_convex r) (by rw [(rect_open r).interior_eq]; exact rect_nonempty hr) (rect_bounded r)
  have hfr : g.symm '' sphere (0 : ℂ) 1 = frontier (rect r) := by
    rw [← hg]
    exact g.toEquiv.symm_image_image _
  have hJ : LQGMetric.JordanMap.IsJordanCurve (H '' frontier (rect r)) := by
    refine ⟨H ∘ g.symm, (H.continuous.comp g.symm.continuous).continuousOn,
      (H.injective.comp g.symm.injective).injOn, ?_⟩
    rw [image_comp, hfr]
  refine ⟨hJ, ?_⟩
  set V := H '' rect r with hV
  have hVo : IsOpen V := H.isOpenMap _ (rect_open r)
  have hVc : IsConnected V :=
    ((rect_convex r).isConnected (rect_nonempty hr)).image _ H.continuous.continuousOn
  have hVfr : frontier V = H '' frontier (rect r) := (H.image_frontier _).symm
  obtain ⟨p, hp⟩ := hVc.nonempty
  have hD := InteractingSLE.connectedComponentIn_compl_frontier_eq hVo hVc hp
  rw [hVfr] at hD
  have hpΓ : p ∈ (H '' frontier (rect r))ᶜ := by
    have := hp
    rw [← hD] at this
    exact connectedComponentIn_subset _ _ this
  have hbd : Bornology.IsBounded V :=
    (((rect_bounded r).isCompact_closure.image H.continuous).isBounded).subset
      (image_mono subset_closure)
  have hpin : p ∈ jordanIn (H '' frontier (rect r)) := ⟨hpΓ, by rw [hD]; exact hbd⟩
  exact (InteractingSLE.WangWu.connectedComponentIn_eq_jordanIn hJ hpΓ hpin.2).symm.trans hD

theorem turn_continuous (e : End) : Continuous e.turn := by
  cases e
  · exact continuous_id
  · exact N17_2Rev.continuous_exchange

/-- The change of the two ends on finite points of the half-plane. -/
def turnC (e : End) (z : ℂ) : ℂ :=
  match e with
  | .bottom => z
  | .top => -z⁻¹

theorem turn_pt (e : End) {z : ℂ} (hz : 0 < z.im) : e.turn (pt z) = pt (turnC e z) := by
  cases e
  · rfl
  · exact N35_3.exchange_pt (fun h => by simp [h] at hz)

theorem turnC_im (e : End) {z : ℂ} (hz : 0 < z.im) : 0 < (turnC e z).im := by
  cases e
  · exact hz
  · show 0 < (-z⁻¹).im
    have h0 : z ≠ 0 := fun h => by simp [h] at hz
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.2 h0)

theorem turnC_diff (e : End) : DifferentiableOn ℂ (turnC e) {z : ℂ | 0 < z.im} := by
  cases e
  · exact differentiableOn_id
  · exact (differentiableOn_id.inv fun z hz h => by
      have h0 : z = 0 := h
      subst h0
      exact absurd (show (0 : ℝ) < (0 : ℂ).im from hz) (by simp)).neg

theorem turnC_inj (e : End) : InjOn (turnC e) {z : ℂ | 0 < z.im} := by
  cases e
  · exact Function.injective_id.injOn
  · intro z _ w _ h
    exact inv_injective (neg_injective h)

/-- **The fixed domain of a box.** -/
theorem exists_fixed (H : ℂ ≃ₜ ℂ) (e : End) {r : ℝ} (hr : -1 < r)
    (hH : ∀ z ∈ closure (rect r), 0 < (H z).im) :
    ∃ d : ChordData, d.good ∧ d.w = Word.bare ∧ d.launch = e.turn (pt (H ⟨r, 0⟩)) ∧
      d.goal = e.turn (pt (H ⟨-1, 0⟩)) ∧ d.region = (fun z => e.turn (pt (H z))) '' rect r := by
  obtain ⟨hJ, hin⟩ := jordan_image H hr
  have hne : H ⟨r, 0⟩ ≠ H ⟨-1, 0⟩ := fun h => by
    have := congrArg Complex.re (H.injective h)
    change r = -1 at this
    linarith
  obtain ⟨Φ, hΦc, -, hΦim, hΦ0, hΦ1, hΦ⟩ := N25_6.exists_two_ended_jordan_chart hJ
    (mem_image_of_mem H (mem_frontier hr (Or.inl rfl)))
    (mem_image_of_mem H (mem_frontier hr (Or.inr rfl))) hne
  rw [hin] at hΦim hΦ
  have hcl : closure (H '' rect r) = H '' closure (rect r) := (H.image_closure _).symm
  have hU : ∀ w ∈ H '' rect r, 0 < w.im := by
    rintro w ⟨z, hz, rfl⟩
    exact hH z (subset_closure hz)
  have hHo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hval : ∀ z : ℂ, 0 < z.im →
      localCoord Φ z ∈ H '' rect r ∧ Φ (pt z) = pt (localCoord Φ z) := by
    intro z hz
    have hmem : localCoord Φ z ∈ H '' rect r := hΦ.2.mapsTo hz
    have hΦz : Φ (pt z) ∈ pt '' closure (H '' rect r) := by
      rw [← hΦim]
      exact mem_image_of_mem Φ (subset_closure (mem_image_of_mem pt hz))
    obtain ⟨w, -, hw⟩ := hΦz
    refine ⟨hmem, ?_⟩
    have : localCoord Φ z = w := by
      show value (Φ (pt z)) = w
      rw [← hw]
      rfl
    rw [this, hw]
  set f : SphereMap := e.turn ∘ Φ with hf
  set φ : ℂ → ℂ := turnC e ∘ localCoord Φ with hφ
  have hfφ : ∀ z : ℂ, 0 < z.im → f (pt z) = pt (φ z) := by
    intro z hz
    show e.turn (Φ (pt z)) = pt (turnC e (localCoord Φ z))
    rw [(hval z hz).2, turn_pt e (hU _ (hval z hz).1)]
  have hmaps : MapsTo (localCoord Φ) {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} :=
    fun z hz => hU _ (hval z hz).1
  have hd : DifferentiableOn ℂ φ {z : ℂ | 0 < z.im} := (turnC_diff e).comp hΦ.1 hmaps
  have hi : InjOn φ {z : ℂ | 0 < z.im} := (turnC_inj e).comp hΦ.2.injOn hmaps
  have hc : ContinuousOn f (closure half) := (turn_continuous e).comp_continuousOn hΦc
  have hreg : f '' half = (fun z => e.turn (pt (H z))) '' rect r := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨y, hy, he⟩ := (hval z hz).1
      refine ⟨y, hy, ?_⟩
      show e.turn (pt (H y)) = e.turn (Φ (pt z))
      rw [he, (hval z hz).2]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, he⟩ := hΦ.2.surjOn (mem_image_of_mem H hy)
      refine ⟨pt z, mem_image_of_mem pt hz, ?_⟩
      show e.turn (Φ (pt z)) = e.turn (pt (H y))
      rw [(hval z hz).2, he]
  have hfpt : f '' half = pt '' (φ '' {z : ℂ | 0 < z.im}) := by
    show f '' (pt '' {z : ℂ | 0 < z.im}) = _
    rw [image_image, image_image]
    exact image_congr fun z hz => hfφ z hz
  have hopen : IsOpen (φ '' {z : ℂ | 0 < z.im}) := by
    rcases AnalyticOnNhd.is_constant_or_isOpen (hd.analyticOnNhd hHo)
      (convex_halfSpace_im_gt 0).isPreconnected with ⟨w, hw⟩ | h
    · have h1 : Complex.I ∈ {z : ℂ | 0 < z.im} := by simp
      have h2 : 2 * Complex.I ∈ {z : ℂ | 0 < z.im} := by simp
      have h3 := hi h1 h2 ((hw _ h1).trans (hw _ h2).symm)
      have h4 := congrArg Complex.im h3
      norm_num at h4
    · exact h _ subset_rfl hHo
  have hhalf : IsRegion half :=
    ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo,
      ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩).image _
        OnePoint.continuous_coe.continuousOn⟩
  refine ⟨⟨Word.bare, f⟩, ⟨N1_3.bare_ready, ⟨⟨hhalf, ⟨?_, ?_⟩, ?_, hc.mono subset_closure, ?_⟩, hc⟩,
    ?_⟩, rfl, ?_, ?_, hreg⟩
  · show IsOpen (f '' half)
    rw [hfpt]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hopen
  · exact hhalf.2.image _ (hc.mono subset_closure)
  · refine InjOn.bijOn_image ?_
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    change f (pt z) = f (pt w) at h
    rw [hfφ z hz, hfφ w hw] at h
    rw [hi hz hw (OnePoint.coe_injective h)]
  · intro z hz _
    have hz' : 0 < z.im := N17_2Chart.mem_half.1 hz
    refine (hd.differentiableAt (hHo.mem_nhds hz')).congr_of_eventuallyEq ?_
    filter_upwards [hHo.mem_nhds hz'] with w hw
    show value (f (pt w)) = φ w
    rw [hfφ w hw]
    rfl
  · show f '' half ⊆ half
    rw [hfpt]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact N17_2Chart.mem_half.2 (turnC_im e (hmaps hz))
  · show e.turn (Φ (pt 0)) = e.turn (pt (H ⟨r, 0⟩))
    rw [hΦ0]
  · show e.turn (Φ pole) = e.turn (pt (H ⟨-1, 0⟩))
    rw [hΦ1]

end IGBlueprint.Lib.N11_4FC
