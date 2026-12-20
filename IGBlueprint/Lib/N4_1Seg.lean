import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N4_1Refl
import IGBlueprint.Lib.N4_1Transfer

/-! # Node 4.1, input L1: the observations of a launch are measurable (part two)

For a valid launch `A` of a valid nest `N` write `F = A.embed '' closure (inner cap)` and
`E = A.embed '' (inner edge)`.

* `base_nhd`: at a base point `x` of the inner cap off its edge, `F` contains a neighborhood of
  `A.embed (realPt x)` in the closed half-plane. The local coordinate of the embedding is
  continuous up to the base and real there; its Schwarz reflection is injective, hence open.
* `hloc_launch`, `segment_trace_subset`: so a path from `0` in the closed half-plane stays in `F`
  until it meets `E` (`N4_1Meas.run_mem_of_local`).
* `continuousOn_inverseOn`: the inverse of the embedding is continuous on `F`.
* `experiment_aemeasurable` (**L1**): the pair (segment, middle field) of a valid launch is an
  a.e. measurable function of the IG I coupling. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N4_1

open IGBlueprint

theorem isOpen_onSphere (U : Window) : IsOpen (onSphere U) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ U.2

theorem frontier_of_valid {A : Cap} (hA : A.valid) :
    frontier (onSphere A.inside) = A.edge.trace ∪ realPt '' A.flat :=
  hA.2.2.2.2.2.2.1

theorem realPt_mem_closure {A : Cap} (hA : A.valid) {x : ℝ} (hx : x ∈ A.flat) :
    realPt x ∈ closure (onSphere A.inside) := by
  apply frontier_subset_closure
  rw [frontier_of_valid hA]
  exact Or.inr ⟨x, hx, rfl⟩

/-- Near a base point of a cap off the edge: the upper half ball lies in the cap, the closed
half ball in its closure. -/
theorem nhd_inside {A : Cap} (hA : A.valid) {x : ℝ} (hx : x ∈ A.flat)
    (hxE : realPt x ∉ A.edge.trace) :
    ∃ ε > 0, (∀ w ∈ ball (x : ℂ) ε, 0 < w.im → pt w ∈ onSphere A.inside) ∧
      ∀ w ∈ ball (x : ℂ) ε, 0 ≤ w.im → pt w ∈ closure (onSphere A.inside) := by
  obtain ⟨z₀, hz₀, hU⟩ := hA.2.2.2.2.2.1
  set E := A.edge.trace
  have hEc : IsClosed E := (isCompact_trace _).isClosed
  have hO : IsOpen (((↑) : ℂ → Sph) ⁻¹' Eᶜ) := hEc.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO (x : ℂ) hxE
  set B := ball (x : ℂ) ε ∩ QuantumZipper.H with hB
  have hcl := realPt_mem_closure hA hx
  have hVo : IsOpen (pt '' ball (x : ℂ) ε) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  obtain ⟨q, hqV, hqU⟩ := mem_closure_iff.1 hcl _ hVo ⟨x, mem_ball_self hε, rfl⟩
  obtain ⟨z₁, hz₁b, rfl⟩ := hqV
  have hz₁H : z₁ ∈ QuantumZipper.H := by
    obtain ⟨z₂, hz₂, hz₂e⟩ := id hqU
    have : z₂ = z₁ := OnePoint.coe_injective hz₂e
    subst this
    exact inside_le_hWin hA hz₂
  have hBpre : IsPreconnected (pt '' B) :=
    ((Convex.inter (convex_ball _ _) (convex_halfSpace_im_gt 0)).isPreconnected).image _
      OnePoint.continuous_coe.continuousOn
  have hBsub : pt '' B ⊆ half \ E := by
    rintro _ ⟨z, ⟨hzb, hzH⟩, rfl⟩
    exact ⟨⟨z, hzH, rfl⟩, hball hzb⟩
  have hBin : pt '' B ⊆ onSphere A.inside := by
    rw [hU]
    have hq : pt z₁ ∈ connectedComponentIn (half \ E) z₀ := by rw [← hU]; exact hqU
    rw [connectedComponentIn_eq hq]
    exact hBpre.subset_connectedComponentIn ⟨z₁, ⟨hz₁b, hz₁H⟩, rfl⟩ hBsub
  refine ⟨ε, hε, fun w hw hwim => hBin ⟨w, ⟨hw, hwim⟩, rfl⟩, fun w hw hwim => ?_⟩
  have hwB : w ∈ closure B := by
    refine Metric.mem_closure_iff.2 fun δ hδ => ?_
    have hd : dist w (x : ℂ) < ε := hw
    set s := min δ (ε - dist w (x : ℂ)) / 2 with hs
    have hs0 : 0 < s := by
      have : 0 < min δ (ε - dist w (x : ℂ)) := lt_min hδ (by linarith)
      linarith
    have hsδ : s < δ := by
      have : min δ (ε - dist w (x : ℂ)) ≤ δ := min_le_left _ _
      linarith
    have hsε : s < ε - dist w (x : ℂ) := by
      have : min δ (ε - dist w (x : ℂ)) ≤ ε - dist w (x : ℂ) := min_le_right _ _
      have : 0 < ε - dist w (x : ℂ) := by linarith
      linarith
    have hds : dist w (w + s * Complex.I) = s := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    refine ⟨w + s * Complex.I, ⟨?_, ?_⟩, by rw [hds]; exact hsδ⟩
    · show dist (w + s * Complex.I) (x : ℂ) < ε
      calc dist (w + s * Complex.I) (x : ℂ) ≤ dist (w + s * Complex.I) w + dist w (x : ℂ) :=
            dist_triangle _ _ _
        _ = s + dist w (x : ℂ) := by rw [dist_comm, hds]
        _ < ε := by linarith
    · show 0 < (w + s * Complex.I).im
      have him : (w + s * Complex.I).im = w.im + s := by simp
      rw [him]
      linarith
  have hpw : pt w ∈ closure (pt '' B) :=
    map_mem_closure OnePoint.continuous_coe hwB (mapsTo_image _ _)
  exact closure_mono hBin hpw

/-! ### The embedding near the base -/

section Launch

variable {N : Nest} (hN : N.valid) {A : Launch} (hA : A.valid N)

include hN in
theorem onSphere_inner_subset : onSphere N.inner.inside ⊆ onSphere N.outer.inside :=
  hN.2.2.2.1.2.2.1.trans hN.2.2.2.2.2.2.1

include hN in
theorem closure_inner_subset :
    closure (onSphere N.inner.inside) ⊆ closure (onSphere N.outer.inside) :=
  closure_mono (onSphere_inner_subset hN)

include hA in
theorem embed_eq_pt_value {y : Sph} (hy : y ∈ closure (onSphere N.outer.inside)) :
    A.embed y = pt (value (A.embed y)) := by
  have hpole := hA.2.2.2.2.2.1
  rcases h : A.embed y with _ | z
  · exact absurd ⟨y, hy, h⟩ hpole
  · rfl

include hN in
theorem flat_mem_outer {x : ℝ} (hx : x ∈ N.inner.flat) : N.outer.l < x ∧ x < N.outer.r := by
  have h1 := hN.2.2.2.1.1
  have h2 := hN.2.2.2.1.2.1
  have h3 := hN.2.2.2.2.1
  have h4 := hN.2.2.2.2.2.1
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

include hA in
/-- **Near a base point off the edge, the image of the closed cap is a neighborhood in the
closed half-plane**, for a valid cap inside the outer one. -/
theorem base_nhd_cap {C : Cap} (hC : C.valid) (hCs : onSphere C.inside ⊆ onSphere N.outer.inside)
    (hCf : ∀ x ∈ C.flat, N.outer.l < x ∧ x < N.outer.r) {x : ℝ} (hx : x ∈ C.flat)
    (hxE : realPt x ∉ C.edge.trace) :
    ∃ V : Set Sph, IsOpen V ∧ A.embed (realPt x) ∈ V ∧
      V ∩ closure half ⊆ A.embed '' closure (onSphere C.inside) := by
  obtain ⟨ε0, hε0, hup0, hcl0⟩ := nhd_inside hC hx hxE
  obtain ⟨hxl, hxr⟩ := hCf x hx
  set δ := min ε0 (min (x - N.outer.l) (N.outer.r - x)) with hδdef
  have hδ : 0 < δ := lt_min hε0 (lt_min (by linarith) (by linarith))
  have hδε : ∀ w ∈ ball (x : ℂ) δ, w ∈ ball (x : ℂ) ε0 := fun w hw =>
    ball_subset_ball (min_le_left _ _) hw
  have hre : ∀ w ∈ ball (x : ℂ) δ, w.re ∈ N.outer.flat := by
    intro w hw
    have hd : dist w (x : ℂ) < δ := hw
    have hre : |w.re - x| < δ := by
      calc |w.re - x| = |(w - x).re| := by simp
        _ ≤ ‖w - x‖ := Complex.abs_re_le_norm _
        _ = dist w (x : ℂ) := (dist_eq_norm _ _).symm
        _ < δ := hd
    have h1 : δ ≤ x - N.outer.l := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ ≤ N.outer.r - x := (min_le_right _ _).trans (min_le_right _ _)
    rw [abs_lt] at hre
    exact ⟨by linarith, by linarith⟩
  set f := localCoord A.embed with hfdef
  have hdiff := hA.2.2.2.2.2.2.1
  have hwall := hA.2.2.2.2.2.2.2.2.2
  have hmono := hA.2.2.2.2.2.2.2.2.1
  have hupP : ∀ w ∈ ball (x : ℂ) δ, 0 < w.im → w ∈ points N.outer.inside := by
    intro w hw hwi
    obtain ⟨z, hz, hzw⟩ := hCs (hup0 w (hδε w hw) hwi)
    have : z = w := OnePoint.coe_injective hzw
    rw [← this]
    exact hz
  have hreal : ∀ w ∈ ball (x : ℂ) δ, w.im = 0 →
      A.embed (pt w) = realPt (A.wall w.re) ∧ f w = (A.wall w.re : ℂ) := by
    intro w hw hwi
    have hwe : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hwi])
    have h := hwall w.re (hre w hw)
    have hpt : pt w = realPt w.re := by rw [hwe]; rfl
    refine ⟨by rw [hpt]; exact h, ?_⟩
    show value (A.embed (pt w)) = _
    rw [hpt, h]
    rfl
  have hupI : ∀ w ∈ ball (x : ℂ) δ, 0 < w.im → 0 < (f w).im := fun w hw hwi =>
    (embed_pt hA (hupP w hw hwi)).2
  have hr : ∀ w ∈ ball (x : ℂ) δ, w.im = 0 → (f w).im = 0 := by
    intro w hw hwi
    rw [(hreal w hw hwi).2, Complex.ofReal_im]
  have hcl : ∀ w ∈ ball (x : ℂ) δ, 0 ≤ w.im → pt w ∈ closure (onSphere N.outer.inside) :=
    fun w hw hwi => closure_mono hCs (hcl0 w (hδε w hw) hwi)
  have hc : ContinuousOn f (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) := by
    intro w hw
    have hmem := hcl w hw.1 hw.2
    have h1 : ContinuousWithinAt (A.embed ∘ pt) (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) w :=
      (hA.2.2.1 (pt w) hmem).comp OnePoint.continuous_coe.continuousWithinAt
        (fun w' hw' => hcl w' hw'.1 hw'.2)
    have h2 : ContinuousAt value (A.embed (pt w)) := by
      rw [embed_eq_pt_value hA hmem]
      exact N1_1.continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (f := fun w => A.embed (pt w)) (x := w) h2 h1
  have hd : DifferentiableOn ℂ f (ball (x : ℂ) δ ∩ {z | 0 < z.im}) :=
    hdiff.mono fun w' hw' => hupP w' hw'.1 hw'.2
  have hinj : InjOn f (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) := by
    intro w₁ h₁ w₂ h₂ he
    rcases eq_or_lt_of_le (show 0 ≤ w₁.im from h₁.2) with i₁ | i₁ <;>
      rcases eq_or_lt_of_le (show 0 ≤ w₂.im from h₂.2) with i₂ | i₂
    · have e1 := (hreal w₁ h₁.1 i₁.symm).2
      have e2 := (hreal w₂ h₂.1 i₂.symm).2
      rw [e1, e2] at he
      have hre' := hmono.injOn (hre w₁ h₁.1) (hre w₂ h₂.1) (Complex.ofReal_injective he)
      exact Complex.ext hre' (by rw [← i₁, ← i₂])
    · have := hupI w₂ h₂.1 i₂
      rw [← he, hr w₁ h₁.1 i₁.symm] at this
      exact absurd this (lt_irrefl 0)
    · have := hupI w₁ h₁.1 i₁
      rw [he, hr w₂ h₂.1 i₂.symm] at this
      exact absurd this (lt_irrefl 0)
    · exact injOn_localCoord hA (hupP w₁ h₁.1 i₁) (hupP w₂ h₂.1 i₂) he
  obtain ⟨g, hg, hgf, hgc⟩ := reflection_conj f x δ hδ hc hd hr
  have hginj : InjOn g (ball (x : ℂ) δ) := injOn_reflection hupI hr hinj hgf hgc
  have hgo : IsOpen (g '' ball (x : ℂ) δ) :=
    SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball hg hginj
  refine ⟨pt '' (g '' ball (x : ℂ) δ), OnePoint.isOpenEmbedding_coe.isOpenMap _ hgo, ?_, ?_⟩
  · have hx0 : ((x : ℂ)).im = 0 := Complex.ofReal_im x
    have hxb : (x : ℂ) ∈ ball (x : ℂ) δ := mem_ball_self hδ
    refine ⟨g x, ⟨x, hxb, rfl⟩, ?_⟩
    rw [hgf _ hxb hx0.ge, (hreal _ hxb hx0).2, Complex.ofReal_re, hwall x (hre _ hxb)]
    rfl
  · rintro _ ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, hh⟩
    have hgz := N1_1.mem_closure_half hh
    have hzi : 0 ≤ z.im := by
      by_contra hneg
      push_neg at hneg
      have := im_neg_of_lower hupI hgc hz hneg
      have h0 : 0 ≤ (g z).im := hgz
      linarith
    refine ⟨pt z, hcl0 z (hδε z hz) hzi, ?_⟩
    rw [hgf z hz hzi, embed_eq_pt_value hA (hcl z hz hzi)]
    rfl

include hA in
theorem hloc_cap {C : Cap} (hC : C.valid) (hCs : onSphere C.inside ⊆ onSphere N.outer.inside)
    (hCf : ∀ x ∈ C.flat, N.outer.l < x ∧ x < N.outer.r) :
    ∀ p ∈ A.embed '' closure (onSphere C.inside), p ∉ A.embed '' C.edge.trace →
      ∃ V : Set Sph, IsOpen V ∧ p ∈ V ∧
        V ∩ closure half ⊆ A.embed '' closure (onSphere C.inside) := by
  rintro _ ⟨y, hy, rfl⟩ hpE
  have hyE : y ∉ C.edge.trace := fun h => hpE ⟨y, h, rfl⟩
  by_cases hyi : y ∈ onSphere C.inside
  · obtain ⟨z, hz, rfl⟩ := hyi
    have hsub : points C.inside ⊆ points N.outer.inside := points_subset_of_onSphere hCs
    have hdiff := hA.2.2.2.2.2.2.1
    refine ⟨pt '' (localCoord A.embed '' points C.inside),
      OnePoint.isOpenEmbedding_coe.isOpenMap _
        (SmallGammaGeodesics.CC.isOpen_image_conf C.inside.isOpen (hdiff.mono hsub)
          ((injOn_localCoord hA).mono hsub)), ?_, ?_⟩
    · rw [(embed_pt hA (hsub hz)).1]
      exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · rintro _ ⟨⟨_, ⟨z', hz', rfl⟩, rfl⟩, -⟩
      exact ⟨pt z', subset_closure ⟨z', hz', rfl⟩, (embed_pt hA (hsub hz')).1⟩
  · have hfr : y ∈ frontier (onSphere C.inside) := by
      rw [(isOpen_onSphere _).frontier_eq]
      exact ⟨hy, hyi⟩
    rw [frontier_of_valid hC] at hfr
    rcases hfr with hyE' | ⟨x, hx, rfl⟩
    · exact absurd hyE' hyE
    · exact base_nhd_cap hA hC hCs hCf hx hyE

include hN hA in
theorem hloc_launch :
    ∀ p ∈ A.embed '' closure (onSphere N.inner.inside), p ∉ A.embed '' N.inner.edge.trace →
      ∃ V : Set Sph, IsOpen V ∧ p ∈ V ∧
        V ∩ closure half ⊆ A.embed '' closure (onSphere N.inner.inside) :=
  hloc_cap hA hN.1 (onSphere_inner_subset hN) fun _ hx => flat_mem_outer hN hx

include hN hA in
theorem isCompact_F : IsCompact (A.embed '' closure (onSphere N.inner.inside)) :=
  isClosed_closure.isCompact.image_of_continuousOn (hA.2.2.1.mono (closure_inner_subset hN))

include hN hA in
theorem isClosed_E : IsClosed (A.embed '' N.inner.edge.trace) := by
  have hsub : N.inner.edge.trace ⊆ closure (onSphere N.outer.inside) := by
    refine Subset.trans ?_ (closure_inner_subset hN)
    refine Subset.trans ?_ frontier_subset_closure
    rw [frontier_of_valid hN.1]
    exact subset_union_left
  exact ((isCompact_trace _).image_of_continuousOn (hA.2.2.1.mono hsub)).isClosed

include hN hA in
/-- **The path until the inner edge image stays in the image of the closed inner cap.** -/
theorem segment_trace_subset {c : Curve} (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half) :
    (c.through (A.embed '' N.inner.edge.trace)).trace ⊆
      A.embed '' closure (onSphere N.inner.inside) := by
  refine through_trace_subset_of_local (isCompact_F hN hA).isClosed (hloc_launch hN hA) ?_ hc
  have h0' : c.run 0 = pt 0 := h0
  rw [h0', ← hA.2.1]
  refine ⟨pt 0, ?_, rfl⟩
  exact realPt_mem_closure hN.1 ⟨hN.1.1.le, hN.1.2.1.le⟩

include hN hA in
/-- **The inverse of the embedding is continuous on the image of the closed inner cap.** -/
theorem continuousOn_inverseOn :
    ContinuousOn (InverseOn A.embed (closure (onSphere N.outer.inside)))
      (A.embed '' closure (onSphere N.inner.inside)) := by
  set K0 := closure (onSphere N.inner.inside)
  set Kout := closure (onSphere N.outer.inside)
  set Inv := InverseOn A.embed Kout
  have hinj := hA.2.2.2.1
  have hK0 : K0 ⊆ Kout := closure_inner_subset hN
  -- on the image, `Inv` is the inverse
  have hInv : ∀ x ∈ K0, Inv (A.embed x) = x := by
    intro x hx
    have hex : ∃ y, y ∈ Kout ∧ A.embed y = A.embed x := ⟨x, hK0 hx, rfl⟩
    have hs := Classical.epsilon_spec hex
    exact hinj hs.1 (hK0 hx) hs.2
  refine continuousOn_iff_isClosed.2 fun t ht => ?_
  refine ⟨A.embed '' (t ∩ K0), ?_, ?_⟩
  · exact ((isClosed_closure.isCompact.inter_left ht).image_of_continuousOn
      (hA.2.2.1.mono (inter_subset_right.trans hK0))).isClosed
  · ext y
    constructor
    · rintro ⟨hyt, ⟨x, hx, rfl⟩⟩
      refine ⟨⟨x, ⟨?_, hx⟩, rfl⟩, ⟨x, hx, rfl⟩⟩
      have := hyt
      rw [mem_preimage, hInv x hx] at this
      exact this
    · rintro ⟨⟨x, ⟨hxt, hx⟩, rfl⟩, -⟩
      refine ⟨?_, ⟨x, hx, rfl⟩⟩
      rw [mem_preimage, hInv x hx]
      exact hxt

include hN hA in
/-- **The segment of a valid launch is a.e. measurable.** -/
theorem aemeasurable_segment {q : ℝ} (hq : 0 < q) :
    AEMeasurable (fun x : Curve × HField => A.segment N x.1) (paired q A.word) := by
  set E := A.embed '' N.inner.edge.trace
  set F := A.embed '' closure (onSphere N.inner.inside)
  have hΦ : Measurable fun x : Curve × HField => x.1.through E :=
    (N37_3.measurable_through (isClosed_E hN hA)).comp measurable_fst
  have hae : ∀ᵐ c ∂(paired q A.word).map (fun x : Curve × HField => x.1.through E),
      c.trace ⊆ F := by
    refine (ae_map_iff hΦ.aemeasurable
      (N17_2Chart.isClosed_traceIn (isCompact_F hN hA).isClosed).measurableSet).2 ?_
    filter_upwards [ae_paired_geom hq hA.1.1] with x hx
    exact segment_trace_subset hN hA hx.1 hx.2
  have hmap := N17_2Chart.aemeasurable_map (isCompact_F hN hA) (continuousOn_inverseOn hN hA) hae
  exact hmap.comp_aemeasurable hΦ.aemeasurable

include hN hA in
/-- **L1: the observation of a valid launch is a.e. measurable.** -/
theorem experiment_aemeasurable {q : ℝ} (hq : 0 < q) :
    AEMeasurable (fun x : Curve × HField => (A.segment N x.1, A.localField N q x.2))
      (paired q A.word) :=
  (aemeasurable_segment hN hA hq).prodMk
    ((measurable_localField hN hA q).comp measurable_snd).aemeasurable

end Launch

/-- **The launch clause of node 4.1 from L2 and L3** (L1 is `experiment_aemeasurable`). -/
theorem launch_of {q : ℝ} (hq : 0 < q) {N : Nest} (hN : N.valid) {A B : Launch}
    (hA : A.valid N) (hB : B.valid N) (hE : Equivalent (A.experiment N q) (B.experiment N q))
    (hG : ∃ G, Measurable G ∧ A.agreement N q G) :
    Equivalent (A.experiment N q) (B.experiment N q) ∧
      ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G :=
  launch_close (experiment_aemeasurable hN hA hq) (experiment_aemeasurable hN hB hq) hE hG

end IGBlueprint.Lib.N4_1
