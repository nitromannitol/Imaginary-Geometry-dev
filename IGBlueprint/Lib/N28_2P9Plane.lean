import IGBlueprint.Lib.N28_2P9Def

/-!
# Node 28.2, piece P9: the cell ahead of a contact lies in the room behind it

`Room.inv_*`: the chart behind a contact has a continuous inverse on its closed image. `half_side`: a half-disc chart at
the contact stays on the side of the first line from which the second line arrives. `cell_sub`: the cell of the chart
ahead of the contact lies in the image of the room. `base_open`: a map which is flat at a base point is open there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2b

namespace IGBlueprint.Lib.N28_2P9

variable {W : Set ℂ} {e : Side} {p a : ℝ → ℂ} {τ t : ℝ} {f : ℂ → ℂ} {F : ℂ ≃ₜ ℂ} {σ : ℝ}

/-! ### The inverse of the chart -/

/-- The chart as a map of the closed half-plane is a closed embedding. -/
theorem Room.emb (hR : Room W e p a τ t f) : IsClosedEmbedding ((closure H).domRestrict f) := by
  have hc : Continuous ((closure H).domRestrict f) := continuousOn_iff_continuous_domRestrict.1 hR.cont
  have h1 : Tendsto ((closure H).domRestrict f) (cocompact _) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded]
    refine hR.far.comp (tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun x => x.2)⟩)
    rw [Metric.cobounded_eq_cocompact]
    exact isClosed_closure.isClosedEmbedding_subtypeVal.tendsto_cocompact
  have h2 : IsProperMap ((closure H).domRestrict f) := isProperMap_iff_tendsto_cocompact.2 ⟨hc, h1⟩
  exact .of_continuous_injective_isClosedMap hc (injOn_iff_injective.1 hR.inj) h2.isClosedMap

theorem Room.closed_image (hR : Room W e p a τ t f) : IsClosed (f '' closure H) := by
  rw [← range_domRestrict]; exact hR.emb.isClosed_range

theorem Room.inv_map (hR : Room W e p a τ t f) {w : ℂ} (hw : w ∈ closure H) : inv f (f w) = w :=
  hR.inj (inv_mem ⟨w, hw, rfl⟩) hw (inv_eq ⟨w, hw, rfl⟩)

theorem Room.inv_cont (hR : Room W e p a τ t f) : ContinuousOn (inv f) (f '' closure H) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous fun q : f '' closure H => (⟨inv f q, inv_mem q.2⟩ : closure H) := by
    refine hR.emb.isInducing.continuous_iff.2 (continuous_subtype_val.congr fun q => ?_)
    exact (inv_eq q.2).symm
  exact continuous_subtype_val.comp h1

theorem Room.injH (hR : Room W e p a τ t f) : InjOn f H := hR.inj.mono subset_closure

theorem Room.inv_back (hR : Room W e p a τ t f) {q : ℂ} (hq : q ∈ f '' H) : inv f q = N28_2FinPer.back f q := by
  obtain ⟨w, hw, rfl⟩ := hq
  rw [hR.inv_map (subset_closure hw), back_map hR.injH hw]

theorem Room.open_image (hR : Room W e p a τ t f) : IsOpen (f '' H) :=
  QuantumZipper.CA.isOpen_image_of_injOn' N28_2FinPer.isOpen_H hR.holo hR.injH

/-! ### Half-discs at the contact -/

theorem mem_clH {z : ℂ} : z ∈ closure H ↔ 0 ≤ z.im := by rw [clH]; rfl

theorem half_conv (ε : ℝ) : IsPreconnected (ball (0 : ℂ) ε ∩ H) :=
  ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected

/-- A real point of a disc is a limit of points of the upper half-disc. -/
theorem half_near {ε : ℝ} {x : ℝ} (hx : (x : ℂ) ∈ ball (0 : ℂ) ε) : (𝓝[ball (0 : ℂ) ε ∩ H] (x : ℂ)).NeBot := by
  rw [inter_comm, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx))]
  exact neBot_real x

theorem tendsto_real {l : Filter ℝ} {x : ℝ → ℝ} (hx : Tendsto x l (𝓝 0)) : Tendsto (fun v => (x v : ℂ)) l (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp hx
  rw [Complex.ofReal_zero] at h
  exact h

theorem up_le {z : ℂ} (hz : z ∈ H) : 0 ≤ z.im := le_of_lt (show (0 : ℝ) < z.im from hz)

/-- **A chart at the contact stays on the side from which the second line arrives.** -/
theorem half_side (hS : Spot W p a τ t F σ) {g : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hc : ContinuousOn g (ball (0 : ℂ) ε ∩ {z | 0 ≤ z.im})) (h0 : g 0 = p τ)
    (hW : ∀ z ∈ ball (0 : ℂ) ε, 0 < z.im → g z ∉ W)
    (hb : ∃ x : ℝ → ℝ, Tendsto x (𝓝[<] τ) (𝓝 0) ∧ ∀ᶠ v in 𝓝[<] τ, g (x v) = p v) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ z ∈ ball (0 : ℂ) δ, 0 < z.im → 0 < σ * (F (g z)).im := by
  have h0m : (0 : ℂ) ∈ ball (0 : ℂ) ε ∩ {z | 0 ≤ z.im} := ⟨mem_ball_self hε, by simp⟩
  have h1 : ∀ᶠ z in 𝓝[ball (0 : ℂ) ε ∩ {z | 0 ≤ z.im}] 0, (F (g z)).im = 0 → g z ∈ W := by
    have h2 := (hc 0 h0m).tendsto
    rw [h0] at h2
    exact h2.eventually hS.line
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨δ₀, hδ₀, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  set δ := min δ₀ ε with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ hε
  have hs : ball (0 : ℂ) δ ⊆ ball 0 δ₀ := ball_subset_ball (min_le_left _ _)
  have hs' : ball (0 : ℂ) δ ⊆ ball 0 ε := ball_subset_ball (min_le_right _ _)
  have hne : ∀ z ∈ ball (0 : ℂ) δ ∩ H, σ * (F (g z)).im ≠ 0 := fun z hz h => by
    have h3 : (F (g z)).im = 0 := (mul_eq_zero.1 h).resolve_left hS.sg
    exact hW z (hs' hz.1) hz.2 (h2 z (hs hz.1) ⟨hs' hz.1, up_le hz.2⟩ h3)
  have hcF : ContinuousOn (fun z => σ * (F (g z)).im) (ball (0 : ℂ) δ ∩ {z | 0 ≤ z.im}) :=
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
      (F.continuous.comp_continuousOn (hc.mono (inter_subset_inter_left _ hs'))))
  -- one point on the right side
  obtain ⟨x, hx, hx'⟩ := hb
  have hτb : ∀ᶠ v in 𝓝[<] τ, (x v : ℂ) ∈ ball (0 : ℂ) δ := (tendsto_real hx).eventually (ball_mem_nhds _ hδ0)
  obtain ⟨v, ⟨h3, h4⟩, h5⟩ := ((hx'.and hS.back).and hτb).exists
  have h6 : 0 < σ * (F (g (x v))).im := by rw [h3]; exact h4
  have h7 : ∀ᶠ z in 𝓝[ball (0 : ℂ) δ ∩ H] (x v : ℂ), 0 < σ * (F (g z)).im :=
    ((hcF (x v) ⟨h5, by simp⟩).mono (inter_subset_inter_right _ fun z hz => up_le hz)).tendsto.eventually_const_lt h6
  have := half_near h5
  obtain ⟨z₀, h8, h9⟩ := (h7.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ0, min_le_right _ _, fun z hz hz0 => ?_⟩
  by_contra! h10
  obtain ⟨w, hw, hw'⟩ := (half_conv δ).intermediate_value ⟨hz, hz0⟩ h9
    (hcF.mono (inter_subset_inter_right _ fun z hz => up_le hz)) ⟨h10, h8.le⟩
  exact hne w hw hw'

/-- A chart at the contact has values in every one-sided neighbourhood of the points of the first line on its base. -/
theorem half_touch {g : ℂ → ℂ} {δ ε : ℝ} (hδ : δ ≤ ε) (hc : ContinuousOn g (ball (0 : ℂ) ε ∩ {z | 0 ≤ z.im}))
    (hs : ∀ z ∈ ball (0 : ℂ) δ, 0 < z.im → 0 < σ * (F (g z)).im) {x : ℝ} (hx : (x : ℂ) ∈ ball (0 : ℂ) δ) {r : ℝ}
    (hr : 0 < r) : ∃ z ∈ H, F (g z) ∈ ball (F (g x)) r ∩ {w | 0 < σ * w.im} := by
  have := half_near hx
  have hs' : ball (0 : ℂ) δ ⊆ ball 0 ε := ball_subset_ball hδ
  have h1 : Tendsto (fun z => F (g z)) (𝓝[ball (0 : ℂ) δ ∩ H] (x : ℂ)) (𝓝 (F (g x))) :=
    (F.continuous.tendsto _).comp ((hc x ⟨hs' hx, by simp⟩).mono fun z hz => ⟨hs' hz.1, up_le hz.2⟩).tendsto
  obtain ⟨z, h2, h3⟩ := ((h1.eventually (ball_mem_nhds _ hr)).and self_mem_nhdsWithin).exists
  exact ⟨z, h3.2, h2, hs z h3.1 h3.2⟩

variable {D : Set ℂ} {u : ℂ} {N : Nest} {E : Side} {χ : ℂ → ℂ}

theorem outer_ball (hN : N.valid) :
    ∃ ε > 0, ∀ z ∈ ball (0 : ℂ) ε, 0 ≤ z.im → z ∈ closure (points N.outer.inside) := by
  obtain ⟨ε, hε, -, h⟩ := base_ball hN.2.2.1 (zero_mem_Ioo hN.2.2.1)
  exact ⟨ε, hε, by simpa using h⟩

theorem ahead_zero (hS : Spot W p a τ t F σ) (hN : N.valid) (hA : Ahead D W u N E p τ χ a t) : χ 0 = p τ := by
  obtain ⟨ε, hε, h1⟩ := outer_ball hN
  obtain ⟨x, hx, hx'⟩ := hA.ahead
  have h2 : Tendsto (fun r => (x r : ℂ)) (𝓝[>] t) (𝓝[closure (points N.outer.inside)] 0) := by
    have h3 := tendsto_real hx
    refine tendsto_nhdsWithin_iff.2 ⟨h3, ?_⟩
    filter_upwards [h3.eventually (ball_mem_nhds _ hε)] with r hr using h1 _ hr (by simp)
  have h3 := ((hA.cont 0 (h1 0 (mem_ball_self hε) (by simp))).tendsto.comp h2).congr' (hx'.mono fun r hr => hr.2)
  exact tendsto_nhds_unique h3 hS.start

/-- **The cell of the chart ahead lies in the room behind the contact.** -/
theorem cell_sub (hR : Room W e p a τ t f) (hS : Spot W p a τ t F σ) (hD : IsOpen D) (hDH : D ⊆ H) (hN : N.valid)
    (hA : Ahead D W u N E p τ χ a t) : cellOf D W u ⊆ f '' H := by
  refine N29_8Lens.sub_of_frontier isPreconnected_connectedComponentIn ?_ ?_
  · obtain ⟨ε, hε, h1⟩ := outer_ball hN
    have hcχ : ContinuousOn χ (ball (0 : ℂ) ε ∩ {z | 0 ≤ z.im}) := hA.cont.mono fun z hz => h1 z hz.1 hz.2
    have hcf : ContinuousOn f (ball (0 : ℂ) ε ∩ {z | 0 ≤ z.im}) := hR.cont.mono fun z hz => mem_clH.2 hz.2
    obtain ⟨x, hx, hx'⟩ := hA.back
    obtain ⟨y, hy, hy'⟩ := hR.back
    obtain ⟨δ, hδ, hδε, h2⟩ := half_side hS hε hcχ (ahead_zero hS hN hA)
      (fun z _ hz => (cell_sub_diff (hA.bij.mapsTo hz)).2) ⟨x, hx, hx'.mono fun _ h => h.2⟩
    obtain ⟨δ', hδ', hδε', h2'⟩ := half_side hS hε hcf hR.zero (fun z _ hz => hR.off z hz)
      ⟨y, hy, hy'.mono fun _ h => h.2⟩
    obtain ⟨q, hq, hq'⟩ := hA.ahead
    obtain ⟨q₁, hq₁, hq₁'⟩ := hR.ahead
    have hsm : ∀ {x : ℝ → ℝ}, Tendsto x (𝓝[>] t) (𝓝 0) → ∀ {δ : ℝ}, 0 < δ →
        ∀ᶠ r in 𝓝[>] t, (x r : ℂ) ∈ ball (0 : ℂ) δ :=
      fun hx _ hδ => (tendsto_real hx).eventually (ball_mem_nhds _ hδ)
    obtain ⟨r, ⟨⟨h3, h4⟩, h5, h6⟩, ⟨h7, h8⟩, h9, h10⟩ :=
      ((hS.ahead.and ((hq'.and (hsm hq hδ)))).and
        ((hq₁'.and (hsm hq₁ hδ')).and ((hsm hq hε).and self_mem_nhdsWithin))).exists
    -- a one-sided neighbourhood of the point `a r`
    have h11 : a r ∈ D := by rw [← h5.2]; exact hA.maps (h1 _ h9 (by simp))
    have h12 : ∀ᶠ w in 𝓝 (F (a r)), F.symm w ∈ D ∧ (F.symm w ∈ W → w.im = 0) := by
      have h13 : Tendsto F.symm (𝓝 (F (a r))) (𝓝 (a r)) := by
        simpa using F.symm.continuous.tendsto (F (a r))
      filter_upwards [h13.eventually (hD.mem_nhds h11), h13.eventually h4] with w g1 g2
      exact ⟨g1, fun g3 => by simpa using g2 g3⟩
    obtain ⟨ρ, hρ, h14⟩ := Metric.eventually_nhds_iff_ball.1 h12
    have hconv : IsPreconnected (ball (F (a r)) ρ ∩ {w | 0 < σ * w.im}) := by
      refine ((convex_ball _ _).inter ?_).isPreconnected
      have : {w : ℂ | 0 < σ * w.im} = Complex.imCLM.toLinearMap ⁻¹' {s : ℝ | 0 < σ * s} := rfl
      rw [this]
      refine Convex.linear_preimage ?_ _
      intro s hs s' hs' m n hm hn hmn
      have hs : 0 < σ * s := hs
      have hs' : 0 < σ * s' := hs'
      show 0 < σ * (m • s + n • s')
      simp only [smul_eq_mul]
      rcases eq_or_lt_of_le hm with h | h
      · have : n = 1 := by linarith
        rw [← h, this]; linarith
      · have := mul_pos h hs
        have := mul_nonneg hn hs'.le
        nlinarith
    set S : Set ℂ := F.symm '' (ball (F (a r)) ρ ∩ {w | 0 < σ * w.im}) with hSd
    have hSs : S ⊆ D \ W := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨g1, g2⟩ := h14 w hw.1
      refine ⟨g1, fun g3 => ?_⟩
      have g4 : 0 < σ * w.im := hw.2
      rw [g2 g3, mul_zero] at g4
      exact lt_irrefl _ g4
    have hSc : IsPreconnected S := hconv.image _ F.symm.continuous.continuousOn
    obtain ⟨z, hz, h15⟩ := half_touch (F := F) (σ := σ) hδε hcχ h2 h6 hρ
    obtain ⟨z', hz', h15'⟩ := half_touch (F := F) (σ := σ) hδε' hcf h2' h8 hρ
    rw [h5.2] at h15
    rw [h7.2] at h15'
    have h16 : χ z ∈ S := ⟨F (χ z), h15, by simp⟩
    have h17 : f z' ∈ S := ⟨F (f z'), h15', by simp⟩
    have h18 : S ⊆ cellOf D W u := by
      have h19 : χ z ∈ cellOf D W u := hA.bij.mapsTo hz
      rw [cellOf, connectedComponentIn_eq h19]
      exact hSc.subset_connectedComponentIn h16 hSs
    exact ⟨f z', h18 h17, z', hz', rfl⟩
  · rw [disjoint_left]
    intro q hq hq'
    have h1 := cell_sub_diff hq
    rw [hR.open_image.frontier_eq] at hq'
    obtain ⟨w, hw, rfl⟩ := closure_minimal (image_mono subset_closure) hR.closed_image hq'.1
    rw [mem_clH] at hw
    have h0 : w.im = 0 := by
      by_contra h
      exact hq'.2 ⟨w, lt_of_le_of_ne hw (Ne.symm h), rfl⟩
    have h11 : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h0)
    rw [h11] at h1
    rcases hR.rim w.re with h | h
    · exact h1.2 h
    · exact (hDH h1.1).ne' h

/-! ### A flat map is open at the base -/

open ComplexConjugate in
/-- **Local inverse at a base point.** -/
theorem base_open {B : ℂ → ℂ} {x δ : ℝ} (h : FlatPiece B x δ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ w in 𝓝 (B x), 0 ≤ w.im → ∃ z ∈ ball (x : ℂ) ρ, 0 ≤ z.im ∧ B z = w ∧ (0 < w.im → 0 < z.im) := by
  obtain ⟨g, hg, hgf, hgc⟩ := N4_1.reflection_conj B x δ h.pos h.cont h.holo h.real
  have hi := N4_1.injOn_reflection h.up h.real h.inj hgf hgc
  set r := min ρ δ with hr
  have hr0 : 0 < r := lt_min hρ h.pos
  have hsub : ball (x : ℂ) r ⊆ ball (x : ℂ) δ := ball_subset_ball (min_le_right _ _)
  have hO : IsOpen (g '' ball (x : ℂ) r) :=
    QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball (hg.mono hsub) (hi.mono hsub)
  have hxr : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr0
  have hgx : g x = B x := hgf _ (hsub hxr) (by simp)
  filter_upwards [hO.mem_nhds ⟨x, hxr, hgx⟩] with w hw hw0
  obtain ⟨z, hz, rfl⟩ := hw
  have h1 : 0 ≤ z.im := by
    by_contra! hn
    have h2 : conj z ∈ ball (x : ℂ) δ := by
      rw [mem_ball, ← Complex.conj_ofReal x, Complex.dist_conj_conj]; exact hsub hz
    have h3 := h.up (conj z) h2 (by simpa using hn)
    rw [hgc z (hsub hz) hn, Complex.conj_im] at hw0
    linarith
  refine ⟨z, ball_subset_ball (min_le_left _ _) hz, h1, (hgf z (hsub hz) h1).symm, fun h2 => ?_⟩
  refine lt_of_le_of_ne h1 fun h3 => ?_
  rw [hgf z (hsub hz) h1, h.real z (hsub hz) h3.symm] at h2
  exact lt_irrefl _ h2

end IGBlueprint.Lib.N28_2P9
