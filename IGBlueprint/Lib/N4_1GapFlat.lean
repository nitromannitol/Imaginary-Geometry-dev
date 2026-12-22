import IGBlueprint.Lib.N4_1PartsDefs
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_5X

/-! # Node 4.1, fact 6 (a): a launch near the flat part of the outer cap

Reflection at every point of the open outer flat (`flat_nhd`), the limits and half-ball images it
gives, and the compactness of the closed middle cap: bounds for the chart and for the difference
of the two argument branches. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N4_1Gap

open IGBlueprint IGBlueprint.Lib.N4_1

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem realPt_edge {C : Cap} (hC : C.valid) {x : ℝ} (hx : realPt x ∈ C.edge.trace) :
    x = C.l ∨ x = C.r := by
  obtain ⟨t, ht, he⟩ := hx
  obtain ⟨-, -, ⟨⟨-, ho, -, -⟩, -⟩, hs, hf, -⟩ := hC
  rcases ht.1.eq_or_lt with h | h
  · subst h
    exact Or.inl (Complex.ofReal_injective (pt_inj (he.symm.trans hs)))
  rcases ht.2.eq_or_lt with h' | h'
  · subst h'
    exact Or.inr (Complex.ofReal_injective (pt_inj (he.symm.trans hf)))
  · obtain ⟨z, hz, hzx⟩ := ho ⟨t, ⟨h, h'⟩, he⟩
    have hz' : 0 < z.im := hz
    rw [pt_inj hzx, Complex.ofReal_im] at hz'
    exact absurd hz' (lt_irrefl 0)

variable {N : Nest} {A B : Launch}

theorem local_real (hA : A.valid N) {x : ℝ} (hx : x ∈ N.outer.flat) :
    localCoord A.embed x = (A.wall x : ℂ) := localCoord_real hA hx

/-- The chart is the restriction of an injective holomorphic map near a flat point. -/
theorem flat_nhd (hN : N.valid) (hA : A.valid N) {x : ℝ} (hx : x ∈ Ioo N.outer.l N.outer.r) :
    ∃ (δ : ℝ) (g : ℂ → ℂ), 0 < δ ∧
      (∀ w ∈ ball (x : ℂ) δ, 0 < w.im → w ∈ points N.outer.inside) ∧
      DifferentiableOn ℂ g (ball (x : ℂ) δ) ∧ InjOn g (ball (x : ℂ) δ) ∧
      (∀ w ∈ ball (x : ℂ) δ, 0 ≤ w.im → g w = localCoord A.embed w) ∧
      ∀ w ∈ ball (x : ℂ) δ, w.im ≤ 0 → (g w).im ≤ 0 := by
  have hxE : realPt x ∉ N.outer.edge.trace := fun h => by
    rcases realPt_edge hN.2.2.1 h with h | h
    · exact hx.1.ne' h
    · exact hx.2.ne h
  obtain ⟨ε0, hε0, hup0, hcl0⟩ := nhd_inside hN.2.2.1 (Ioo_subset_Icc_self hx) hxE
  set δ := min ε0 (min (x - N.outer.l) (N.outer.r - x)) with hδdef
  have hδ : 0 < δ := lt_min hε0 (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  have hδε : ∀ w ∈ ball (x : ℂ) δ, w ∈ ball (x : ℂ) ε0 := fun w hw =>
    ball_subset_ball (min_le_left _ _) hw
  have hre : ∀ w ∈ ball (x : ℂ) δ, w.re ∈ N.outer.flat := by
    intro w hw
    have hre : |w.re - x| < δ := by
      calc |w.re - x| = |(w - x).re| := by simp
        _ ≤ ‖w - x‖ := Complex.abs_re_le_norm _
        _ = dist w (x : ℂ) := (dist_eq_norm _ _).symm
        _ < δ := hw
    have h1 : δ ≤ x - N.outer.l := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ ≤ N.outer.r - x := (min_le_right _ _).trans (min_le_right _ _)
    rw [abs_lt] at hre
    exact ⟨by linarith, by linarith⟩
  set f := localCoord A.embed with hfdef
  have hmono := hA.2.2.2.2.2.2.2.2.1
  have hupP : ∀ w ∈ ball (x : ℂ) δ, 0 < w.im → w ∈ points N.outer.inside := by
    intro w hw hwi
    obtain ⟨z, hz, hzw⟩ := hup0 w (hδε w hw) hwi
    rwa [← pt_inj hzw]
  have hreal : ∀ w ∈ ball (x : ℂ) δ, w.im = 0 → f w = (A.wall w.re : ℂ) := by
    intro w hw hwi
    have hwe : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hwi])
    rw [hwe]
    exact local_real hA (hre w hw)
  have hupI : ∀ w ∈ ball (x : ℂ) δ, 0 < w.im → 0 < (f w).im := fun w hw hwi =>
    (embed_pt hA (hupP w hw hwi)).2
  have hr : ∀ w ∈ ball (x : ℂ) δ, w.im = 0 → (f w).im = 0 := by
    intro w hw hwi
    rw [hreal w hw hwi, Complex.ofReal_im]
  have hc : ContinuousOn f (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) := by
    intro w hw
    have hmem := hcl0 w (hδε w hw.1) hw.2
    have h1 : ContinuousWithinAt (A.embed ∘ pt) (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) w :=
      (hA.2.2.1 (pt w) hmem).comp OnePoint.continuous_coe.continuousWithinAt
        (fun w' hw' => hcl0 w' (hδε w' hw'.1) hw'.2)
    have h2 : ContinuousAt value (A.embed (pt w)) := by
      rw [embed_eq_pt_value hA hmem]
      exact N1_1.continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (f := fun w => A.embed (pt w)) (x := w) h2 h1
  have hd : DifferentiableOn ℂ f (ball (x : ℂ) δ ∩ {z | 0 < z.im}) :=
    hA.2.2.2.2.2.2.1.mono fun w' hw' => hupP w' hw'.1 hw'.2
  have hinj : InjOn f (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) := by
    intro w₁ h₁ w₂ h₂ he
    rcases eq_or_lt_of_le (show 0 ≤ w₁.im from h₁.2) with i₁ | i₁ <;>
      rcases eq_or_lt_of_le (show 0 ≤ w₂.im from h₂.2) with i₂ | i₂
    · rw [hreal w₁ h₁.1 i₁.symm, hreal w₂ h₂.1 i₂.symm] at he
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
  refine ⟨δ, g, hδ, hupP, hg, injOn_reflection hupI hr hinj hgf hgc, hgf, fun w hw hwi => ?_⟩
  rcases hwi.eq_or_lt with h | h
  · rw [hgf w hw h.ge, hr w hw h]
  · exact (im_neg_of_lower hupI hgc hw h).le

/-- Near a flat point the upper half-plane and the outer cap have the same germ. -/
theorem nhdsWithin_outer (hN : N.valid) (hA : A.valid N) {x : ℝ}
    (hx : x ∈ Ioo N.outer.l N.outer.r) :
    𝓝[points N.outer.inside] (x : ℂ) = 𝓝[QuantumZipper.H] (x : ℂ) := by
  obtain ⟨δ, -, hδ, hup, -⟩ := flat_nhd hN hA hx
  refine le_antisymm (nhdsWithin_mono _ fun z hz => inside_le_hWin hN.2.2.1 hz) ?_
  refine nhdsWithin_le_iff.2 (mem_nhdsWithin.2 ⟨_, isOpen_ball, mem_ball_self hδ, ?_⟩)
  exact fun z hz => hup z hz.1 hz.2

instance neBot_real (x : ℝ) : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot :=
  IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot x

theorem tendsto_local (hN : N.valid) (hA : A.valid N) {x : ℝ} (hx : x ∈ Ioo N.outer.l N.outer.r) :
    Tendsto (localCoord A.embed) (𝓝[QuantumZipper.H] (x : ℂ))
      (𝓝[QuantumZipper.H] (A.wall x : ℂ)) := by
  obtain ⟨δ, g, hδ, hup, hd, -, hgf, -⟩ := flat_nhd hN hA hx
  have hxb : (x : ℂ) ∈ ball (x : ℂ) δ := mem_ball_self hδ
  have hev : ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), z ∈ ball (x : ℂ) δ ∩ QuantumZipper.H :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxb)) self_mem_nhdsWithin
  refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun z hz => (embed_pt hA (hup z hz.1 hz.2)).2⟩
  have h := ((hd.differentiableAt (isOpen_ball.mem_nhds hxb)).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := QuantumZipper.H))
  rw [hgf _ hxb (by simp), local_real hA (Ioo_subset_Icc_self hx)] at h
  exact h.congr' (hev.mono fun z hz => hgf z hz.1 (show 0 < z.im from hz.2).le)

/-- The image of a half ball at a flat point contains a half ball at its wall. -/
theorem half_ball_image (hN : N.valid) (hA : A.valid N) {x : ℝ}
    (hx : x ∈ Ioo N.outer.l N.outer.r) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > 0, ∀ w ∈ ball (A.wall x : ℂ) ε, 0 < w.im →
      ∃ z ∈ ball (x : ℂ) ρ, z ∈ points N.outer.inside ∧ localCoord A.embed z = w := by
  obtain ⟨δ, g, hδ, hup, hd, hi, hgf, hlow⟩ := flat_nhd hN hA hx
  set r := min ρ δ with hr
  have hr0 : 0 < r := lt_min hρ hδ
  have hsub : ball (x : ℂ) r ⊆ ball (x : ℂ) δ := ball_subset_ball (min_le_right _ _)
  have hO : IsOpen (g '' ball (x : ℂ) r) :=
    SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball (hd.mono hsub) (hi.mono hsub)
  have hxr : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr0
  have hgx : g x = (A.wall x : ℂ) := by
    rw [hgf _ (hsub hxr) (by simp), local_real hA (Ioo_subset_Icc_self hx)]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _ ⟨x, hxr, rfl⟩
  rw [hgx] at hball
  refine ⟨ε, hε, fun w hw hwi => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hball hw
  have hzi : 0 < z.im := by
    by_contra h
    exact absurd (hlow z (hsub hz) (not_lt.1 h)) (not_le.2 hwi)
  exact ⟨z, ball_subset_ball (min_le_left _ _) hz, hup z (hsub hz) hzi, (hgf z (hsub hz) hzi.le).symm⟩

/-! ### The closed middle cap -/

theorem mem_closure_middle (hN : N.valid) {z : ℂ} (hz : z ∈ closure (points N.middle.inside)) :
    z ∈ points N.outer.inside ∨ ∃ x ∈ Icc N.middle.l N.middle.r, z = (x : ℂ) := by
  obtain ⟨-, hM, hO, -, -, -, hsub, hdisj⟩ := id hN
  have h1 : pt z ∈ closure (onSphere N.middle.inside) :=
    map_mem_closure (f := pt) OnePoint.continuous_coe hz (mapsTo_image _ _)
  have h2 := closure_mono hsub h1
  rw [closure_eq_self_union_frontier, frontier_of_valid hO] at h2
  rcases h2 with ⟨w, hw, hwz⟩ | h | ⟨y, hy, hyz⟩
  · exact Or.inl (pt_inj hwz ▸ hw)
  · exact absurd h (Set.disjoint_left.1 hdisj h1)
  · have hzy : z = (y : ℂ) := (pt_inj hyz).symm
    subst hzy
    refine Or.inr ⟨y, ?_, rfl⟩
    have hlr : N.middle.l ≤ N.middle.r := by linarith [hM.1, hM.2.1]
    rw [closure_eq_self_union_frontier, frontier_of_valid hM] at h1
    rcases h1 with h | h | ⟨x, hx, hxy⟩
    · exact absurd h (real_not_onSphere_cap hM y)
    · rcases realPt_edge hM h with h | h
      · rw [h]; exact left_mem_Icc.2 hlr
      · rw [h]; exact right_mem_Icc.2 hlr
    · rw [← Complex.ofReal_injective (pt_inj hxy)]
      exact hx

theorem continuousOn_local_closure (hN : N.valid) (hA : A.valid N) :
    ContinuousOn (localCoord A.embed) (closure (points N.middle.inside)) := by
  have hcl : ∀ w ∈ closure (points N.middle.inside), pt w ∈ closure (onSphere N.outer.inside) :=
    fun w hw => closure_mono hN.2.2.2.2.2.2.1
      (map_mem_closure (f := pt) OnePoint.continuous_coe hw (mapsTo_image _ _))
  intro w hw
  have h1 : ContinuousWithinAt (A.embed ∘ pt) (closure (points N.middle.inside)) w :=
    (hA.2.2.1 (pt w) (hcl w hw)).comp OnePoint.continuous_coe.continuousWithinAt hcl
  have h2 : ContinuousAt value (A.embed (pt w)) := by
    rw [embed_eq_pt_value hA (hcl w hw)]
    exact N1_1.continuousAt_value _
  exact ContinuousAt.comp_continuousWithinAt (f := fun w => A.embed (pt w)) (x := w) h2 h1

theorem middle_flat (hN : N.valid) {x : ℝ} (hx : x ∈ Icc N.middle.l N.middle.r) :
    x ∈ Ioo N.outer.l N.outer.r :=
  ⟨by linarith [hN.2.2.2.2.1, hx.1], by linarith [hN.2.2.2.2.2.1, hx.2]⟩

/-- Points of the closed middle cap with a chart value at height at least zero over the outside of
`(wall l, wall r)` are at a positive height. -/
theorem side_height (hN : N.valid) (hA : A.valid N) {l r : ℝ} (hlr : N4_1Parts.Outside N l r) :
    ∃ c > 0, ∀ z ∈ points N.middle.inside,
      (localCoord A.embed z).re ≤ A.wall l ∨ A.wall r ≤ (localCoord A.embed z).re →
        c ≤ (localCoord A.embed z).im := by
  set f := localCoord A.embed
  set M := closure (points N.middle.inside)
  have hMc : IsCompact M := isCompact_closure_cap hN.2.1
  have hf : ContinuousOn f M := continuousOn_local_closure hN hA
  have hre : ContinuousOn (fun z => (f z).re) M := Complex.continuous_re.comp_continuousOn hf
  set K := M ∩ (fun z => (f z).re) ⁻¹' (Iic (A.wall l) ∪ Ici (A.wall r))
  have hKc : IsCompact K := by
    refine hMc.of_isClosed_subset ?_ inter_subset_left
    exact hre.preimage_isClosed_of_isClosed isClosed_closure (isClosed_Iic.union isClosed_Ici)
  have hpos : ∀ z ∈ K, 0 < (f z).im := by
    rintro z ⟨hz, hz'⟩
    rcases mem_closure_middle hN hz with h | ⟨x, hx, rfl⟩
    · exact (embed_pt hA h).2
    · exfalso
      have hm := hA.2.2.2.2.2.2.2.2.1
      have hx' := Ioo_subset_Icc_self (middle_flat hN hx)
      have e : f x = (A.wall x : ℂ) := local_real hA hx'
      simp only [mem_preimage, e, Complex.ofReal_re, mem_union, mem_Iic, mem_Ici] at hz'
      have hl : l ∈ N.outer.flat := ⟨hlr.1.1.le, by linarith [hlr.1.2, hx.1, hx'.2]⟩
      have hr : r ∈ N.outer.flat := ⟨by linarith [hlr.2.1, hx.2, hx'.1], hlr.2.2.le⟩
      rcases hz' with h | h
      · exact absurd (hm hl hx' (hlr.1.2.trans_le hx.1)) (not_lt.2 h)
      · exact absurd (hm hx' hr (hx.2.trans_lt hlr.2.1)) (not_lt.2 h)
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun z hz h => ?_⟩
    have : z ∈ K := ⟨subset_closure hz, h⟩
    rw [he] at this
    exact absurd this (notMem_empty z)
  · obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn hne
      (Complex.continuous_im.comp_continuousOn (hf.mono inter_subset_left))
    exact ⟨(f z₀).im, hpos z₀ hz₀, fun z hz h => hmin ⟨subset_closure hz, h⟩⟩

theorem local_bounded (hN : N.valid) (hA : A.valid N) :
    ∃ M : ℝ, ∀ z ∈ points N.middle.inside, ‖localCoord A.embed z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closure_cap hN.2.1).exists_bound_of_continuousOn
    (continuousOn_local_closure hN hA)
  exact ⟨M, fun z hz => hM z (subset_closure hz)⟩

theorem args_bounded {q : ℝ} (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    (hAB : A.matchesOn N q B) :
    ∃ M : ℝ, ∀ z ∈ points N.middle.inside, |A.arg z - B.arg z| ≤ M := by
  have key : ∃ M : ℝ, ∀ z ∈ closure (points N.middle.inside) ∩ points N.outer.inside,
      |A.arg z - B.arg z| ≤ M := by
    have hloc : ∀ p ∈ closure (points N.middle.inside), ∃ t ∈ 𝓝[closure (points N.middle.inside)] p,
        ∃ M : ℝ, ∀ z ∈ t ∩ points N.outer.inside, |A.arg z - B.arg z| ≤ M := by
      intro p hp
      have hfin : ∀ {m : ℝ}, Tendsto (fun z => A.arg z - B.arg z) (𝓝[points N.outer.inside] p) (𝓝 m) →
          ∃ t ∈ 𝓝[closure (points N.middle.inside)] p,
            ∃ M : ℝ, ∀ z ∈ t ∩ points N.outer.inside, |A.arg z - B.arg z| ≤ M := by
        intro m hm
        have h := hm.abs.eventually (eventually_le_nhds (lt_add_one |m|))
        rw [Filter.Eventually, mem_nhdsWithin] at h
        obtain ⟨u, hu, hpu, hus⟩ := h
        exact ⟨u, mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hpu), |m| + 1, fun z hz => hus hz⟩
      rcases mem_closure_middle hN hp with h | ⟨x, hx, rfl⟩
      · exact hfin (((hA.2.2.2.2.2.2.2.1.1 p h).sub (hB.2.2.2.2.2.2.2.1.1 p h)))
      · obtain ⟨-, ⟨a, ha, hb⟩, -⟩ := hAB x (middle_flat hN hx)
        exact hfin (ha.sub hb)
    refine (isCompact_closure_cap hN.2.1).induction_on
      (p := fun s => ∃ M : ℝ, ∀ z ∈ s ∩ points N.outer.inside, |A.arg z - B.arg z| ≤ M)
      ⟨0, fun z hz => absurd hz.1 (notMem_empty z)⟩ ?_ ?_ hloc
    · rintro s t hst ⟨M, hM⟩
      exact ⟨M, fun z hz => hM z ⟨hst hz.1, hz.2⟩⟩
    · rintro s t ⟨M, hM⟩ ⟨M', hM'⟩
      refine ⟨max M M', fun z hz => ?_⟩
      rcases hz.1 with h | h
      · exact (hM z ⟨h, hz.2⟩).trans (le_max_left _ _)
      · exact (hM' z ⟨h, hz.2⟩).trans (le_max_right _ _)
  obtain ⟨M, hM⟩ := key
  exact ⟨M, fun z hz => hM z ⟨subset_closure hz, middle_subset_outer hN hz⟩⟩

end IGBlueprint.Lib.N4_1Gap
