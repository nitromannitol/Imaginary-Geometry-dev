import IGBlueprint.Lib.N37_4FinBnkIdxA
import IGBlueprint.Lib.N27_3FinNest

/-!
# Node 78.1, `SameStep`: countably many nests which exhaust every edge chart

`exists_fam`: a countable family of nests which fits into every cap chart, at the base `[-1, 1]` and every height. `exists_nests`: for an edge map `φ` of the half plane, with
the values `b` on the interval `J ∋ 0`, and a compact set `Q ⊆ H ∪ J` there is a nest of the family with outer cap in the image of `H ∪ J` and `Q` in the inner cap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Myp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N37_4Fin (Edge Mob exists_mob edge_cap cap_val)

/-- Three rational widths and an outer one. -/
def Wd (p : ℚ × ℚ × ℚ × ℚ) : Prop := 1 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2

/-- The nest of the image caps of the height `a`. -/
def nst (g k : ℂ → ℂ) (a : ℝ) (p : ℚ × ℚ × ℚ × ℚ) : Nest := ⟨icap g k a p.1, icap g k a p.2.1, icap g k a p.2.2.1⟩

theorem nst_valid {g k : ℂ → ℂ} {δ : ℝ} (h : CapChart g δ k) {a : ℝ} (ha : 0 < a) {p : ℚ × ℚ × ℚ × ℚ} (hp : Wd p) (hδ : (p.2.2.2 : ℝ) < δ) : (nst g k a p).valid := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have h1 : (1 : ℝ) < p.1 := by exact_mod_cast h1
  have h2 : (p.1 : ℝ) < p.2.1 := by exact_mod_cast h2
  have h3 : (p.2.1 : ℝ) < p.2.2.1 := by exact_mod_cast h3
  have h4 : (p.2.2.1 : ℝ) < p.2.2.2 := by exact_mod_cast h4
  exact ⟨capW_valid (h.icap_region ha (by linarith) (by linarith)), capW_valid (h.icap_region ha (by linarith) (by linarith)),
    capW_valid (h.icap_region ha (by linarith) (by linarith)), h.icap_within ha le_rfl (by linarith) h2 (by linarith),
    h.icap_within ha le_rfl (by linarith) h3 (by linarith)⟩

/-- What the nest must satisfy. -/
def Fit (g k : ℂ → ℂ) (a : ℝ) (p : ℚ × ℚ × ℚ × ℚ) (g' k' : ℂ → ℂ) : Prop :=
  hat g' k' '' closure (kcap a p.2.2.1) ⊆ hat g k '' closure (kcap a p.2.2.2) ∧
    hat g k '' closure (kcap a 1) ⊆ hat g' k' '' (closure (kcap a p.1) \ edgeS a p.1)

theorem fit_of_close {g k : ℂ → ℂ} {δ : ℝ} (h : CapChart g δ k) {a : ℝ} (ha : 0 < a) {p : ℚ × ℚ × ℚ × ℚ} (hp : Wd p) (hδ : (p.2.2.2 : ℝ) < δ) :
    ∃ ε > 0, ∀ g' k' δ', CapChart g' δ' k' → (p.2.2.2 : ℝ) < δ' →
      (∀ z ∈ closure (kcap a p.2.2.2), dist (hat g' k' z) (hat g k z) < ε) → Fit g k a p g' k' := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have h1 : (1 : ℝ) < p.1 := by exact_mod_cast h1
  have h2 : (p.1 : ℝ) < p.2.1 := by exact_mod_cast h2
  have h3 : (p.2.1 : ℝ) < p.2.2.1 := by exact_mod_cast h3
  have h4 : (p.2.2.1 : ℝ) < p.2.2.2 := by exact_mod_cast h4
  obtain ⟨m₁, hm₁, k₁⟩ := exists_gap h (a := a) (a' := a) (d := p.2.2.1) (d' := p.2.2.2) ha (by linarith) le_rfl h4 hδ
  obtain ⟨m₂, hm₂, k₂⟩ := exists_gap h (a := a) (a' := a) (d := 1) (d' := p.1) ha one_pos le_rfl h1 (by linarith)
  refine ⟨min m₁ m₂, lt_min hm₁ hm₂, fun g' k' δ' h' hδ' hc => ⟨?_, ?_⟩⟩
  · refine (image_sub h' h ha (by linarith) (by linarith) ha (by linarith) hδ fun z hz w hw he => ?_).trans (image_mono sdiff_subset)
    have h5 := hc z (cap_mono ha (by linarith) le_rfl h4.le hz)
    have h6 := k₁ z hz w hw
    rw [he, dist_comm] at h5
    exact absurd (h5.trans_le (min_le_left _ _)) (not_lt.2 h6)
  · refine image_sub h h' ha one_pos (by linarith) ha (by linarith) (by linarith) fun z hz w hw he => ?_
    have h5 := hc w (cap_mono ha (by linarith) le_rfl (by linarith) (edge_sub ha (by linarith) hw))
    have h6 := k₂ z hz w hw
    rw [← he] at h5
    exact absurd (h5.trans_le (min_le_right _ _)) (not_lt.2 h6)

/-- Countably many charts are dense for one height and one choice of widths. -/
theorem dense_one {a : ℝ} (ha : 0 < a) {p : ℚ × ℚ × ℚ × ℚ} (hp : Wd p) :
    ∃ 𝒞 : Set ((ℂ → ℂ) × (ℂ → ℂ)), 𝒞.Countable ∧ (∀ c ∈ 𝒞, ∃ δ, (p.2.2.2 : ℝ) < δ ∧ CapChart c.1 δ c.2) ∧
      ∀ g k δ, CapChart g δ k → (p.2.2.2 : ℝ) < δ → ∃ c ∈ 𝒞, Fit g k a p c.1 c.2 := by
  have h0 : (0 : ℝ) < p.2.2.2 := by
    obtain ⟨h1, h2, h3, h4⟩ := hp
    exact_mod_cast (zero_lt_one.trans (h1.trans (h2.trans (h3.trans h4))))
  set K := closure (kcap a p.2.2.2) with hK
  have hR := kcap_region ha h0
  have : CompactSpace K := isCompact_iff_compactSpace.1 hR.cpt
  let R : Set C(K, ℂ) := {f | ∃ c : (ℂ → ℂ) × (ℂ → ℂ), (∃ δ, (p.2.2.2 : ℝ) < δ ∧ CapChart c.1 δ c.2) ∧ ∀ z : K, f z = hat c.1 c.2 z}
  obtain ⟨t, htc, htd⟩ := TopologicalSpace.exists_countable_dense R
  choose ch hch using fun f : R => f.2
  refine ⟨ch '' t, htc.image ch, ?_, fun g k δ h hδ => ?_⟩
  · rintro - ⟨f, -, rfl⟩; exact (hch f).1
  · have hcont : Continuous fun z : K => hat g k z := continuousOn_iff_continuous_domRestrict.1 (h.contOn hR (by linarith) hδ)
    let f₀ : R := ⟨⟨fun z : K => hat g k z, hcont⟩, (g, k), ⟨δ, hδ, h⟩, fun z => rfl⟩
    obtain ⟨ε, hε, h1⟩ := fit_of_close h ha hp hδ
    obtain ⟨f, hf, hft⟩ := Metric.dense_iff.1 htd f₀ ε hε
    obtain ⟨⟨δ', hδ', h'⟩, h2⟩ := hch f
    refine ⟨ch f, mem_image_of_mem _ hft, h1 _ _ δ' h' hδ' fun z hz => ?_⟩
    have h3 : dist (f : C(K, ℂ)) f₀ < ε := hf
    have h4 := (ContinuousMap.dist_lt_iff hε).1 h3 ⟨z, hz⟩
    rwa [h2 ⟨z, hz⟩] at h4

/-- The closed upper points with a base. -/
def Up (δ : ℝ) : Set ℂ := {z | 0 < z.im ∨ ∃ t ∈ Ioo (-δ) δ, z = ((t : ℝ) : ℂ)}

theorem cap_up {a d δ : ℝ} (ha : 0 < a) (hd : 0 < d) (hδ : d < δ) : closure (kcap a d) ⊆ Up δ := fun z hz => by
  rcases kcap_mono ha le_rfl hd hδ hz with h | ⟨t, ht, rfl⟩
  · exact Or.inl h.1
  · exact Or.inr ⟨t, ht, rfl⟩

/-- **A countable family of nests for the cap charts.** -/
theorem exists_fam : ∃ 𝒩 : Set Nest, 𝒩.Countable ∧ (∀ N ∈ 𝒩, N.valid) ∧ ∀ (g k : ℂ → ℂ) (δ : ℝ), CapChart g δ k → 1 < δ → ∀ a : ℚ, 0 < a →
    ∃ N ∈ 𝒩, closure (points N.outer.inside) ⊆ hat g k '' Up δ ∧
      MapsTo (hat g k) (closure (kcap a 1)) (points N.inner.inside ∪ Complex.ofReal '' Ioo N.inner.l N.inner.r) := by
  have H : ∀ i : ℚ × (ℚ × ℚ × ℚ × ℚ), ∃ 𝒞 : Set ((ℂ → ℂ) × (ℂ → ℂ)), 𝒞.Countable ∧ (0 < i.1 → Wd i.2 →
      (∀ c ∈ 𝒞, ∃ δ, (i.2.2.2.2 : ℝ) < δ ∧ CapChart c.1 δ c.2) ∧
        ∀ g k δ, CapChart g δ k → (i.2.2.2.2 : ℝ) < δ → ∃ c ∈ 𝒞, Fit g k i.1 i.2 c.1 c.2) := fun i => by
    by_cases h : 0 < i.1 ∧ Wd i.2
    · obtain ⟨𝒞, h1, h2⟩ := dense_one (a := i.1) (by exact_mod_cast h.1) h.2
      exact ⟨𝒞, h1, fun _ _ => h2⟩
    · exact ⟨∅, countable_empty, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose 𝒞 hc hp using H
  refine ⟨⋃ i : ℚ × (ℚ × ℚ × ℚ × ℚ), ⋃ _ : 0 < i.1 ∧ Wd i.2, (fun c => nst c.1 c.2 i.1 i.2) '' 𝒞 i,
    countable_iUnion fun i => countable_iUnion fun _ => (hc i).image _, ?_, ?_⟩
  · intro N hN
    simp only [mem_iUnion, mem_image] at hN
    obtain ⟨i, h, c, h1, rfl⟩ := hN
    obtain ⟨δ, hδ, h2⟩ := (hp i h.1 h.2).1 c h1
    exact nst_valid h2 (by exact_mod_cast h.1) h.2 hδ
  · intro g k δ h hδ a ha
    obtain ⟨d₄, h4, h4'⟩ := exists_rat_btwn hδ
    obtain ⟨d₁, h1, h1'⟩ := exists_rat_btwn h4
    obtain ⟨d₂, h2, h2'⟩ := exists_rat_btwn h1'
    obtain ⟨d₃, h3, h3'⟩ := exists_rat_btwn h2'
    have hW : Wd (d₁, d₂, d₃, d₄) := ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h3'⟩
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    obtain ⟨c, hc1, hF⟩ := (hp (a, d₁, d₂, d₃, d₄) ha hW).2 g k δ h h4'
    obtain ⟨δ', hδ', h'⟩ := (hp (a, d₁, d₂, d₃, d₄) ha hW).1 c hc1
    have hδ' : (d₄ : ℝ) < δ' := hδ'
    have r3 := h'.icap_region (a := (a : ℝ)) (d := (d₃ : ℝ)) ha' (by linarith) (by linarith)
    have r1 := h'.icap_region (a := (a : ℝ)) (d := (d₁ : ℝ)) ha' (by linarith) (by linarith)
    refine ⟨nst c.1 c.2 a (d₁, d₂, d₃, d₄), ?_, ?_, ?_⟩
    · simp only [mem_iUnion, mem_image]
      exact ⟨(a, d₁, d₂, d₃, d₄), ⟨ha, hW⟩, c, hc1, rfl⟩
    · rw [show points (nst c.1 c.2 a (d₁, d₂, d₃, d₄)).outer.inside = c.1 '' kcap a d₃ from points_win r3.op,
        h'.closure_image (kcap_region ha' (by linarith)) (by linarith) (by linarith)]
      exact hF.1.trans (image_mono (cap_up ha' (by linarith) h4'))
    · intro z hz
      obtain ⟨u, ⟨hu, hue⟩, he⟩ := hF.2 (mem_image_of_mem _ hz)
      rw [← he, show points (nst c.1 c.2 a (d₁, d₂, d₃, d₄)).inner.inside = c.1 '' kcap a d₁ from points_win r1.op]
      rcases off_edge ha' (by linarith) hu hue with h5 | ⟨h5, h6⟩
      · exact Or.inl ⟨u, h5, (hat_up h5.1).symm⟩
      · have h6 : |u.re| < d₁ := h6
        have h7 := abs_lt.1 h6
        have e : u = ((u.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h5)
        have i1 : u.re ∈ Ioo (-δ') δ' := ⟨by linarith, by linarith⟩
        refine Or.inr ⟨(hat c.1 c.2 ((u.re : ℝ) : ℂ)).re, ⟨h'.hat_mono ⟨by linarith, by linarith⟩ i1 h7.1, h'.hat_mono i1 ⟨by linarith, by linarith⟩ h7.2⟩, ?_⟩
        rw [← h'.hat_real i1, ← e]

/-- A map of the half plane with its values on the line. -/
def ext (φ : ℂ → ℂ) (b : ℝ → ℝ) (z : ℂ) : ℂ := if 0 < z.im then φ z else (b z.re : ℂ)

theorem ext_up {φ : ℂ → ℂ} {b : ℝ → ℝ} {z : ℂ} (hz : 0 < z.im) : ext φ b z = φ z := ite_eq_left hz

theorem ext_real (φ : ℂ → ℂ) (b : ℝ → ℝ) (x : ℝ) : ext φ b (x : ℂ) = (b x : ℂ) := by
  unfold ext; rw [Complex.ofReal_im, ite_eq_right (lt_irrefl _), Complex.ofReal_re]

/-- The half plane with the interval `J`. -/
def Wh (J : Set ℝ) : Set ℂ := H ∪ Complex.ofReal '' J

/-- A compact set of reals in an open interval lies in a compact interval around 0. -/
theorem real_box {J : Set ℝ} (hJ : IsOpen J) (hc : OrdConnected J) (h0 : (0 : ℝ) ∈ J) {Q : Set ℂ} (hQ : IsCompact Q) (hQJ : Q ⊆ Wh J) :
    ∃ x₁ l r x₂ : ℝ, x₁ < l ∧ l < 0 ∧ 0 < r ∧ r < x₂ ∧ Ioo x₁ x₂ ⊆ J ∧ ∀ x : ℝ, (x : ℂ) ∈ Q → x ∈ Icc l r := by
  have hQ' : IsCompact (insert 0 (Complex.ofReal ⁻¹' Q)) :=
    (Complex.isometry_ofReal.isClosedEmbedding.isCompact_preimage hQ).insert 0
  obtain ⟨M, hM, hM'⟩ := hQ'.exists_isGreatest (insert_nonempty _ _)
  obtain ⟨m, hm, hm'⟩ := hQ'.exists_isLeast (insert_nonempty _ _)
  have hsub : insert 0 (Complex.ofReal ⁻¹' Q) ⊆ J := by
    rintro x (rfl | hx)
    · exact h0
    · rcases hQJ hx with h | ⟨y, hy, e⟩
      · have h : 0 < ((x : ℝ) : ℂ).im := h
        rw [Complex.ofReal_im] at h; exact absurd h (lt_irrefl _)
      · rwa [← Complex.ofReal_injective e]
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hJ M (hsub hM)
  obtain ⟨ε', hε', h2⟩ := Metric.isOpen_iff.1 hJ m (hsub hm)
  have hM0 : 0 ≤ M := hM' (mem_insert _ _)
  have hm0 : m ≤ 0 := hm' (mem_insert _ _)
  have e1 : M + ε / 2 ∈ J := h1 (by rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith)
  have e2 : m - ε' / 2 ∈ J := h2 (by rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε')]; linarith)
  refine ⟨m - ε' / 2, m - ε' / 4, M + ε / 4, M + ε / 2, by linarith, by linarith, by linarith, by linarith,
    (Ioo_subset_Icc_self).trans (hc.out e2 e1), fun x hx => ⟨?_, ?_⟩⟩
  · have := hm' (mem_insert_of_mem _ (show x ∈ Complex.ofReal ⁻¹' Q from hx)); linarith
  · have := hM' (mem_insert_of_mem _ (show x ∈ Complex.ofReal ⁻¹' Q from hx)); linarith

/-- **The nests exhaust every edge chart.** -/
theorem exists_nests : ∃ 𝒩 : Set Nest, 𝒩.Countable ∧ (∀ N ∈ 𝒩, N.valid) ∧ ∀ (φ : ℂ → ℂ) (J : Set ℝ) (b : ℝ → ℝ), Edge φ J → (0 : ℝ) ∈ J → b 0 = 0 →
    (∀ x ∈ J, Tendsto φ (𝓝[H] (x : ℂ)) (𝓝 (b x : ℂ))) → ∀ Q : Set ℂ, IsCompact Q → Q ⊆ Wh J →
      ∃ N ∈ 𝒩, closure (points N.outer.inside) ⊆ ext φ b '' Wh J ∧
        MapsTo (ext φ b) Q (points N.inner.inside ∪ Complex.ofReal '' Ioo N.inner.l N.inner.r) := by
  obtain ⟨𝒩, h1, h2, h3⟩ := exists_fam
  refine ⟨𝒩, h1, h2, fun φ J b E h0 hb0 hb Q hQ hQJ => ?_⟩
  obtain ⟨x₁, l, r, x₂, hl, hl0, hr0, hr, hJ, hbox⟩ := real_box E.op E.oc h0 hQ hQJ
  obtain ⟨M, n, δ, hδ, hM, hroom⟩ := exists_mob hl hl0 hr0 hr
  have hδ0 : 0 < δ := one_pos.trans hδ
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ0⟩
  have hlimM : ∀ t ∈ Ioo (-δ) δ, ∀ y : ℝ, M t = y → Tendsto M (𝓝[H] (t : ℂ)) (𝓝[H] (y : ℂ)) := fun t ht y hy =>
    tendsto_nhdsWithin_iff.2 ⟨hy ▸ (hM.diffR t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z hz using hM.maps hz⟩
  have EG : Edge (φ ∘ M) (Ioo (-δ) δ) := by
    refine ⟨isOpen_Ioo, ordConnected_Ioo, E.diff.comp (fun z hz => (hM.diff z hz).differentiableWithinAt) hM.maps, fun z hz z' hz' he => ?_,
      E.maps.comp hM.maps, fun t ht => ?_⟩
    · have := E.inj (hM.maps hz) (hM.maps hz') he
      rw [← hM.left z hz, ← hM.left z' hz', this]
    · obtain ⟨y, hy, e⟩ := hM.real t ht
      exact (E.lim y (hJ hy)).comp (hlimM t ht y e)
  have hlim : ∀ t ∈ Ioo (-δ) δ, ∀ y : ℝ, M t = y → y ∈ J → Tendsto (φ ∘ M) (𝓝[H] (t : ℂ)) (𝓝 (b y : ℂ)) := fun t ht y e hy =>
    (hb y hy).comp (hlimM t ht y e)
  obtain ⟨k, C⟩ := edge_cap hδ0 EG (by
    have := hlim 0 h0δ 0 (by rw [Complex.ofReal_zero, hM.zero]) h0
    rwa [hb0] at this)
  -- the chart is the edge map after the Moebius map
  have hval : ∀ z ∈ Up δ, M z ∈ Wh J ∧ hat (φ ∘ M) k z = ext φ b (M z) := by
    rintro z (hz | ⟨t, ht, rfl⟩)
    · exact ⟨Or.inl (hM.maps hz), by rw [hat_up hz, ext_up (hM.maps hz)]; rfl⟩
    · obtain ⟨y, hy, e⟩ := hM.real t ht
      exact ⟨Or.inr ⟨y, hJ hy, e.symm⟩, by rw [cap_val C ht (hlim t ht y e (hJ hy)), e, ext_real]⟩
  have hQn : ∀ w ∈ Q, w ∈ H ∨ ∃ x ∈ Icc l r, w = ((x : ℝ) : ℂ) := fun w hw => by
    rcases hQJ hw with h | ⟨x, hx, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, hbox x hw, rfl⟩
  have hlr : Icc l r ⊆ Ioo x₁ x₂ := fun x hx => ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩
  have hMn : ∀ w ∈ Q, M (n w) = w := fun w hw => by
    rcases hQn w hw with h | ⟨x, hx, rfl⟩
    · exact hM.right w h
    · exact hM.rightR x (hlr hx)
  have hP : IsCompact (n '' Q) := hQ.image_of_continuousOn fun w hw => by
    rcases hQn w hw with h | ⟨x, hx, rfl⟩
    · exact (hM.ndiff w h).continuousAt.continuousWithinAt
    · exact (hM.ndiffR x (hlr hx)).continuousAt.continuousWithinAt
  obtain ⟨a, ha, hcov⟩ := IGBlueprint.Lib.N28_2P5.exists_height hP (by
    rintro _ ⟨w, hw, rfl⟩
    rcases hQn w hw with h | ⟨x, hx, rfl⟩
    · exact (show 0 < (n w).im from hM.nmaps h).le
    · obtain ⟨t, ht, e⟩ := hroom x hx
      rw [e, Complex.ofReal_im]) one_pos (by
    rintro _ ⟨w, hw, rfl⟩ h5
    rcases hQn w hw with h | ⟨x, hx, rfl⟩
    · exact absurd h5 (show 0 < (n w).im from hM.nmaps h).ne'
    · obtain ⟨t, ht, e⟩ := hroom x hx
      rw [e, Complex.ofReal_re]; exact abs_lt.2 ht)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  obtain ⟨N, hN, hNo, hNi⟩ := h3 _ k δ C hδ a ha
  refine ⟨N, hN, fun z hz => ?_, fun w hw => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := hNo hz
    exact ⟨M u, (hval u hu).1, (hval u hu).2.symm⟩
  · have h5 := (hcov _ (mem_image_of_mem n hw)).1
    have h6 := hNi h5
    rwa [(hval _ (cap_up ha' one_pos hδ h5)).2, hMn w hw] at h6

end IGBlueprint.Lib.N78_Myp
