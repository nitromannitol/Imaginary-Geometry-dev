import IGBlueprint.Lib.N28_2FinTrack
import IGBlueprint.Lib.N29_1LocalMatch

/-!
# Node 28.2: tracks and the frozen agreement of pieces

`Track.agreesOn`: a track along a simple arc is the frozen `agreesOn`. `exists_track`: conversely.
`track_of_agreesOn`: any frozen agreement starting at a pair of local arcs gives a short track.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin

variable {a b : Passage} {k s u t v x : ℝ} {σ : ℝ → ℝ}

theorem Track.follow (h : Track a b k s u σ) : Follow a.pos b.pos s u (σ s) (σ u) :=
  ⟨σ, h.cont, h.mono, rfl, rfl, h.pos⟩

theorem Track.agreesOn (h : Track a b k s u σ) (hsu : s < u) (ca : ContinuousOn a.pos (Icc s u))
    (cb : ContinuousOn b.pos (Icc (σ s) (σ u))) (ia : InjOn a.pos (Icc s u)) :
    a.agreesOn b k s u (σ s) (σ u) := by
  have ib := h.injOn hsu.le ia
  refine ⟨piece_of_follow hsu ca cb h.follow, fun x hx y hy hxy => ?_⟩
  have key : ∀ p ∈ Icc s u, ∀ q ∈ Icc (σ s) (σ u), a.pos p = b.pos q → q = σ p :=
    fun p hp q hq he => ib hq (h.maps hp) (by rw [← he, h.pos p hp])
  have ht : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1, z.2.1)) (𝓝 ((x, y), (x, y))) (𝓝 (x, x)) :=
    (Continuous.tendsto (by fun_prop) _)
  filter_upwards [ht.eventually (h.hgt x hx)] with z hz
  intro p q h1 h2 h3 h4 h5 h6 h7 h8
  have := hz h1 h3 h5
  rw [← key _ h1 _ h2 h7, ← key _ h3 _ h4 h8] at this
  exact this

theorem track_of_follow (hs : s < u)
    (hf : ContinuousOn σ (Icc s u) ∧ StrictMonoOn σ (Icc s u) ∧ σ s = t ∧ σ u = v ∧
      ∀ r ∈ Icc s u, b.pos (σ r) = a.pos r) (h : a.agreesOn b k s u t v) : Track a b k s u σ := by
  obtain ⟨hc, hm, rfl, rfl, hp⟩ := hf
  have hmaps : ∀ r ∈ Icc s u, σ r ∈ Icc (σ s) (σ u) := fun r hr =>
    ⟨hm.monotoneOn ⟨le_rfl, hs.le⟩ hr hr.1, hm.monotoneOn hr ⟨hs.le, le_rfl⟩ hr.2⟩
  refine ⟨hc, hm, hp, fun x hx => ?_⟩
  have h1 := h.2 x hx (σ x) (hmaps x hx) (hp x hx).symm
  have h2 : Tendsto (fun z : ℝ × ℝ => ((z.1, σ z.1), (z.2, σ z.2)))
      (𝓝[Icc s u ×ˢ Icc s u] (x, x)) (𝓝 ((x, σ x), (x, σ x))) := by
    have h3 := hc x hx
    rw [nhdsWithin_prod_eq]
    have e1 : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝[Icc s u] x ×ˢ 𝓝[Icc s u] x) (𝓝[Icc s u] x) :=
      tendsto_fst
    have e2 : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (𝓝[Icc s u] x ×ˢ 𝓝[Icc s u] x) (𝓝[Icc s u] x) :=
      tendsto_snd
    exact ((e1.mono_right nhdsWithin_le_nhds).prodMk_nhds (h3.tendsto.comp e1)).prodMk_nhds
      ((e2.mono_right nhdsWithin_le_nhds).prodMk_nhds (h3.tendsto.comp e2))
  have h4 := h2.eventually h1
  rw [eventually_nhdsWithin_iff] at h4
  filter_upwards [h4] with z h5 h6 h7 h8
  exact h5 ⟨h6, h7⟩ h6 (hmaps _ h6) h7 (hmaps _ h7) h8 (hm h6 h7 h8) (hp _ h6).symm (hp _ h7).symm

theorem exists_track (hs : s < u) (ht : t < v) (ca : ContinuousOn a.pos (Icc s u))
    (cb : ContinuousOn b.pos (Icc t v)) (ia : InjOn a.pos (Icc s u)) (ib : InjOn b.pos (Icc t v))
    (h : a.agreesOn b k s u t v) : ∃ σ, σ s = t ∧ σ u = v ∧ Track a b k s u σ := by
  obtain ⟨σ, hσ⟩ := follow_of_piece hs ht ca cb ia ib h.1
  exact ⟨σ, hσ.2.2.1, hσ.2.2.2.1, track_of_follow hs hσ h⟩

/-- An arc inside a simple arc with the same start follows it. -/
theorem follow_of_subset {α β : ℝ → ℂ} (hs : s < u) (ht : t ≤ v) (ca : ContinuousOn α (Icc s u))
    (cb : ContinuousOn β (Icc t v)) (ia : InjOn α (Icc s u)) (ib : InjOn β (Icc t v))
    (h0 : α s = β t) (hsub : ∀ r ∈ Icc s u, ∃ y ∈ Icc t v, β y = α r) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc s u) ∧ StrictMonoOn σ (Icc s u) ∧ σ s = t ∧ σ u ≤ v ∧
      ∀ r ∈ Icc s u, β (σ r) = α r := by
  choose! σ h1 h2 using hsub
  have hσs : σ s = t := ib (h1 s ⟨le_rfl, hs.le⟩) ⟨le_rfl, ht⟩ (by rw [h2 s ⟨le_rfl, hs.le⟩, h0])
  have hi : InjOn σ (Icc s u) := fun p hp q hq he => ia hp hq (by rw [← h2 p hp, ← h2 q hq, he])
  have hc : ContinuousOn σ (Icc s u) := by
    refine continuousOn_iff_isClosed.2 fun K hK => ?_
    have hcl : IsClosed (β '' (Icc t v ∩ K)) := ((isCompact_Icc.inter_right hK).image_of_continuousOn
      (cb.mono inter_subset_left)).isClosed
    obtain ⟨F, hF, hF'⟩ := continuousOn_iff_isClosed.1 ca _ hcl
    refine ⟨F, hF, ?_⟩
    rw [← hF']
    ext r; constructor
    · rintro ⟨hr1, hr2⟩
      exact ⟨⟨σ r, ⟨h1 r hr2, hr1⟩, h2 r hr2⟩, hr2⟩
    · rintro ⟨⟨y, hy, hye⟩, hr2⟩
      refine ⟨?_, hr2⟩
      have : y = σ r := ib hy.1 (h1 r hr2) (by rw [hye, h2 r hr2])
      rw [mem_preimage, ← this]; exact hy.2
  refine ⟨σ, hc, ContinuousOn.strictMonoOn_of_injOn_Icc hs.le ?_ hc hi, hσs, (h1 u ⟨hs.le, le_rfl⟩).2, h2⟩
  rw [hσs]; exact (h1 u ⟨hs.le, le_rfl⟩).1

/-- **Every frozen agreement which starts at local arcs gives a short track.** -/
theorem track_of_agreesOn (ha : a.localArc s) (hb : b.localArc t) (h0 : a.pos s = b.pos t)
    (hsu : s < u) (htv : t < v) (ca : ContinuousOn a.pos (Icc s u))
    (cb : ContinuousOn b.pos (Icc t v)) (h : a.agreesOn b k s u t v) :
    ∃ u' ∈ Ioc s u, ∃ σ, σ s = t ∧ σ u' ≤ v ∧ Track a b k s u' σ := by
  obtain ⟨da, hda, hA⟩ := localArc_small ha
  obtain ⟨-, -, hAi, -⟩ := hA da hda le_rfl
  obtain ⟨db, hdb, hB⟩ := localArc_small hb
  obtain ⟨-, -, hBi, -⟩ := hB db hdb le_rfl
  set A := arcRaw a.pos s u hsu.le ca with hAd
  set B := arcRaw b.pos t v htv.le cb with hBd
  have hm : matchCost A B = 0 := by
    have e := h.1
    rw [piece_eq hsu.le ca, piece_eq htv.le cb] at e
    exact CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact e)
  -- a later point of the second arc
  set t₁ := t + min db ((v - t) / 2) with ht₁
  have he : 0 < min db ((v - t) / 2) := lt_min hdb (by linarith)
  have ht1v : t₁ ≤ v := by linarith [min_le_right db ((v - t) / 2)]
  have ht1b : t₁ ≤ t + db := by linarith [min_le_left db ((v - t) / 2)]
  have hne : a.pos s ≠ b.pos t₁ := fun e => by
    have := hBi ⟨by linarith, by linarith⟩ ⟨by linarith, ht1b⟩ (h0.symm.trans e)
    linarith
  obtain ⟨ε, hε, hεa⟩ := Metric.eventually_nhds_iff.1 ((localArc_cont ha).eventually_ne hne)
  set s₁ := min (s + da) (min u (s + ε / 2)) with hs₁
  have hs1 : s < s₁ := lt_min (by linarith) (lt_min hsu (by linarith))
  have hs1a : s₁ ≤ s + da := min_le_left _ _
  have hs1u : s₁ ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have hs1e : s₁ ≤ s + ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : ∀ r ∈ Icc s s₁, ∃ y ∈ Icc t t₁, b.pos y = a.pos r := by
    intro r hr
    obtain ⟨X1, X2⟩ := affine_mem hsu ⟨hr.1, hr.2.trans hs1u⟩
    obtain ⟨Y1, Y2⟩ := affine_mem htv (x := t₁) ⟨by linarith, ht1v⟩
    obtain ⟨V, hV, hmono⟩ := N61_1.exists_mono_match hm ⟨_, X1⟩
    have hV' : b.pos (t + (v - t) * V) = a.pos r := by
      have := OnePoint.coe_injective hV
      rwa [X2] at this
    refine ⟨t + (v - t) * V, ⟨le_add_of_nonneg_right (mul_nonneg (by linarith) V.2.1), ?_⟩, hV'⟩
    by_contra hlt
    obtain ⟨W, hW, he'⟩ := hmono ⟨_, Y1⟩ (Subtype.coe_le_coe.1 (by
      show (t₁ - t) / (v - t) ≤ (V : ℝ)
      rw [div_le_iff₀ (by linarith)]; linarith [not_le.1 hlt]))
    have h1 : a.pos (s + (u - s) * W) = b.pos t₁ := by
      have := OnePoint.coe_injective he'
      rwa [Y2] at this
    refine hεa ?_ h1
    have h2 : (W : ℝ) ≤ (r - s) / (u - s) := hW
    rw [le_div_iff₀ (by linarith)] at h2
    have h3 : 0 ≤ (u - s) * (W : ℝ) := mul_nonneg (by linarith) W.2.1
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith [hr.2]
  obtain ⟨σ, hc, hσm, hσs, hσu, hp⟩ := follow_of_subset hs1 (by linarith : t ≤ t₁)
    (ca.mono (Icc_subset_Icc le_rfl hs1u)) (cb.mono (Icc_subset_Icc le_rfl ht1v))
    (hAi.mono (Icc_subset_Icc (by linarith) hs1a)) (hBi.mono (Icc_subset_Icc (by linarith) ht1b))
    h0 hsub
  have hmaps : ∀ r ∈ Icc s s₁, σ r ∈ Icc t t₁ := fun r hr =>
    ⟨hσs ▸ hσm.monotoneOn ⟨le_rfl, hs1.le⟩ hr hr.1,
      (hσm.monotoneOn hr ⟨hs1.le, le_rfl⟩ hr.2).trans hσu⟩
  have h1 := h.2 s ⟨le_rfl, hsu.le⟩ t ⟨le_rfl, htv.le⟩ h0
  have h2 : Tendsto (fun z : ℝ × ℝ => ((z.1, σ z.1), (z.2, σ z.2)))
      (𝓝[Icc s s₁ ×ˢ Icc s s₁] (s, s)) (𝓝 ((s, t), (s, t))) := by
    have h3 := hc s ⟨le_rfl, hs1.le⟩
    rw [ContinuousWithinAt, hσs] at h3
    rw [nhdsWithin_prod_eq]
    have e1 : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝[Icc s s₁] s ×ˢ 𝓝[Icc s s₁] s) (𝓝[Icc s s₁] s) :=
      tendsto_fst
    have e2 : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (𝓝[Icc s s₁] s ×ˢ 𝓝[Icc s s₁] s) (𝓝[Icc s s₁] s) :=
      tendsto_snd
    exact ((e1.mono_right nhdsWithin_le_nhds).prodMk_nhds (h3.comp e1)).prodMk_nhds
      ((e2.mono_right nhdsWithin_le_nhds).prodMk_nhds (h3.comp e2))
  obtain ⟨η, hη, h4⟩ := Metric.mem_nhdsWithin_iff.1 (h2.eventually h1)
  set u' := min s₁ (s + η / 2) with hu'
  have hsu' : s < u' := lt_min hs1 (by linarith)
  have hI : Icc s u' ⊆ Icc s s₁ := Icc_subset_Icc le_rfl (min_le_left _ _)
  refine ⟨u', ⟨hsu', (min_le_left _ _).trans hs1u⟩, σ, hσs,
    ((hmaps u' (hI ⟨hsu'.le, le_rfl⟩)).2).trans ht1v, hc.mono hI, hσm.mono hI,
    fun r hr => hp r (hI hr), fun x _ => Eventually.of_forall fun z z1 z2 z3 => ?_⟩
  have hb1 : ∀ y ∈ Icc s u', dist y s < η := fun y hy => by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
    linarith [hy.2, min_le_right s₁ (s + η / 2)]
  have h5 := h4 (a := z) ⟨by
    rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (hb1 _ z1) (hb1 _ z2), ⟨hI z1, hI z2⟩⟩
  have h6 : ∀ r ∈ Icc s u', r ∈ Icc s u ∧ σ r ∈ Icc t v := fun r hr =>
    ⟨⟨hr.1, (hI hr).2.trans hs1u⟩, ⟨(hmaps r (hI hr)).1, (hmaps r (hI hr)).2.trans ht1v⟩⟩
  exact h5 (h6 _ z1).1 (h6 _ z1).2 (h6 _ z2).1 (h6 _ z2).2 z3 (hσm (hI z1) (hI z2) z3)
    (hp _ (hI z1)).symm (hp _ (hI z2)).symm

end IGBlueprint.Lib.N28_2Fin
