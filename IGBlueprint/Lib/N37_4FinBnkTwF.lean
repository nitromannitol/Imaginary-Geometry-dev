import IGBlueprint.Lib.N37_4FinBnkTwE

/-!
# Node 37.4, `LensFit`: the lens which contains the region of the chart

`Cix.Fits.lens`: there is a based and scaled lens of the ray whose entry is the last contact, and a conformal map `ψ` of the half-plane into itself
with `l.liftMap ∘ ψ = i.lg e`; the map `ψ` has real boundary values on the base, and the origin goes to the origin.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N25_6Fin
open QuantumZipper (H)
open InteractingSLE.WangWu (jordanIn)
open IGBlueprint.Lib.N29_7Fin (Fine Psi Vis LiftOK sheet_zero sheet_line gap_sheets exists_cellmap exists_based exists_scaled mem_ray)
open IGBlueprint.Lib.N27_1Fin (hat)

variable {e : PlaneRay} {s₀ s₁ t₀ t₁ : ℝ} {f g : ℝ → ℂ} {i : Cix}

/-- A point of the lower line on the loop of a cell is on the lower wall. -/
theorem cell_low (c : Cell f g s₀ s₁ t₀ t₁) (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : lineArc f s ∈ loop f g s₀ s₁ t₀ t₁) : s ∈ Icc s₀ s₁ := by
  rcases h with ⟨s', hs', he⟩ | ⟨t, ht, he⟩
  · rwa [← lineArc_injOn hf (c.sIcc hs') hs he]
  · exact ⟨(contact_le_iff hf hg hfg c.s0I c.t0I hs (c.tIcc ht) c.opening he.symm).2 ht.1,
      (contact_le_iff hf hg hfg hs (c.tIcc ht) c.s1I c.t1I he.symm c.closing).2 ht.2⟩

/-- A point of the upper line on the loop of a cell is on the upper wall. -/
theorem cell_up (c : Cell f g s₀ s₁ t₀ t₁) (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : lineArc g t ∈ loop f g s₀ s₁ t₀ t₁) : t ∈ Icc t₀ t₁ := by
  rcases h with ⟨s, hs, he⟩ | ⟨t', ht', he⟩
  · exact ⟨(contact_le_iff hf hg hfg c.s0I c.t0I (c.sIcc hs) ht c.opening he).1 hs.1,
      (contact_le_iff hf hg hfg (c.sIcc hs) ht c.s1I c.t1I he c.closing).1 hs.2⟩
  · rwa [← lineArc_injOn hg (c.tIcc ht') ht he]

/-- An injective continuous map of a compact set reflects limits. -/
theorem tendsto_of_chart {F : Sph → Sph} {K : Set Sph} (hK : IsCompact K) (hc : ContinuousOn F K) (hi : InjOn F K) {u : ℂ → Sph} {l : Filter ℂ}
    (hu : ∀ᶠ z in l, u z ∈ K) {q : Sph} (hq : q ∈ K) (h : Tendsto (fun z => F (u z)) l (𝓝 (F q))) : Tendsto u l (𝓝 q) := by
  refine hK.tendsto_nhds_of_unique_mapClusterPt hu fun y hy hcl => hi hy hq ?_
  obtain ⟨V, hV, h1⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  exact tendsto_nhds_unique ((hc y hy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, hV hu⟩)) (h.mono_left hV)

theorem realPt_clos (y : ℝ) : realPt y ∈ closure half :=
  image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt (N29_7Fin.ofReal_clH y))

namespace Cix

theorem Ok.lg_inj (h : i.Ok) (hg : e.generated) : InjOn (i.lg e) H := by
  intro z hz w hw he
  have h1 := N29_7Fin.Psi_inj hg _ (h.plc_mem e hz) (h.plc_mem e hw) he
  have h2 : hat i.m i.k z = hat i.m i.k w := add_left_cancel h1
  rw [N27_1Fin.hat_up hz, N27_1Fin.hat_up hw] at h2
  exact h.chart.inj hz hw h2

/-- **The lens of the chart.** -/
theorem Fits.lens (h : i.Fits e) (hk : i.Ok) (hl : Ln e) (La : Lst e i.t s₀ t₀) {p : Seed} {θ : ℝ} {b : Passage}
    (hP : logPartition (sheets p θ e.sequence 0) b (sheets p θ e.sequence 1)) :
    ∃ (l : Lens) (ψ : ℂ → ℂ), l.based p θ e.sequence ∧ l.scaled ∧ l.entry = pt (lineArc e.tipLog s₀) ∧ DifferentiableOn ℂ ψ H ∧ InjOn ψ H ∧
      MapsTo ψ H H ∧ (∀ z ∈ H, l.liftMap (ψ z) = i.lg e z) ∧ (∀ x ∈ Ioo (-1 : ℝ) 1, ∃ y : ℝ, Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ))) ∧
        Tendsto ψ (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 0) := by
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have hgen := hl.fine.gen
  have hgap := h.gap hk hl La
  obtain ⟨⟨β, B⟩, ⟨β', B'⟩, B0⟩ := h.banks hk hl La
  have hf := hl.fine.line
  have hg := hl.line'
  have ha := sheet_zero hl.fine p θ
  have hc := (sheet_line hl.fine p θ 1).2.1
  have hac : (sheets p θ e.sequence 1).pos = deck 1 ∘ (sheets p θ e.sequence 0).pos := by rw [ha, hc]
  have hl0 : ProperLine (sheets p θ e.sequence 0).pos := by rw [ha]; exact hf
  have hl1 : ProperLine (sheets p θ e.sequence 1).pos := by rw [hc]; exact hg
  have hb : Below (sheets p θ e.sequence 0).pos (sheets p θ e.sequence 1).pos := by rw [ha, hc]; exact hl.below
  have hwg : i.lg e Complex.I ∈ (sheets p θ e.sequence 0).gapRegion (sheets p θ e.sequence 1) := by rw [gap_sheets hl.fine]; exact hgap _ hI
  obtain ⟨l₀, hl₀, hd₀⟩ := N29_5Fin.exists_incident hl0 hac hb hwg
  obtain ⟨n, hn⟩ := exists_based hl.fine p θ hP hl₀
  obtain ⟨hL₀, -⟩ := exists_cellmap hl.fine p θ hn.1
  obtain ⟨l, h1, h2, h3⟩ := exists_scaled hL₀ hn
  obtain ⟨hL, -⟩ := exists_cellmap hl.fine p θ h1.1
  have hdom : points l.dom = connectedComponentIn (Gap e.tipLog (deck 1 ∘ e.tipLog)) (i.lg e Complex.I) := by
    rw [h2, ← gap_sheets hl.fine p θ]; exact hd₀
  have hsub : ∀ z ∈ H, i.lg e z ∈ points l.dom := by
    have h4 : IsPreconnected (i.lg e '' H) := N27_1Fin.convex_H.isPreconnected.image _ (hk.lg_diff hgen).continuousOn
    have h5 := h4.subset_connectedComponentIn (mem_image_of_mem _ hI) (F := Gap e.tipLog (deck 1 ∘ e.tipLog)) (by
      rintro _ ⟨z, hz, rfl⟩; exact hgap z hz)
    rw [hdom]; exact fun z hz => h5 (mem_image_of_mem _ hz)
  obtain ⟨u₀, u₁, v₀, v₁, c, hen, hex, hroom⟩ := N29_5Fin.cell_of_incident hl0 hac hb h1.1
  -- the banks of the lens
  have hbk : ∀ {a : Passage} {s : Side} {x₀ x₁ : ℝ}, ProperLine a.pos → (a.packedLine.between l.entry l.exit).openTrace = bank l.chart s →
      x₀ ∈ Icc (0 : ℝ) 1 → x₁ ∈ Icc (0 : ℝ) 1 → x₀ < x₁ → l.entry = pt (lineArc a.pos x₀) → l.exit = pt (lineArc a.pos x₁) →
        bank l.chart s = pt '' (lineArc a.pos '' Ioo x₀ x₁) := fun hal hp h4 h5 h6 e0 e1 => by
    rw [← hp, e0, e1]; exact (between_eq hal h4 h5 h6).2
  have bR := hbk hl0 h1.1.2.2.2.2.1 c.s0I c.s1I c.slt hen hex
  have bL := hbk hl1 h1.1.2.2.2.2.2 c.t0I c.t1I c.tlt (by rw [hen, c.opening]) (by rw [hex, c.closing])
  rw [ha, hc] at c hroom
  rw [ha] at bR hen
  rw [hc] at bL
  have hjn : ∀ z ∈ H, pk (i.lg e z) ∈ jordanIn (loop e.tipLog (deck 1 ∘ e.tipLog) u₀ u₁ v₀ v₁) := fun z hz => by
    have h6 : packed (i.lg e z) ∈ l.room := mem_image_of_mem _ (hsub z hz)
    rw [hroom] at h6
    obtain ⟨y, hy, he⟩ := h6
    rwa [← show y = pk (i.lg e z) from OnePoint.coe_injective he]
  have hloop : ∀ {k : ℝ → ℂ} {x u : ℝ}, (k = e.tipLog ∨ k = deck 1 ∘ e.tipLog) → u ∈ Ioo (0 : ℝ) 1 →
      Tendsto (i.lg e) (𝓝[H] (x : ℂ)) (𝓝 (k (lt u))) → lineArc k u ∈ loop e.tipLog (deck 1 ∘ e.tipLog) u₀ u₁ v₀ v₁ := by
    intro k x u hkk hu ht
    have := Lfa.neBot_real x
    have h4 : lineArc k u ∈ closure (jordanIn (loop e.tipLog (deck 1 ∘ e.tipLog) u₀ u₁ v₀ v₁)) := by
      rw [lineArc_mid hu]
      exact mem_closure_of_tendsto ((continuous_pk.tendsto _).comp ht) (by filter_upwards [self_mem_nhdsWithin] with z hz using hjn z hz)
    rw [InteractingSLE.WangWu.closure_jordanIn (c.jordan hf hg)] at h4
    refine h4.resolve_left fun h5 => ?_
    obtain ⟨w, hw, he⟩ := c.inside_gap hf hg hl.below h5
    rw [lineArc_mid hu] at he
    have h6 := gap_ranges hf hg hw
    rw [pk_injective he] at h6
    rcases hkk with rfl | rfl
    · exact h6.1 ⟨_, rfl⟩
    · exact h6.2 ⟨_, rfl⟩
  have mR : ∀ x ∈ Ioo (0 : ℝ) 1, β x ∈ Ioo (0 : ℝ) 1 := fun x hx => ⟨La.s0.1.trans_lt (B.mem x hx).1, (B.mem x hx).2⟩
  have mL : ∀ x ∈ Ioo (-1 : ℝ) 0, β' x ∈ Ioo (0 : ℝ) 1 := fun x hx => ⟨La.t0.1.trans_lt (B'.mem x hx).1, (B'.mem x hx).2⟩
  have iR : ∀ x ∈ Ioo (0 : ℝ) 1, β x ∈ Icc u₀ u₁ := fun x hx =>
    cell_low c hf hg hl.below (Ioo_subset_Icc_self (mR x hx)) (hloop (Or.inl rfl) (mR x hx) (B.lim x hx))
  have iL : ∀ x ∈ Ioo (-1 : ℝ) 0, β' x ∈ Icc v₀ v₁ := fun x hx =>
    cell_up c hf hg hl.below (Ioo_subset_Icc_self (mL x hx)) (hloop (Or.inr rfl) (mL x hx) (B'.lim x hx))
  have hs0I : s₀ ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self La.s0
  have ht0I : t₀ ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self La.t0
  have q1 : u₀ ≤ s₀ := not_lt.1 fun h4 => by obtain ⟨x, hx, h5⟩ := B.low _ h4; exact absurd (iR x hx).1 (not_le.2 h5)
  have q2 : s₀ < u₁ := (B.mem (1 / 2) (by constructor <;> norm_num)).1.trans_le (iR (1 / 2) (by constructor <;> norm_num)).2
  have es : s₀ = u₀ := by
    rcases q1.eq_or_lt with h4 | h4
    · exact h4.symm
    · exact absurd La.hit (c.free s₀ ⟨h4, q2⟩ t₀ ht0I)
  subst es
  have et : t₀ = v₀ := lineArc_injOn hg ht0I c.t0I (La.hit.symm.trans c.opening)
  subst et
  have oR : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ y : ℝ, l.chart (realPt y) = pt (lineArc e.tipLog (β x)) := fun x hx => by
    obtain ⟨x', hx', h4⟩ := B.top x hx
    have h5 : pt (lineArc e.tipLog (β x)) ∈ bank l.chart .right := by
      rw [bR]; exact mem_image_of_mem _ (mem_image_of_mem _ ⟨(B.mem x hx).1, h4.trans_le (iR x' hx').2⟩)
    obtain ⟨_, ⟨y, -, rfl⟩, he⟩ := h5
    exact ⟨y, he⟩
  have oL : ∀ x ∈ Ioo (-1 : ℝ) 0, ∃ y : ℝ, l.chart (realPt y) = pt (lineArc (deck 1 ∘ e.tipLog) (β' x)) := fun x hx => by
    obtain ⟨x', hx', h4⟩ := B'.top x hx
    have h5 : pt (lineArc (deck 1 ∘ e.tipLog) (β' x)) ∈ bank l.chart .left := by
      rw [bL]; exact mem_image_of_mem _ (mem_image_of_mem _ ⟨(B'.mem x hx).1, h4.trans_le (iL x' hx').2⟩)
    obtain ⟨_, ⟨y, -, rfl⟩, he⟩ := h5
    exact ⟨y, he⟩
  -- the map
  set ψ : ℂ → ℂ := fun z => Function.invFunOn l.liftMap H (i.lg e z) with hψ
  have hHc : H ⊆ closure IGBlueprint.H \ {0} := fun z hz => ⟨subset_closure hz, fun h0 => by
    have h0' : z = 0 := h0
    have h4 : 0 < z.im := hz
    rw [h0'] at h4; simp at h4⟩
  have hin : InjOn l.liftMap H := hL.inj.mono hHc
  have him : ∀ z ∈ H, i.lg e z ∈ l.liftMap '' H := fun z hz => hL.surj (hsub z hz)
  have hmap : MapsTo ψ H H := fun z hz => Function.invFunOn_mem (him z hz)
  have hval : ∀ z ∈ H, l.liftMap (ψ z) = i.lg e z := fun z hz => Function.invFunOn_eq (him z hz)
  have hdiff : DifferentiableOn ℂ ψ H := by
    have h4 := SmallGammaGeodesics.CC.differentiableOn_leftInv QuantumZipper.isOpen_H hL.diff hin fun z hz => hin.leftInvOn_invFunOn hz
    exact h4.comp (hk.lg_diff hgen) him
  have hinj : InjOn ψ H := fun z hz w hw he => hk.lg_inj hgen hz hw (by rw [← hval z hz, ← hval w hw, he])
  have hcp : IsCompact (closure half) := isClosed_closure.isCompact
  have hlim : ∀ {x y : ℝ} {w : ℂ}, Tendsto (fun z => pk (i.lg e z)) (𝓝[H] (x : ℂ)) (𝓝 w) → l.chart (realPt y) = pt w →
      Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ)) := by
    intro x y w h4 h5
    refine OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 ?_
    refine tendsto_of_chart hcp h1.1.1.2.2.1 h1.1.1.2.2.2.1.injOn ?_ (realPt_clos y) ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure (mem_image_of_mem _ (hmap hz))
    · change Tendsto _ _ (𝓝 (l.chart (realPt y)))
      rw [h5]
      refine ((OnePoint.continuous_coe.tendsto w).comp h4).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h6 := hL.chart (ψ z) (hHc (hmap hz))
      show pt (pk (i.lg e z)) = l.chart (pt (ψ z))
      rw [h6, hval z hz]
  have hz0 : Tendsto ψ (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 ((0 : ℝ) : ℂ)) := hlim B0 (by
    show l.chart (pt ((0 : ℝ) : ℂ)) = _; rw [Complex.ofReal_zero]; exact hen)
  refine ⟨l, ψ, h1, h3, hen, hdiff, hinj, hmap, hval, fun x hx => ?_, by rwa [Complex.ofReal_zero] at hz0 ⊢⟩
  rcases lt_trichotomy x 0 with h4 | rfl | h4
  · have hx' : x ∈ Ioo (-1 : ℝ) 0 := ⟨hx.1, h4⟩
    obtain ⟨y, hy⟩ := oL x hx'
    refine ⟨y, hlim ?_ hy⟩
    rw [lineArc_mid (mL x hx')]; exact (continuous_pk.tendsto _).comp (B'.lim x hx')
  · exact ⟨0, hz0⟩
  · have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨h4, hx.2⟩
    obtain ⟨y, hy⟩ := oR x hx'
    refine ⟨y, hlim ?_ hy⟩
    rw [lineArc_mid (mR x hx')]; exact (continuous_pk.tendsto _).comp (B.lim x hx')

end Cix
end IGBlueprint.Lib.N37_4Fin
