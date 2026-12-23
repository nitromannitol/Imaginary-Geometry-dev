import IGBlueprint.Lib.N72_3FinCfgRel
import IGBlueprint.Lib.N59_1FinTrkLin
import IGBlueprint.Lib.N62_6FinQRb

/-!
# Node 72.3, `CfgStep`: two walls on one line

If the upper wall is the next sheet of the lower wall, then the last part of the upper wall is the real segment from `1 + q` to the root (`Cy.line`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N48_4Fin (Str Con sig_mem lt_sig arc_sig sig_lt)
open IGBlueprint.Lib.N55_1Fin (Bd Wl)
open Real (sigmoid)

local notation "I" => unitInterval

theorem down_congr {f g : ℝ → ℂ} (h : range f = range g) : downSet f = downSet g := by unfold downSet; rw [h]

variable {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ} {x₀ y₀ y₁ t₁ q : ℝ}

namespace Cy

variable (h : Cy e a b T d s E Y x₀ y₀ y₁ t₁ q)
include h

/-- The limit on the next sheet. -/
theorem fw_next (hl : range b.pos = range (deck 1 ∘ a.pos)) {y x : ℝ} (hy : y < y₁) (hx : x < x₀) (e1 : b.pos x = deck 1 (a.pos y)) :
    Fw b E (b.pos x) = deck 1 (Fw b E (a.pos y)) := by
  have h1 : Tendsto (deck 1) (𝓝[downSet a.pos] (a.pos y)) (𝓝[downSet b.pos] (b.pos x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨e1 ▸ (deck_cont 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [down_congr hl]
    have := (N55_1Fin.side1 h.la 0 z).2.2 (by rw [dz]; exact hz)
    rwa [zero_add] at this
  have h2 : 𝓝[downSet a.pos] (a.pos y) ≤ 𝓝[downSet b.pos] (a.pos y) := nhdsWithin_mono _ h.below1.1
  have h3 := (h.fw_lim (h.nwb hx)).comp h1
  have h4 : Tendsto (fun z => deck 1 (Ei E z)) (𝓝[downSet a.pos] (a.pos y)) (𝓝 (deck 1 (Fw b E (a.pos y)))) :=
    ((deck_cont 1).tendsto _).comp ((h.fw_lim (h.nwa hy)).mono_left h2)
  have : (𝓝[downSet a.pos] (a.pos y)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (h.la.subset_closure_sides ⟨y, rfl⟩).2
  refine tendsto_nhds_unique (h3.congr' ?_) h4
  filter_upwards [h2 (h.nw_U (h.nwa hy))] with z hz using (h.deck_U hz 1).2

theorem exists_star (hl : range b.pos = range (deck 1 ∘ a.pos)) : ∃ xs < x₀, b.pos xs = deck 1 (a.pos y₁) ∧ Gl b E x₀ xs = ax (1 + q) := by
  have hr : ∀ y, ∃ x, b.pos x = deck 1 (a.pos y) := fun y => by
    have : deck 1 (a.pos y) ∈ range b.pos := hl ▸ ⟨y, rfl⟩
    exact this
  choose π hπ using hr
  have h1 : π y₁ < x₀ := by
    rcases lt_trichotomy (π y₁) x₀ with h2 | h2 | h2
    · exact h2
    · have := hπ y₁
      rw [h2, h.hy] at this
      exact absurd (h.la.inj (deck_inj 1 this)) h.lt.ne'
    · exact absurd (h.ord1 h.hy (hπ y₁) h2) (not_lt.2 h.lt.le)
  refine ⟨π y₁, h1, hπ y₁, ?_⟩
  have h2 : Continuous π := by
    refine (line_emb h.lb).isInducing.continuous_iff.2 ?_
    exact ((deck_cont 1).comp h.la.cont).congr fun y => (hπ y).symm
  have h3 : Tendsto (fun y => Gl b E x₀ (π y)) (𝓝[<] y₁) (𝓝 (Gl b E x₀ (π y₁))) := (h.line_g.cont.comp h2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun y => deck 1 (Fw b E (a.pos y))) (𝓝[<] y₁) (𝓝 (deck 1 (ax q))) := ((deck_cont 1).tendsto _).comp h.lim
  rw [ax_deck, Int.cast_one, add_comm] at h4
  refine tendsto_nhds_unique (h3.congr' ?_) h4
  have h5 : ∀ᶠ y in 𝓝[<] y₁, π y < x₀ := h2.continuousAt.eventually (Iio_mem_nhds h1) |>.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h5] with y hy h6
  rw [gl_lt h6, h.fw_next hl hy h6 (hπ y)]

/-- The upper wall is on the axis after `xs`. -/
theorem star_real (hl : range b.pos = range (deck 1 ∘ a.pos)) {xs : ℝ} (h1 : b.pos xs = deck 1 (a.pos y₁)) {x : ℝ} (hx : x ∈ Icc xs x₀) : (Gl b E x₀ x).re = 0 := by
  rcases hx.2.eq_or_lt with h2 | h2
  · rw [h2, gl_x₀]; rfl
  rw [gl_lt h2]
  obtain ⟨h3, h4⟩ := h.fw_spec (h.nwb h2)
  refine h3.eq_or_lt.resolve_right fun h5 => ?_
  obtain ⟨y, hy⟩ : ∃ y, deck 1 (a.pos y) = b.pos x := by
    have : b.pos x ∈ range (deck 1 ∘ a.pos) := hl ▸ ⟨x, rfl⟩
    exact this
  have h6 : y₁ ≤ y := by
    rcases hx.1.eq_or_lt with h7 | h7
    · rw [← h7, h1] at hy; exact (h.la.inj (deck_inj 1 hy)).ge
    · exact (h.ord1 h1 hy.symm h7).le
  obtain ⟨t, ht, h7⟩ := (h.old_a y).2 h6
  exact h.out _ h5 1 t ht (by rw [h4, h7, hy])

/-- **Two walls on one line.** -/
theorem line (hl : range b.pos = range (deck 1 ∘ a.pos)) : ∃ t ∈ Ioo (0 : ℝ) 1, (Zb a b E x₀ y₁ q .left).part t 1 = linePiece (1 + q) 0 ∧
    Disjoint ((Zb a b E x₀ y₁ q .left).run '' Ioo 0 t) (realPt '' Icc 0 (1 + q)) := by
  have hg := h.line_g
  have hq : 0 < 1 + q := by linarith [h.hq.1]
  obtain ⟨xs, h1, h2, h3⟩ := h.exists_star hl
  obtain ⟨ψ, W⟩ := exists_wc hg (sig_mem x₀)
  have mx : ∀ {x}, x ≤ x₀ → sigmoid x ∈ Icc 0 (sigmoid x₀) := fun {x} hx => ⟨(sig_mem _).1.le, sig_le.2 hx⟩
  -- the segment is covered
  have h4 : ∀ r ∈ Icc 0 (1 + q), ∃ x ∈ Icc xs x₀, Gl b E x₀ x = ax r := fun r hr => by
    have h5 : ContinuousOn (fun x => (Gl b E x₀ x).im) (Icc xs x₀) := (Complex.continuous_im.comp hg.cont).continuousOn
    have h6 := intermediate_value_Icc' h1.le h5
    simp only [h3, gl_x₀, ax_im, Complex.zero_im] at h6
    obtain ⟨x, hx, h7⟩ := h6 (show fullTurn * r ∈ _ from ⟨mul_nonneg ft_pos.le hr.1, mul_le_mul_of_nonneg_left hr.2 ft_pos.le⟩)
    exact ⟨x, hx, Complex.ext (by rw [h.star_real hl h2 hx, ax_re]) (by rw [ax_im]; exact h7)⟩
  have h5 : ∀ r, realPt r = pt (sc (ax r)) := fun r => by rw [sc_ax]; rfl
  have m1 : ψ (sigmoid xs) ∈ Ioo (0:ℝ) 1 := ⟨by rw [← W.zero]; exact W.mono ⟨le_rfl, (sig_mem _).1.le⟩ (mx h1.le) (sig_mem _).1,
    by rw [← W.one]; exact W.mono (mx h1.le) (mx le_rfl) (sig_iff.2 h1)⟩
  refine ⟨ψ (sigmoid xs), m1, ?_, ?_⟩
  · obtain ⟨l1, l2, l3, l4⟩ : (linePiece (1 + q) 0).Simple ∧ (linePiece (1 + q) 0).start = realPt (1 + q) ∧ (linePiece (1 + q) 0).finish = realPt 0 ∧
        (linePiece (1 + q) 0).trace = realPt '' Icc 0 (1 + q) := by
      refine ⟨(N59_1Fin.line_simple hq.ne').1, (N59_1Fin.line_simple hq.ne').2, N62_6Fin.line_fin _ _, ?_⟩
      rw [N62_7Fin.Slit.line_trace, uIcc_of_ge hq.le]
    refine (N64_5Fin.same_of_sub l1 (N62_4Cor.part_simple m1.1.le m1.2 le_rfl fun u hu v hv e1 => W.simple ⟨m1.1.le.trans hu.1, hu.2⟩ ⟨m1.1.le.trans hv.1, hv.2⟩ e1) ?_ ?_ ?_).symm
    · rw [l2, N60_4Fin.part_start]
      show _ = (wp (Gl b E x₀) (sigmoid x₀)).run _
      rw [W.run _ (mx h1.le), wf_sig, h3, h5]
    · rw [l3]
      show _ = ((wp (Gl b E x₀) (sigmoid x₀)).part _ 1).finish
      rw [N60_4Fin.part_finish, ← W.one, W.run _ (mx le_rfl), wf_sig, gl_x₀, h5, ax_zero]
    · rw [l4, N15_1.trace_part _ m1.1.le m1.2.le le_rfl]
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨x, hx, h6⟩ := h4 r hr
      refine ⟨ψ (sigmoid x), ⟨(W.mono.le_iff_le (mx h1.le) (mx hx.2)).2 (sig_le.2 hx.1), (W.mem _ (mx hx.2)).2⟩, ?_⟩
      show (wp (Gl b E x₀) (sigmoid x₀)).run _ = _
      rw [W.run _ (mx hx.2), wf_sig, h6, h5]
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨r, hr, h6⟩
    obtain ⟨t, ht, rfl⟩ := W.surj u ⟨hu.1.le, hu.2.le.trans m1.2.le⟩
    obtain ⟨x, hx, h7⟩ := h4 r hr
    have h8 : t = sigmoid x := by
      refine W.inj ht (mx hx.2) ?_
      rw [wf_sig, h7, ← h5, h6]; exact (W.run t ht).symm
    have h9 := (W.mono.lt_iff_lt ht (mx h1.le)).1 hu.2
    rw [h8, sig_iff] at h9
    exact absurd hx.1 (not_le.2 h9)

end Cy

end IGBlueprint.Lib.N72_3Fin.Cfg
