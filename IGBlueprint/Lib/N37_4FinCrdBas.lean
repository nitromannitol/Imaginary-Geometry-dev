import IGBlueprint.Lib.N37_4FinCrdShf
import IGBlueprint.Lib.N37_4FinRay

/-!
# Node 37.4, `LensStep` and `ChordStep`: the lens of the turned ray becomes a lens of the ray

`slD_arc`: the translation takes the compactified turned line to the line. `tame_of`: the lens of a closed pocket is `Tame`. `turn_based`: the moved
lens is a calibrated lens of the ray `e`, if the lens is one of the turned ray `e.addIndex M`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Lens
  IGBlueprint.Lib.N29_8Prop IGBlueprint.Lib.N28_1Fin

variable {l : Lens} {e : PlaneRay} {M : ℤ} {p : Seed} {θ T s₀ s₁ t₀ t₁ : ℝ} {f : ℝ → ℂ}

theorem deck_sub (M : ℤ) (w : ℂ) : deck M w - tn M = w := add_sub_cancel_right _ _

theorem tn_re (M : ℤ) : (tn M).re = 0 := by simp [tn]

theorem slD_arc (M : ℤ) (f : ℝ → ℂ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : slD (tn M) (lineArc (deck M ∘ f) s) = lineArc f s := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [lineArc_zero, lineArc_zero, slD_neg]
  · rw [lineArc_mid ⟨h0, h1⟩, lineArc_mid ⟨h0, h1⟩, slD_pk, Function.comp_apply, deck_sub]

theorem arc_diam (f : ℝ → ℂ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : lineArc f s ∈ insert (-1) Diam := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [lineArc_zero]; exact Or.inl rfl
  · exact Or.inr (lineArc_mem ⟨h0, h1⟩)

theorem comp_shift {A B : Set ℂ} {c : ℂ} (h : ∀ z, z + c ∈ A ↔ z ∈ B) {C : Set ℂ} (hC : IsComp A C) : IsComp B ((fun w => w - c) '' C) := by
  obtain ⟨z, hz, rfl⟩ := hC
  have hB : (fun w => w - c) '' A = B := by
    ext w; constructor
    · rintro ⟨v, hv, rfl⟩; exact (h _).1 (by rwa [sub_add_cancel])
    · exact fun hw => ⟨w + c, (h w).2 hw, by simp⟩
  refine ⟨z - c, hB ▸ mem_image_of_mem _ hz, ?_⟩
  rw [← hB]
  exact (Homeomorph.subRight c).image_connectedComponentIn hz

/-- The lens of a closed pocket has finite ends or the seed. -/
theorem tame_of (h : Ln e) (P : Pck e T s₀ s₁ t₀ t₁) (hb : l.based p θ e.sequence) (hen : l.entry = pt (lineArc e.tipLog s₀))
    (hex : l.exit = pt (lineArc e.tipLog s₁)) : Tame l :=
  ⟨hb.1.1, (exists_cellmap h.fine p θ hb.1).1, ⟨_, arc_diam _ P.cell.s0 (P.cell.slt.trans P.s1), hen⟩,
    ⟨_, arc_diam _ (P.cell.s0.trans P.cell.slt.le) P.s1, hex⟩⟩

/-- **The moved lens is a lens of the ray.** -/
theorem turn_based (h : Ln e) (P : Pck (e.addIndex M) T s₀ s₁ t₀ t₁) (hen : l.entry = pt (lineArc (e.addIndex M).tipLog s₀))
    (hex : l.exit = pt (lineArc (e.addIndex M).tipLog s₁)) (hr : bank l.chart .right = pt '' (lineArc (e.addIndex M).tipLog '' Ioo s₀ s₁))
    (hl : bank l.chart .left = pt '' (lineArc (deck 1 ∘ (e.addIndex M).tipLog) '' Ioo t₀ t₁)) (ht : Tame l)
    (hb : l.based p θ (e.addIndex M).sequence) : (tl l (tn M)).based p θ e.sequence ∧
      (tl l (tn M)).entry = pt (lineArc e.tipLog s₀) ∧ (tl l (tn M)).exit = pt (lineArc e.tipLog s₁) := by
  have hF := tipLog_turn e M
  have hG : deck 1 ∘ (e.addIndex M).tipLog = deck M ∘ (deck 1 ∘ e.tipLog) := by
    rw [hF]; funext t; simp only [Function.comp_apply, deck]; push_cast; ring
  have hf := h.fine
  have hfl := hf.line
  have hgl := h.line'
  have hc := P.cell
  have hs0 : s₀ < 1 := hc.slt.trans P.s1
  have ht0 : t₀ < 1 := hc.tlt.trans P.t1
  have a1 : 0 ≤ s₁ := hc.s0.trans hc.slt.le
  have b1 : 0 ≤ t₁ := hc.t0.trans hc.tlt.le
  have e0 : (tl l (tn M)).entry = pt (lineArc e.tipLog s₀) := by
    show pt (slD (tn M) (value l.entry)) = _
    rw [hen, hF]; exact congrArg pt (slD_arc M _ hc.s0 hs0)
  have e1 : (tl l (tn M)).exit = pt (lineArc e.tipLog s₁) := by
    show pt (slD (tn M) (value l.exit)) = _
    rw [hex, hF]; exact congrArg pt (slD_arc M _ a1 P.s1)
  have o0 : lineArc e.tipLog s₀ = lineArc (deck 1 ∘ e.tipLog) t₀ := by
    rw [← slD_arc M _ hc.s0 hs0, ← slD_arc M _ hc.t0 ht0, ← hF, ← hG, hc.opening]
  have o1 : lineArc e.tipLog s₁ = lineArc (deck 1 ∘ e.tipLog) t₁ := by
    rw [← slD_arc M _ a1 P.s1, ← slD_arc M _ b1 P.t1, ← hF, ← hG, hc.closing]
  have hbk : ∀ (s : Side) (f : ℝ → ℂ) (x y : ℝ), 0 ≤ x → y ≤ 1 → bank l.chart s = pt '' (lineArc (deck M ∘ f) '' Ioo x y) →
      bank (tl l (tn M)).chart s = pt '' (lineArc f '' Ioo x y) := fun s f x y hx hy hh => by
    have h1 : bank (tl l (tn M)).chart s = (fun q => pt (slD (tn M) (value q))) '' bank l.chart s := by
      unfold bank; rw [image_image]; rfl
    rw [h1, hh, image_image, image_image, image_image]
    exact image_congr fun u hu => congrArg pt (slD_arc M f (hx.trans hu.1.le) (hu.2.trans_le hy))
  have r' := hbk _ _ _ _ hc.s0 P.s1.le (hF ▸ hr)
  have l' := hbk _ _ _ _ hc.t0 P.t1.le (hG ▸ hl)
  have hz0 : (sheets p θ e.sequence 0).pos = e.tipLog := sheet_zero hf p θ
  have hz1 : (sheets p θ e.sequence 1).pos = deck 1 ∘ e.tipLog := (sheet_line hf p θ 1).2.1
  have hf' := hf.addIndex M
  have hz0' : (sheets p θ (e.addIndex M).sequence 0).pos = deck M ∘ e.tipLog := (sheet_zero hf' p θ).trans hF
  have hz1' : (sheets p θ (e.addIndex M).sequence 1).pos = deck M ∘ (deck 1 ∘ e.tipLog) := ((sheet_line hf' p θ 1).2.1).trans hG
  have harc : arc (e.addIndex M) = arc e := by unfold arc; rw [hF, N29_1.logSecants_deck]
  refine ⟨⟨⟨ht.tl_valid (tn_re M), ?_, ?_⟩, ?_, ?_⟩, e0, e1⟩
  · have h1 := hb.1.2.1
    rw [gap_sheets hf'] at h1
    rw [gap_sheets hf, dom_eq]
    refine comp_shift (fun z => ?_) h1
    have k1 := (N29_5Fin.side_deck hfl 0 M z).1
    have k2 := (N29_5Fin.side_deck hgl 0 M z).2
    rw [zero_add, deck_zero_comp] at k1 k2
    rw [hG, hF]
    exact and_congr k1 k2
  · have b0 := between_eq (a := sheets p θ e.sequence 0) (by rw [hz0]; exact hfl) hc.s0I hc.s1I hc.slt
    have b1 := between_eq (a := sheets p θ e.sequence 1) (by rw [hz1]; exact hgl) hc.t0I hc.t1I hc.tlt
    have c0 := (precedes_iff (a := sheets p θ e.sequence 0) (by rw [hz0]; exact hfl) hc.s0I hc.s1I).2 hc.slt.le
    have c1 := (precedes_iff (a := sheets p θ e.sequence 1) (by rw [hz1]; exact hgl) hc.t0I hc.t1I).2 hc.tlt.le
    rw [hz0] at b0 c0
    rw [hz1] at b1 c1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e0, e1]; exact c0
    · rw [e0, e1, o0, o1]; exact c1
    · rw [e0, e1, r']; exact b0.2
    · rw [e0, e1, l', o0, o1]; exact b1.2
  · intro s _ t _ hst x hx y hy hxs hyt
    have hx0 : ((x : ℝ) : ℂ) ∈ closure H \ {0} := ⟨ofReal_clH x, by simpa using (mem_ray.1.1 hx).ne'⟩
    have hy0 : ((y : ℝ) : ℂ) ∈ closure H \ {0} := ⟨ofReal_clH y, by simpa using (mem_ray.1.1 hy).ne'⟩
    rw [hz0, ht.tl_lift hx0] at hxs
    rw [hz0, ht.tl_lift hy0] at hyt
    have h3 := hb.2.1 s (by rw [(sheet_line hf' p θ 0).1]; trivial) t (by rw [(sheet_line hf' p θ 0).1]; trivial) hst x hx y hy
      (by rw [hz0', Function.comp_apply, ← hxs]; exact (sub_add_cancel _ _).symm)
      (by rw [hz0', Function.comp_apply, ← hyt]; exact (sub_add_cancel _ _).symm)
    rw [(sheet_line hf' p θ 0).2.2, harc] at h3
    rw [(sheet_line hf p θ 0).2.2]; exact h3
  · intro s _ t _ hst x hx y hy hxs hyt
    have hx0 : ((x : ℝ) : ℂ) ∈ closure H \ {0} := ⟨ofReal_clH x, by simpa using (mem_ray.2.1 hx).ne⟩
    have hy0 : ((y : ℝ) : ℂ) ∈ closure H \ {0} := ⟨ofReal_clH y, by simpa using (mem_ray.2.1 hy).ne⟩
    rw [hz1, ht.tl_lift hx0] at hxs
    rw [hz1, ht.tl_lift hy0] at hyt
    have h3 := hb.2.2 s (by rw [(sheet_line hf' p θ 1).1]; trivial) t (by rw [(sheet_line hf' p θ 1).1]; trivial) hst x hx y hy
      (by rw [hz1', Function.comp_apply, ← hxs]; exact (sub_add_cancel _ _).symm)
      (by rw [hz1', Function.comp_apply, ← hyt]; exact (sub_add_cancel _ _).symm)
    rw [(sheet_line hf' p θ 1).2.2, harc] at h3
    rw [(sheet_line hf p θ 1).2.2]; exact h3

end IGBlueprint.Lib.N37_4Fin
