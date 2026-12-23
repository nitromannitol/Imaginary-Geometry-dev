import IGBlueprint.Lib.N53_1FinHTwo

/-!
# Node 53.1, `HitStep`: the bank marks of one arc on two lines

`two_lines`: if one path runs along two lines of two fields, there is a bank mark of each late arc of the path which gives the difference of the two
angles of the lines.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N40_4Fin (LineP isClosed_rg)
open IGBlueprint.Lib.N46_2Fin (Ready slitMap slitLift)

variable {p : Seed} {g g' : PlaneField} {θ θ' : ℝ} {e : Curve} {u : ℝ → ℂ} {t₀ t₁ t₂ : ℝ} {a c a' c' : Passage} {σ σ' k : ℝ → ℝ}

/-- An interval on which a path is off a closed set. -/
theorem shrink {S : Set ℂ} (hS : IsClosed S) (hu : ContinuousOn u (Icc t₁ t₂)) (h : ∀ s s', t₁ ≤ s → s < s' → s' ≤ t₂ → ¬ u '' Icc s s' ⊆ S)
    {q q' : ℝ} (h1 : t₁ ≤ q) (h2 : q < q') (h3 : q' ≤ t₂) : ∃ r r', q ≤ r ∧ r < r' ∧ r' ≤ q' ∧ ∀ s ∈ Icc r r', u s ∉ S := by
  obtain ⟨_, ⟨s, hs, rfl⟩, h4⟩ := not_subset.1 (h q q' h1 h2 h3)
  have hc : ContinuousWithinAt u (Icc q q') s := (hu.mono (Icc_subset_Icc h1 h3)) s hs
  obtain ⟨ε, hε, h5⟩ := Metric.mem_nhdsWithin_iff.1 (hc (hS.isOpen_compl.mem_nhds h4))
  have key : ∀ v ∈ Icc q q', |v - s| < ε → u v ∉ S := fun v hv hvs => h5 ⟨by rwa [mem_ball, Real.dist_eq], hv⟩
  rcases hs.2.lt_or_eq with h6 | h6
  · have h7 : 0 < min (ε / 2) (q' - s) := lt_min (half_pos hε) (sub_pos.2 h6)
    refine ⟨s, s + min (ε / 2) (q' - s), hs.1, by linarith, by linarith [min_le_right (ε / 2) (q' - s)], fun v hv => ?_⟩
    have := min_le_left (ε / 2) (q' - s)
    exact key v ⟨hs.1.trans hv.1, by linarith [hv.2, min_le_right (ε / 2) (q' - s)]⟩ (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  · subst h6
    have h7 : 0 < min (ε / 2) (s - q) := lt_min (half_pos hε) (sub_pos.2 h2)
    refine ⟨s - min (ε / 2) (s - q), s, by linarith [min_le_right (ε / 2) (s - q)], by linarith, le_rfl, fun v hv => ?_⟩
    have := min_le_left (ε / 2) (s - q)
    exact key v ⟨by linarith [hv.1, min_le_right (ε / 2) (s - q)], hv.2⟩ (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)

/-- The path does not share a piece with the neighbours of its line. -/
theorem Gl.free (H : Gl p g θ a c) (T : Tl u a.pos t₀ σ) {s s' : ℝ} (hs : t₀ ≤ s) (hss : s < s') :
    ¬ u '' Icc s s' ⊆ range c.pos ∧ ¬ u '' Icc s s' ⊆ range (deck (-1) ∘ a.pos) := by
  have hge : ∀ r ∈ Icc s s', t₀ ≤ r := fun r hr => hs.trans hr.1
  have hσ : σ s < σ s' := T.mono hs (hs.trans hss.le) hss
  have h1 : a.pos '' Icc (σ s) (σ s') ⊆ u '' Icc s s' := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc hss.le (T.cont.mono fun r hr => hge r hr) hr
    exact ⟨v, hv, T.eq v (hge v hv)⟩
  refine ⟨fun h => H.na _ _ hσ (h1.trans h), fun h => H.nc _ _ hσ ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨v, hv⟩ := h (h1 ⟨r, hr, rfl⟩)
  refine ⟨v, ?_⟩
  rw [H.pos, Function.comp_apply, ← hv]
  simp only [Function.comp_apply, deck]; push_cast; ring

/-- A free place of the positive bank, above both lines. -/
theorem exists_place (H : Gl p g θ a c) (H' : Gl p g' θ' a' c') (A : Arc e u t₁ t₂) (T : Tl u a.pos t₀ σ) (T' : Tl u a'.pos t₀ σ') (ht : t₀ ≤ t₁)
    (hkc : Continuous k) (hk : ∀ x : ℝ, k x ∈ Icc t₁ t₂ ∧ e.slitChart (pt x) = pt (u (k x))) (h0 : k 0 = t₁) (h1 : Tendsto k atTop (𝓝 t₂)) :
    ∃ x : ℚ, 0 < x ∧ ∃ δ > 0, StrictMonoOn k (Ioo (x - δ) (x + δ)) ∧ (∃ l y₀ G, l.calibrated a c ∧ l.scaled ∧ Up a c (slitMap e x) l y₀ G δ) ∧
      ∃ l y₀ G, l.calibrated a' c' ∧ l.scaled ∧ Up a' c' (slitMap e x) l y₀ G δ := by
  have cl : ∀ {a : Passage}, LineP a → IsClosed (range (deck (-1) ∘ a.pos)) := fun h => isClosed_rg (N29_2.properLine_deck h.line (-1))
  have fr := fun s s' (hs : t₁ ≤ s) (hss : s < s') (_ : s' ≤ t₂) => H.free T (ht.trans hs) hss
  have fr' := fun s s' (hs : t₁ ≤ s) (hss : s < s') (_ : s' ≤ t₂) => H'.free T' (ht.trans hs) hss
  obtain ⟨p₁, q₁, a1, a2, a3, a4⟩ := shrink (isClosed_rg H.lc.line) A.cont (fun s s' h h' h'' => (fr s s' h h' h'').1) le_rfl A.lt le_rfl
  obtain ⟨p₂, q₂, b1, b2, b3, b4⟩ := shrink (cl H.la) A.cont (fun s s' h h' h'' => (fr s s' h h' h'').2) a1 a2 a3
  obtain ⟨p₃, q₃, c1, c2, c3, c4⟩ := shrink (isClosed_rg H'.lc.line) A.cont (fun s s' h h' h'' => (fr' s s' h h' h'').1) (a1.trans b1) b2 (b3.trans a3)
  obtain ⟨p₄, q₄, d1, d2, d3, d4⟩ := shrink (cl H'.la) A.cont (fun s s' h h' h'' => (fr' s s' h h' h'').2) (a1.trans (b1.trans c1)) c2 (c3.trans (b3.trans a3))
  have hoff : ∀ s ∈ Ioo p₄ q₄, (u s ∉ range c.pos ∧ u s ∉ range (deck (-1) ∘ a.pos)) ∧ u s ∉ range c'.pos ∧ u s ∉ range (deck (-1) ∘ a'.pos) := fun s hs =>
    ⟨⟨a4 s ⟨by linarith [hs.1], by linarith [hs.2]⟩, b4 s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩, c4 s ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      d4 s ⟨hs.1.le, hs.2.le⟩⟩
  have hp4 : t₁ ≤ p₄ := by linarith
  have hq4 : q₄ ≤ t₂ := by linarith
  have hin : ∀ s ∈ Ioo p₄ q₄, s ∈ Ioo t₁ t₂ := fun s hs => ⟨hp4.trans_lt hs.1, hs.2.trans_le hq4⟩
  obtain ⟨x₀, hx₀, hkx, hinc⟩ := exists_incr hkc h0 h1 hp4 d2 hq4
  obtain ⟨δ, hδ, h2⟩ := typ_at H.la H.lc H.pos H.below A T ht hkc hk (hin _ hkx) (hoff _ hkx).1.1 (hoff _ hkx).1.2
  have hm : StrictMonoOn k (Ioo (x₀ - δ) (x₀ + δ)) := by
    rcases h2 with ⟨-, -, -, -, -, -, h⟩ | h
    · exact h
    · obtain ⟨y, hy, hlt⟩ := hinc δ hδ
      exact absurd hlt (not_lt.2 (h ⟨by linarith, by linarith⟩ ⟨by linarith [hy.1], hy.2⟩ hy.1).le)
  have hnb : ∀ᶠ y in 𝓝 x₀, y ∈ Ioo (x₀ - δ) (x₀ + δ) ∧ k y ∈ Ioo p₄ q₄ ∧ 0 < y :=
    Filter.Eventually.and (Ioo_mem_nhds (by linarith) (by linarith)) ((hkc.continuousAt.eventually (isOpen_Ioo.mem_nhds hkx)).and (lt_mem_nhds hx₀))
  obtain ⟨O, hO1, hO2, hO3⟩ := _root_.mem_nhds_iff.1 hnb
  obtain ⟨x, hx⟩ := Rat.denseRange_cast.exists_mem_open hO2 ⟨x₀, hO3⟩
  obtain ⟨hx1, hx2, hx3⟩ := hO1 hx
  -- at the rational place both are above
  have key : ∀ {δ' : ℝ}, 0 < δ' → ¬ StrictAntiOn k (Ioo ((x : ℝ) - δ') (x + δ')) := fun {δ'} hδ' h => by
    have h3 : 0 < min δ' (x₀ + δ - x) := lt_min hδ' (by linarith [hx1.2])
    have h4 := min_le_left δ' (x₀ + δ - x)
    have h5 := min_le_right δ' (x₀ + δ - x)
    have h6 := h (show (x : ℝ) ∈ Ioo ((x : ℝ) - δ') (x + δ') from ⟨by linarith, by linarith⟩)
      (show (x : ℝ) + min δ' (x₀ + δ - x) / 2 ∈ Ioo ((x : ℝ) - δ') (x + δ') from ⟨by linarith, by linarith⟩) (by linarith)
    exact absurd (hm hx1 (show (x : ℝ) + min δ' (x₀ + δ - x) / 2 ∈ Ioo (x₀ - δ) (x₀ + δ) from ⟨by linarith [hx1.1], by linarith⟩) (by linarith)) (not_lt.2 h6.le)
  obtain ⟨δ₁, hδ₁, h3⟩ := typ_at H.la H.lc H.pos H.below A T ht hkc hk (hin _ hx2) (hoff _ hx2).1.1 (hoff _ hx2).1.2
  obtain ⟨δ₂, hδ₂, h4⟩ := typ_at H'.la H'.lc H'.pos H'.below A T' ht hkc hk (hin _ hx2) (hoff _ hx2).2.1 (hoff _ hx2).2.2
  obtain ⟨l, y, G, e1, e2, e3, e4⟩ := h3.resolve_right (key hδ₁)
  obtain ⟨l', y', G', f1, f2, f3, -⟩ := h4.resolve_right (key hδ₂)
  have hmin : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  refine ⟨x, by exact_mod_cast hx3, min δ₁ δ₂, hmin, e4.mono (Ioo_subset_Ioo (by linarith [min_le_left δ₁ δ₂]) (by linarith [min_le_left δ₁ δ₂])), ?_, ?_⟩
  · exact ⟨l, y, G, e1, e2, e3.inc, e3.seen.mono hmin (min_le_left _ _), e3.pos⟩
  · exact ⟨l', y', G', f1, f2, f3.inc, f3.seen.mono hmin (min_le_right _ _), f3.pos⟩

end IGBlueprint.Lib.N53_1Fin
