import MoT.S08AB

/-!
# Piece 8a, part C: the bounded components of the half-plane minus the stopped chord

`isComp_inside`: the inside of an excursion completed by `T` is a component of `ℍ ∖ η[0, T]`.
`exists_gap`: each bounded component is of this form. It misses the later part of the chord (`N29_3.notMem_fillH`), so it is a
component for the whole chord; it touches the real line at a point off `η[0, T]`; this point is under an excursion,
because otherwise the component contains a neighbourhood in `ℍ` of a real half-line.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal

namespace MoT.S08A

open Anc8 N4_5B
open InteractingSLE.Foundations.ThetaCurve (arc arcInt)
open InteractingSLE.WangWu (jordanIn)
open LQGMetric.JordanMap (IsJordanCurve)

variable {a : Stage} {T : ℝ≥0}

theorem isCompact_track (h : Chord a) : IsCompact (a.track T) := isCompact_Icc.image h.cont

theorem jordan_loop (h : Chord a) (g : ArcGap a T) : IsJordanCurve g.loop := by
  obtain ⟨τ, hτ⟩ := h.exists_clock
  rw [← loop_eq g hτ h]
  exact isJordan (exc_of_gap g hτ h)

theorem bounded_inside (h : Chord a) (g : ArcGap a T) : IsBounded g.inside :=
  (InteractingSLE.WangWu.JordanSides (jordan_loop h g)).2.2.1

theorem frontier_inside (h : Chord a) (g : ArcGap a T) : frontier g.inside = g.loop :=
  (InteractingSLE.WangWu.JordanSides (jordan_loop h g)).2.2.2.2.2.2.2.1

theorem track_sub (h : Chord a) {τ : ℝ≥0 → ℝ} (hτ : Clock a τ) : a.track T ⊆ a.path.finiteTrace := by
  rintro _ ⟨t, -, rfl⟩
  exact (hτ.mem_trace h).2 ⟨t, rfl⟩

theorem isComp_inside (h : Chord a) (g : ArcGap a T) : IsComp (H \ a.track T) g.inside := by
  obtain ⟨τ, hτ⟩ := h.exists_clock
  obtain ⟨z, hz, he⟩ := N4_5B.isComp (exc_of_gap g hτ h)
  rw [loop_eq g hτ h] at he
  have hsub : H \ a.path.finiteTrace ⊆ H \ a.track T := sdiff_subset_sdiff_right (track_sub h hτ)
  have hzi : z ∈ jordanIn g.loop := he ▸ mem_connectedComponentIn hz
  refine ⟨z, hsub hz, Subset.antisymm (he.trans_subset (connectedComponentIn_mono z hsub)) ?_⟩
  rw [ArcGap.inside, ← InteractingSLE.WangWu.connectedComponentIn_eq_jordanIn (jordan_loop h g) hzi.1 hzi.2]
  refine connectedComponentIn_mono z fun w hw hl => ?_
  rcases hl with ⟨t, ht, rfl⟩ | ⟨x, -, rfl⟩
  · exact hw.2 ⟨t, ⟨bot_le, ht.2.trans g.2.2⟩, rfl⟩
  · exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < ((x : ℂ)).im from hw.1))

/-- The boundary of a component of `ℍ ∖ η[0, T]` has no points in `ℍ ∖ η[0, T]`. -/
theorem frontier_comp (h : Chord a) {A : Set ℂ} (hA : IsComp (H \ a.track T) A) {z : ℂ} (hz : z ∈ frontier A)
    (hH : z ∈ H) : z ∈ a.track T := by
  by_contra hn
  obtain ⟨z₀, -, rfl⟩ := hA
  have ho : IsOpen (H \ a.track T) := QuantumZipper.isOpen_H.sdiff (isCompact_track h).isClosed
  have hm : z ∈ connectedComponentIn (H \ a.track T) z := mem_connectedComponentIn ⟨hH, hn⟩
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.1 hz.1 _ (ho.connectedComponentIn.mem_nhds hm)
  have hzA : z ∈ connectedComponentIn (H \ a.track T) z₀ := by
    rw [connectedComponentIn_eq hw', ← connectedComponentIn_eq hw]; exact hm
  exact hz.2 (ho.connectedComponentIn.interior_eq.symm ▸ hzA)

/-- **A bounded component misses the later part of the chord.** -/
theorem later_free (h : Chord a) {z : ℂ} (hb : IsBounded (connectedComponentIn (H \ a.track T) z)) (t : ℝ≥0) :
    a.η t ∉ connectedComponentIn (H \ a.track T) z := by
  intro hm
  have h1 := connectedComponentIn_subset _ _ hm
  have ht : T < t := by
    by_contra! hle
    exact h1.2 ⟨t, ⟨bot_le, hle⟩, rfl⟩
  refine N29_3.notMem_fillH h.cont h.inj h.im_nonneg (N29_3.tendsto_norm_of_pole (h.shore.gen.2.2.2 h.shore.top)) ht h1.1
    ⟨h1.1, Or.inr ?_⟩
  rw [show closure (a.η '' Icc 0 T) = a.track T from (isCompact_track h).isClosed.closure_eq]
  exact connectedComponentIn_eq hm ▸ hb

/-- A component which comes close to a real half-line off `η[0, T]` is not bounded. -/
theorem not_bounded (h : Chord a) {z : ℂ} {R : Set ℂ} (hRc : IsClosed R) (hRx : Convex ℝ R) (hRb : ¬ IsBounded R)
    (hR0 : ∀ w ∈ R, w.im = 0) (hRT : Disjoint R (a.track T)) {x : ℂ} (hx : x ∈ R)
    (hw : ∀ r > 0, ∃ w ∈ ball x r, 0 < w.im ∧ w ∈ connectedComponentIn (H \ a.track T) z) :
    ¬ IsBounded (connectedComponentIn (H \ a.track T) z) := by
  intro hb
  obtain ⟨δ, hδ, hd⟩ := hRT.symm.exists_thickenings (isCompact_track h) hRc
  obtain ⟨w, hwb, hwi, hwc⟩ := hw δ hδ
  set B : Set ℂ := thickening δ R ∩ {w | 0 < w.im}
  have hBT : B ⊆ H \ a.track T := fun v hv =>
    ⟨hv.2, fun hv' => disjoint_left.1 hd (self_subset_thickening hδ _ hv') hv.1⟩
  have hBp : IsPreconnected B := ((hRx.thickening δ).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hBs := hBp.subset_connectedComponentIn ⟨mem_thickening_iff.2 ⟨x, hx, hwb⟩, hwi⟩ hBT
  rw [← connectedComponentIn_eq hwc] at hBs
  refine hRb (((hb.subset hBs).cthickening (δ := δ)).subset fun v hv => ?_)
  have hvB : v + ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ B := by
    refine ⟨mem_thickening_iff.2 ⟨v, hv, ?_⟩, ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · show 0 < (v + ((δ / 2 : ℝ) : ℂ) * Complex.I).im
      simp [hR0 v hv, hδ]
  refine mem_cthickening_of_dist_le v _ δ _ hvB ?_
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  linarith

theorem exists_gap (h : Chord a) {A : Set ℂ} (hA : IsComp (H \ a.track T) A) (hb : IsBounded A) :
    ∃ g : ArcGap a T, A = g.inside := by
  obtain ⟨τ, hτ⟩ := h.exists_clock
  have hA' := hA
  obtain ⟨z, hz, rfl⟩ := hA
  have hzA := mem_connectedComponentIn hz
  have hsub : H \ a.path.finiteTrace ⊆ H \ a.track T := sdiff_subset_sdiff_right (track_sub h hτ)
  have hfree : connectedComponentIn (H \ a.track T) z ⊆ H \ a.path.finiteTrace := fun w hw =>
    ⟨(connectedComponentIn_subset _ _ hw).1, fun hw' => by
      obtain ⟨t, rfl⟩ := (hτ.mem_trace h).1 hw'
      exact later_free h hb t hw⟩
  have heq : connectedComponentIn (H \ a.path.finiteTrace) z = connectedComponentIn (H \ a.track T) z :=
    Subset.antisymm (connectedComponentIn_mono z hsub)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn hzA hfree)
  obtain ⟨c1, c2, c3, c4, c5⟩ := h.shore.good
  obtain ⟨x, hxK, hw⟩ := N4_5D.first_contact c1 c3 c4 (hfree hzA)
  have hx0 : x ≠ 0 := fun e => hxK (by rw [e]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [c2]; simp [realPt]⟩)
  -- a real half-line off the chord gives a contradiction
  have hray : ∀ I : Set ℝ, IsClosed I → Convex ℝ I → ¬ IsBounded I → x ∈ I →
      (∀ y ∈ I, realPt y ∉ a.path.trace) → False := by
    intro I hIc hIx hIb hxI hI
    refine not_bounded (T := T) (z := z) (R := (fun y : ℝ => (y : ℂ)) '' I) h
      (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ hIc) (hIx.linear_image Complex.ofRealCLM.toLinearMap) (fun hB => hIb ?_) ?_ ?_
      ⟨x, hxI, rfl⟩ (heq ▸ hw) hb
    · exact (Complex.isometry_ofReal.antilipschitzWith.isBounded_preimage hB).subset (subset_preimage_image _ _)
    · rintro _ ⟨y, -, rfl⟩; simp
    · refine disjoint_left.2 ?_
      rintro _ ⟨y, hy, rfl⟩ hy'
      exact hI y hy (track_sub h hτ hy')
  have hneg : ∀ y : ℝ, y < 0 → realPt y ∉ a.path.trace := fun y hy =>
    h.shore.not_trace (by simpa [Side.ray, Side.sign] using hy)
  rcases lt_or_gt_of_ne hx0 with hn | hp
  · exact (hray (Iic x) isClosed_Iic (convex_Iic x) (fun hB => not_bddBelow_Iic x hB.bddBelow) self_mem_Iic
      fun y hy => hneg y (lt_of_le_of_lt hy hn)).elim
  by_cases hfar : ∃ y, x ≤ y ∧ realPt y ∈ a.path.trace
  swap
  · push Not at hfar
    exact (hray (Ici x) isClosed_Ici (convex_Ici x) (fun hB => not_bddAbove_Ici x hB.bddAbove) self_mem_Ici hfar).elim
  obtain ⟨u, v, b, c, e, -, hbc, hxσ⟩ := N4_5D.right_gap c1 c2 c3 c4 c5 hp hxK hfar
  have hJ := (N4_5D.cc_eq e hxσ hw).symm.trans heq
  obtain ⟨v₀, v₁, hg, rfl, rfl, rfl, rfl⟩ := gap_of_exc hτ h e hbc
  -- the excursion is completed by `T`
  have hvT : v₁ ≤ T := by
    by_contra! hlt
    obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt hlt hg.lt)
    have ht0 : v₀ < t := (le_max_right _ _).trans_lt ht1
    have hfr : a.η t ∈ frontier (connectedComponentIn (H \ a.track T) z) := by
      rw [← hJ, (InteractingSLE.WangWu.JordanSides (isJordan e)).2.2.2.2.2.2.2.1]
      exact (loop_eq (⟨(v₀, v₁), hg, le_rfl⟩ : ArcGap a v₁) hτ h).symm ▸ Or.inl ⟨t, ⟨ht0.le, ht2.le⟩, rfl⟩
    have hH : a.η t ∈ H := lt_of_le_of_ne (h.im_nonneg t) fun e' => hg.empty t ⟨ht0, ht2⟩ ((mem_zeros h).2 e'.symm)
    obtain ⟨s, hs, hst⟩ := frontier_comp h hA' hfr hH
    have := h.inj hst
    exact absurd ((le_max_left _ _).trans_lt ht1) (not_lt.2 (this ▸ hs.2))
  refine ⟨⟨(v₀, v₁), hg, hvT⟩, ?_⟩
  exact hJ.symm.trans (congrArg jordanIn (loop_eq (⟨(v₀, v₁), hg, hvT⟩ : ArcGap a T) hτ h))

theorem gap_le (h : Chord a) {g g' : ArcGap a T} (e : g.loop = g'.loop) : g'.1.1 ≤ g.1.1 ∧ g.1.2 ≤ g'.1.2 := by
  have key : Ioo g.1.1 g.1.2 ⊆ Icc g'.1.1 g'.1.2 := by
    intro t ht
    have hm : a.η t ∈ g'.loop := e ▸ Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    rcases hm with ⟨s, hs, hst⟩ | ⟨x, -, hx⟩
    · exact h.inj hst ▸ hs
    · exact (g.2.1.empty t ht ((mem_zeros h).2 (by rw [← show (x : ℂ) = a.η t from hx]; simp))).elim
  have h2 := closure_mono key
  rw [closure_Ioo g.2.1.lt.ne, isClosed_Icc.closure_eq] at h2
  exact ⟨(h2 (left_mem_Icc.2 g.2.1.lt.le)).1, (h2 (right_mem_Icc.2 g.2.1.lt.le)).2⟩

theorem inside_inj (h : Chord a) {g g' : ArcGap a T} (e : g.inside = g'.inside) : g = g' := by
  have hl : g.loop = g'.loop := by rw [← frontier_inside h g, e, frontier_inside h g']
  have h1 := gap_le h hl
  have h2 := gap_le h hl.symm
  exact Subtype.ext (Prod.ext (le_antisymm h2.1 h1.1) (le_antisymm h1.2 h2.2))

end MoT.S08A
