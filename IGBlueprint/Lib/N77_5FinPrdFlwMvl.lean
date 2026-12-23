import IGBlueprint.Lib.N77_5FinPrdFlwSht
import IGBlueprint.Lib.N77_5FinPrdFlwMov

/-!
# 77.5, the law given the first path: a pocket lens moves from one first path to another

`move_lens`: the lifts `a`, `a'` are the same line between `u₀` and `u₁` (on another clock), and `a'` meets its next sheet there only
at places of the same piece. A lens of `a` with both walls on this piece, and whose projection is a component also for `a'`, is a lens
of `a'`, with the same chart, and its walls are at the corresponding places.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N77_5Second (Span between_span triple_of arc_mid mem_closure_packed line_translate openTrace_closure)

local notation "𝕀" => unitInterval

variable {a b a' b' : Passage} {A D X Y X' Y' : Curve} {l l' : Lens} {s t s' t' p q u₀ u₁ v₀ v₁ : ℝ} {κ : ℝ → ℝ}

theorem Same.symm (S : Same a a' κ u₀ u₁ v₀ v₁) : ∃ κ', Same a' a κ' v₀ v₁ u₀ u₁ := by
  have hsj : ∀ v ∈ Icc v₀ v₁, ∃ u ∈ Icc u₀ u₁, κ u = v := fun v hv => S.surj hv
  choose! g hg1 hg2 using hsj
  have inv : ∀ u ∈ Icc u₀ u₁, g (κ u) = u := fun u hu => S.mono.injOn (hg1 _ (S.maps hu)) hu (hg2 _ (S.maps hu))
  by_cases h : u₀ ≤ u₁
  · refine ⟨g, fun x hx y hy hxy => ?_, hg1, fun u hu => ⟨κ u, S.maps hu, inv u hu⟩, ?_, ?_, fun v hv => ?_⟩
    · by_contra hn
      have := S.mono.monotoneOn (hg1 y hy) (hg1 x hx) (not_lt.1 hn)
      rw [hg2 x hx, hg2 y hy] at this
      exact not_lt.2 this hxy
    · rw [← S.first]; exact inv _ ⟨le_rfl, h⟩
    · rw [← S.last]; exact inv _ ⟨h, le_rfl⟩
    · have := S.arc _ (hg1 v hv)
      rw [hg2 v hv] at this
      exact this.symm
  · have h' : ∀ v, v ∉ Icc v₀ v₁ := fun v hv => h ((hg1 v hv).1.trans (hg1 v hv).2)
    exact ⟨fun v => if v = v₀ then u₀ else u₁, fun x hx => absurd hx (h' x), fun x hx => absurd hx (h' x),
      fun u hu => absurd (hu.1.trans hu.2) h, by simp, by
        have hne : v₁ ≠ v₀ := fun e => h' v₀ ⟨le_rfl, e.ge⟩
        simp [hne], fun x hx => absurd hx (h' x)⟩

/-- The image of the open wall under the clock. -/
theorem Same.open_image (S : Same a a' κ u₀ u₁ v₀ v₁) (hs : s ∈ Icc u₀ u₁) (ht : t ∈ Icc u₀ u₁) : κ '' Ioo s t = Ioo (κ s) (κ t) := by
  have hI : ∀ r ∈ Ioo s t, r ∈ Icc u₀ u₁ := fun r hr => ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨S.mono hs (hI r hr) hr.1, S.mono (hI r hr) ht hr.2⟩
  · obtain ⟨r, hr, rfl⟩ := S.surj ⟨(S.maps hs).1.trans hv.1.le, hv.2.le.trans (S.maps ht).2⟩
    exact ⟨r, ⟨(S.mono.lt_iff_lt hs hr).1 hv.1, (S.mono.lt_iff_lt hr ht).1 hv.2⟩, rfl⟩

/-- The second open wall of a lens does not meet the other line. -/
theorem no_inside' (h : orderedLifts a b (X, Y)) (hl : l.incident a (a.translate 1)) (w : Walls a l s t s' t') {x u : ℝ} (hx : x ∈ Ioo s' t')
    (hu : u ∈ 𝕀) : lineArc a.pos u ≠ lineArc (a.translate 1).pos x := by
  intro e
  have ha := h.1.1
  have hc := line_translate ha 1
  have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨w.two.s0.1.trans_lt hx.1, hx.2.trans_le w.two.t1.2⟩
  have hcl : pt (lineArc (a.translate 1).pos x) ∈ closure l.room := by
    have h1 : ((a.translate 1).packedLine.between l.entry l.exit).openTrace ⊆ closure l.room := by
      rw [hl.2.2.2.2.2]; exact openTrace_closure hl.1 _
    refine h1 ?_
    rw [(between_span hc w.two).2]
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have huI : u ∈ Ioo (0:ℝ) 1 := mem_Ioo_of_Diam hu (e.symm ▸ lineArc_mem hxI)
  rw [lineArc_mid hxI, lineArc_mid huI] at e
  rw [arc_mid hxI] at hcl
  have h1 := N34_4.pinch_is_end l a _ ha hc hl (triple_of h).2.1 ((a.translate 1).pos (lt x)) (mem_closure_packed.1 hcl)
    ⟨lt u, pk_injective e⟩ ⟨_, rfl⟩
  rw [← arc_mid hxI] at h1
  rcases h1 with h1 | h1
  · rw [w.two.entry] at h1; exact hx.1.ne' (N77_5Second.arc_inj hc (Ioo_subset_Icc_self hxI) w.two.s0 h1)
  · rw [w.two.exit] at h1; exact hx.2.ne (N77_5Second.arc_inj hc (Ioo_subset_Icc_self hxI) w.two.t1 h1)

/-- A wall point lies in the closure of the lens. -/
theorem wall_closure {c : Passage} (hc : c.line) (hv : l.valid) (S : Span l c s t) {e : Side}
    (hb : (c.packedLine.between l.entry l.exit).openTrace = bank l.chart e) {x : ℝ} (hx : x ∈ Ioo s t) : c.pos (lt x) ∈ closure (points l.dom) := by
  have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨S.s0.1.trans_lt hx.1, hx.2.trans_le S.t1.2⟩
  refine mem_closure_packed.1 ?_
  have h1 : (c.packedLine.between l.entry l.exit).openTrace ⊆ closure l.room := by rw [hb]; exact openTrace_closure hv _
  rw [← arc_mid hxI]
  refine h1 ?_
  rw [(between_span hc S).2]
  exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

/-- **A lens on the common piece is a lens of both lines.** -/
theorem move_lens (h : orderedLifts a b (X, Y)) (h' : orderedLifts a' b' (X', Y')) (S : Same a a' κ u₀ u₁ v₀ v₁)
    (h0 : 0 ≤ u₀) (h1 : u₁ ≤ 1) (k0 : 0 ≤ v₀) (k1 : v₁ ≤ 1)
    (side : ∀ x ∈ 𝕀, ∀ y ∈ 𝕀, lineArc a'.pos x = lineArc (a'.translate 1).pos y → (x ∈ Icc v₀ v₁ ↔ y ∈ Icc v₀ v₁))
    (hl : l.incident a (a.translate 1)) (w : Walls a l s t s' t') (hs : s ∈ Icc u₀ u₁) (ht : t ∈ Icc u₀ u₁) (hs' : s' ∈ Icc u₀ u₁)
    (ht' : t' ∈ Icc u₀ u₁) (hp : IsComp (Slit a'.pos) l.physical) :
    l.incident a' (a'.translate 1) ∧ Walls a' l (κ s) (κ t) (κ s') (κ t') := by
  have ha' := h'.1.1
  have hc' := line_translate ha' 1
  have nx := fun {u : ℝ} (hu : u ∈ Icc u₀ u₁) => S.next h0 h1 k0 k1 hu
  have mI : ∀ u ∈ Icc u₀ u₁, κ u ∈ 𝕀 := fun u hu => ⟨k0.trans (S.maps hu).1, (S.maps hu).2.trans k1⟩
  have w' : Walls a' l (κ s) (κ t) (κ s') (κ t') :=
    ⟨⟨mI s hs, mI t ht, S.mono hs ht w.one.lt, by rw [S.arc s hs]; exact w.one.entry, by rw [S.arc t ht]; exact w.one.exit⟩,
      ⟨mI s' hs', mI t' ht', S.mono hs' ht' w.two.lt, by rw [nx hs']; exact w.two.entry, by rw [nx ht']; exact w.two.exit⟩⟩
  have o1 : (a'.packedLine.between l.entry l.exit).openTrace = bank l.chart .right := by
    have e : lineArc a'.pos '' Ioo (κ s) (κ t) = lineArc a.pos '' Ioo s t := by
      rw [← S.open_image hs ht, image_image]
      exact image_congr fun r hr => S.arc r ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩
    rw [← hl.2.2.2.2.1, (between_span h.1.1 w.one).2, (between_span ha' w'.one).2, e]
  have o2 : ((a'.translate 1).packedLine.between l.entry l.exit).openTrace = bank l.chart .left := by
    have e : lineArc (a'.translate 1).pos '' Ioo (κ s') (κ t') = lineArc (a.translate 1).pos '' Ioo s' t' := by
      rw [← S.open_image hs' ht', image_image]
      exact image_congr fun r hr => nx ⟨hs'.1.trans hr.1.le, hr.2.le.trans ht'.2⟩
    rw [← hl.2.2.2.2.2, (between_span (line_translate h.1.1 1) w.two).2, (between_span hc' w'.two).2, e]
  refine ⟨⟨hl.1, ?_, ?_, ?_, o1, o2⟩, w'⟩
  rotate_left
  · rw [w'.one.entry, w'.one.exit]; exact (precedes_iff (pl' ha') w'.one.s0 w'.one.t1).2 w'.one.lt.le
  · rw [w'.two.entry, w'.two.exit]; exact (precedes_iff (pl' hc') w'.two.s0 w'.two.t1).2 w'.two.lt.le
  -- the component
  have pa := N77_5Tips.properLine_of_line ha'
  have pc := N77_5Tips.properLine_of_line hc'
  set U := points l.dom with hU
  have hUo : IsOpen U := l.dom.isOpen
  have hUc : IsPreconnected U := by obtain ⟨z, -, e⟩ := hl.2.1; rw [hU, e]; exact isPreconnected_connectedComponentIn
  have hslit : l.physical ⊆ Slit a'.pos := by obtain ⟨z, -, e⟩ := hp; rw [e]; exact connectedComponentIn_subset _ _
  have hU1 : ∀ y ∈ U, y ∉ range a'.pos := fun y hy ⟨r, hr⟩ => hslit ⟨y, hy, rfl⟩ (mem_insert_of_mem _ ⟨_, ⟨r, rfl⟩, by rw [hr]⟩)
  have hU2 : ∀ y ∈ U, y ∉ range (a'.translate 1).pos := fun y hy ⟨r, hr⟩ =>
    hslit ⟨y, hy, rfl⟩ (mem_insert_of_mem _ ⟨_, ⟨r, rfl⟩, by rw [← hr]; exact (N77_5Tips.exp_deck 1 _).symm⟩)
  have low : a'.lower b' ∧ b'.lower (a'.translate 1) := by
    have := N77_5Tips.ordered_of h' 0
    rwa [N77_5Tips.translate_zero, N77_5Tips.translate_zero, zero_add] at this
  obtain ⟨P, hP, hP1, hP2⟩ : ∃ P ∈ closure U, P ∈ range a'.pos ∧ P ∉ range (a'.translate 1).pos := by
    obtain ⟨r, hr⟩ := exists_between w'.one.lt
    have hrI : r ∈ Ioo (0:ℝ) 1 := ⟨w'.one.s0.1.trans_lt hr.1, hr.2.trans_le w'.one.t1.2⟩
    refine ⟨a'.pos (lt r), wall_closure ha' hl.1 w'.one o1 hr, ⟨_, rfl⟩, ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, rfl⟩ := N29_5Fin.exists_lt x
    have e : lineArc a'.pos r = lineArc (a'.translate 1).pos y := by rw [lineArc_mid hrI, lineArc_mid hy, hx]
    have hrV : r ∈ Icc v₀ v₁ := ⟨(S.maps hs).1.trans hr.1.le, hr.2.le.trans (S.maps ht).2⟩
    obtain ⟨y', hy', ey⟩ := S.surj ((side r (Ioo_subset_Icc_self hrI) y (Ioo_subset_Icc_self hy) e).1 hrV)
    replace hr : r ∈ Ioo (κ s) (κ t) := hr
    rw [← S.open_image hs ht] at hr
    obtain ⟨r', hr', er⟩ := hr
    refine no_inside h hl w hr' (u := y') ⟨h0.trans hy'.1, hy'.2.trans h1⟩ ?_
    rw [← S.arc r' ⟨hs.1.trans hr'.1.le, hr'.2.le.trans ht.2⟩, ← nx hy', er, ey, e]
  obtain ⟨Q, hQ, hQ1, hQ2⟩ : ∃ Q ∈ closure U, Q ∈ range (a'.translate 1).pos ∧ Q ∉ range a'.pos := by
    obtain ⟨r, hr⟩ := exists_between w'.two.lt
    have hrI : r ∈ Ioo (0:ℝ) 1 := ⟨w'.two.s0.1.trans_lt hr.1, hr.2.trans_le w'.two.t1.2⟩
    refine ⟨(a'.translate 1).pos (lt r), wall_closure hc' hl.1 w'.two o2 hr, ⟨_, rfl⟩, ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, rfl⟩ := N29_5Fin.exists_lt x
    have e : lineArc a'.pos y = lineArc (a'.translate 1).pos r := by rw [lineArc_mid hrI, lineArc_mid hy, hx]
    have hrV : r ∈ Icc v₀ v₁ := ⟨(S.maps hs').1.trans hr.1.le, hr.2.le.trans (S.maps ht').2⟩
    obtain ⟨y', hy', ey⟩ := S.surj ((side y (Ioo_subset_Icc_self hy) r (Ioo_subset_Icc_self hrI) e).2 hrV)
    replace hr : r ∈ Ioo (κ s') (κ t') := hr
    rw [← S.open_image hs' ht'] at hr
    obtain ⟨r', hr', er⟩ := hr
    refine no_inside' h hl w hr' (u := y') ⟨h0.trans hy'.1, hy'.2.trans h1⟩ ?_
    rw [← S.arc y' hy', ← nx ⟨hs'.1.trans hr'.1.le, hr'.2.le.trans ht'.2⟩, er, ey, e]
  have g1 : U ⊆ a'.above := by
    obtain ⟨o, o', dj, cov, -⟩ := N77_5Tips.sides pa
    have hm : Q ∈ a'.above := N77_5Tips.mem_above_of_closure pa (closure_mono low.1.2.1 (low.2.2.2.2 hQ1)) hQ2
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hQ _ o hm
    exact hUc.subset_left_of_subset_union o o' dj (fun z hz => cov ▸ hU1 z hz) ⟨y, hy', hy⟩
  have g2 : U ⊆ (a'.translate 1).below := by
    obtain ⟨o, o', dj, cov, -⟩ := N77_5Tips.sides pc
    have hm : P ∈ (a'.translate 1).below := N77_5Tips.mem_below_of_closure pc (closure_mono low.2.1 (low.1.2.2.1 hP1)) hP2
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hP _ o' hm
    exact hUc.subset_left_of_subset_union o' o dj.symm (fun z hz => by rw [union_comm]; exact cov ▸ hU2 z hz) ⟨y, hy', hy⟩
  have bij : BijOn Complex.exp (a'.gapRegion (a'.translate 1)) a'.slitRegion := (triple_of h').2.2.2.2.2.1
  obtain ⟨z₀, hz₀, hV⟩ := hp
  have hz1 : z₀ ∈ l.physical := hV ▸ mem_connectedComponentIn hz₀
  obtain ⟨z, hz, rfl⟩ := hz1
  have hzg : z ∈ a'.gapRegion (a'.translate 1) := ⟨g1 hz, g2 hz⟩
  refine ⟨z, hzg, Subset.antisymm (hUc.subset_connectedComponentIn hz fun y hy => ⟨g1 hy, g2 hy⟩) fun y hy => ?_⟩
  have hyg := connectedComponentIn_subset _ _ hy
  have k : Complex.exp '' connectedComponentIn (a'.gapRegion (a'.translate 1)) z ⊆ l.physical := by
    rw [hV]
    exact (isPreconnected_connectedComponentIn.image _ Complex.continuous_exp.continuousOn).subset_connectedComponentIn
      ⟨z, mem_connectedComponentIn hzg, rfl⟩ ((image_mono (connectedComponentIn_subset _ _)).trans (image_subset_iff.2 bij.mapsTo))
  obtain ⟨y', hy', e⟩ := k ⟨y, hy, rfl⟩
  exact bij.injOn ⟨g1 hy', g2 hy'⟩ hyg e ▸ hy'

end IGBlueprint.Lib.N77_5FinPrd.Flw
