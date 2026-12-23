import IGBlueprint.Lib.N77_5FinFstLenStb
import IGBlueprint.Lib.N77_5FinFstLenChd

/-!
# Node 77.5: `LensStep`

`F` are the large lenses which end after the first tip and begin before the second one (times of the lift of `X`). In the other lenses `X'` and `X`
have the same chord (`outside`) or the lens is small. In a lens of `F` the chords have the same head up to the first tip and the same tail from the
second tip on (`head_chord`, `tail_chord`), and between the tips the chord is off the stubs (`off_stubs`).
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N77_5FinFst.Len

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_1Fin
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N77_5Second (Span gap pl)

local notation "I" => unitInterval

variable {Y : Curve} {ι : Type} {L : ι → Lens} {X X' : Curve} {b b' : Passage} {w : Data} {T U T' U' : ℝ} {θ₁ θ₂ : ℝ → ℝ}

/-- A vertex or a point of the common part has the corresponding time on the other line. -/
theorem time_eq (hb' : b'.line) {p q p' q' : ℝ} {θ : ℝ → ℝ} (h : Same b b' p q p' q' θ) (hm : MapsTo θ (Icc p q) I) {y y' : ℝ}
    (hy : y ∈ Icc p q) (hy' : y' ∈ I) (e : pt (lineArc b.pos y) = pt (lineArc b'.pos y')) : θ y = y' :=
  N77_5Second.arc_inj hb' (hm hy) hy' (by rw [h.run y hy, e])

section Two

variable (h : Lift Y L X b) (h' : Lift Y L X' b') (A : Agree (heldLift Y) b b' w T U T' U' θ₁ θ₂) {i : ι} {s t s' t' : ℝ}
  (S : Span (L i) b s t) (S' : Span (L i) b' s' t')
include h h' A S S'

/-- In a lens before the first tip or after the second one the chords are equal. -/
theorem outside (ho : t ≤ T ∨ U ≤ s) : ch Y (L i) X' = ch Y (L i) X := by
  have hb := h.ord.triple.hb
  have hb' := h'.ord.triple.hb
  rw [ch_eq h, ch_eq h', btw_eq hb S, btw_eq hb' S']
  congr 1
  have key : ∀ {p q p' q' : ℝ} {θ : ℝ → ℝ}, Same b b' p q p' q' θ → MapsTo θ (Icc p q) I → s ∈ Icc p q → t ∈ Icc p q → arc b' s' t' = arc b s t := by
    intro p q p' q' θ H hm hs ht
    rw [H.arc_eq hb' hm hs ht S.lt.le, time_eq hb' H hm hs S'.s0 (S.entry.symm.trans S'.entry), time_eq hb' H hm ht S'.t1 (S.exit.symm.trans S'.exit)]
  rcases ho with ho | ho
  · exact key A.head A.mθ₁ ⟨S.s0.1, S.lt.le.trans ho⟩ ⟨S.t1.1, ho⟩
  · exact key A.tail A.mθ₂ ⟨ho, S.s0.2⟩ ⟨ho.trans S.lt.le, S.t1.2⟩

variable (hL : Fam Y L) {χ χ' : ℝ → ℝ} (H : ChT (ch Y (L i) X) (L i) b s t χ) (H' : ChT (ch Y (L i) X') (L i) b' s' t' χ')
include hL H H'

theorem head_chord (hT : T < t) : sameHead (ch Y (L i) X) (ch Y (L i) X') (χ (max T s)) := by
  have hb' := h'.ord.triple.hb
  rcases le_or_gt T s with hs | hs
  · exact Or.inl (by rw [max_eq_right hs, H.lo])
  rw [max_eq_left hs.le]
  have mT : T ∈ Icc s t := ⟨hs.le, hT.le⟩
  have hTI : T ∈ Ioo (0 : ℝ) 1 := ⟨A.T0, A.TU.trans A.U1⟩
  have eT : pt (lineArc b'.pos T') = pt (lineArc b.pos T) := by rw [← A.head.run T ⟨A.T0.le, le_rfl⟩, A.head.hi]
  have mT' : T' ∈ Icc s' t' := N77_5Second.mem_span hb' S' (h'.ord.crosses i) (Ioo_subset_Icc_self A.mT')
    (by rw [eT]; exact N77_5Second.span_room h.ord.triple.hb S (h.ord.crosses i) mT)
  have hlo := H.mono ⟨le_rfl, S.lt.le⟩ mT hs
  have hhi := H.mono mT ⟨S.lt.le, le_rfl⟩ hT
  rw [H.lo] at hlo
  rw [H.hi] at hhi
  refine Or.inr ⟨⟨hlo, hhi⟩, ?_, χ' T', H'.mem _ mT', ?_⟩
  · rw [H.run T mT]
    exact cht_half hL h S mT hTI A.gT
  · have e1 := H.part s ⟨le_rfl, S.lt.le⟩ T mT hs.le
    have e2 := H'.part s' ⟨le_rfl, S'.lt.le⟩ T' mT' mT'.1
    rw [H.lo] at e1
    rw [H'.lo] at e2
    have ms : s ∈ Icc 0 T := ⟨S.s0.1, hs.le⟩
    rw [e1, e2, A.head.arc_eq hb' A.mθ₁ ms ⟨A.T0.le, le_rfl⟩ hs.le, A.head.hi,
      time_eq hb' A.head A.mθ₁ ms S'.s0 (S.entry.symm.trans S'.entry)]

theorem tail_chord (hU : s < U) : sameTail (ch Y (L i) X) (ch Y (L i) X') (χ (min U t)) := by
  have hb' := h'.ord.triple.hb
  rcases le_or_gt t U with hs | hs
  · exact Or.inl (by rw [min_eq_right hs, H.hi])
  rw [min_eq_left hs.le]
  have mU : U ∈ Icc s t := ⟨hU.le, hs.le⟩
  have hUI : U ∈ Ioo (0 : ℝ) 1 := ⟨A.T0.trans A.TU, A.U1⟩
  have eU : pt (lineArc b'.pos U') = pt (lineArc b.pos U) := by rw [← A.tail.run U ⟨le_rfl, A.U1.le⟩, A.tail.lo]
  have mU' : U' ∈ Icc s' t' := N77_5Second.mem_span hb' S' (h'.ord.crosses i) (Ioo_subset_Icc_self A.mU')
    (by rw [eU]; exact N77_5Second.span_room h.ord.triple.hb S (h.ord.crosses i) mU)
  have hlo := H.mono ⟨le_rfl, S.lt.le⟩ mU hU
  have hhi := H.mono mU ⟨S.lt.le, le_rfl⟩ hs
  rw [H.lo] at hlo
  rw [H.hi] at hhi
  refine Or.inr ⟨⟨hlo, hhi⟩, ?_, χ' U', H'.mem _ mU', ?_⟩
  · rw [H.run U mU]
    exact cht_half hL h S mU hUI A.gU
  · have e1 := H.part U mU t ⟨S.lt.le, le_rfl⟩ hs.le
    have e2 := H'.part U' mU' t' ⟨S'.lt.le, le_rfl⟩ mU'.2
    rw [H.hi] at e1
    rw [H'.hi] at e2
    have mt : t ∈ Icc U 1 := ⟨hs.le, S.t1.2⟩
    rw [e1, e2, A.tail.arc_eq hb' A.mθ₂ ⟨le_rfl, A.U1.le⟩ mt hs.le, A.tail.lo,
      time_eq hb' A.tail A.mθ₂ mt S'.t1 (S.exit.symm.trans S'.exit)]

omit h' S' H' in
/-- Between the tips the interior points of the chord are not on the stubs. -/
theorem off_stubs (hbij : BijOn Complex.exp ((heldLift Y).gapRegion ((heldLift Y).translate 1)) (heldLift Y).slitRegion)
    (hT : T < t) (hU : s < U) {σ ρ : ℝ} (hσ : χ (max T s) < σ) (_hσρ : σ ≤ ρ) (hρ : ρ < χ (min U t)) :
    offStubs (L i) w (ch Y (L i) X) σ ρ := by
  have Tr := h.ord.triple
  have hv := (hL.inc i).1.1
  have m1 : max T s ∈ Icc s t := ⟨le_max_right _ _, max_le hT.le S.lt.le⟩
  have m2 : min U t ∈ Icc s t := ⟨le_min hU.le S.lt.le, min_le_right _ _⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨_, ⟨⟨r, hr, rfl⟩, hh⟩, rfl⟩ hstub
  obtain ⟨τ, hτ, rfl⟩ := H.surj r ⟨(H.mem _ m1).1.trans (hσ.le.trans hr.1), hr.2.trans (hρ.le.trans (H.mem _ m2).2)⟩
  have h1 : T < τ := (le_max_left _ _).trans_lt ((H.mono.lt_iff_lt m1 hτ).1 (hσ.trans_le hr.1))
  have h2 : τ < U := ((H.mono.lt_iff_lt hτ m2).1 (hr.2.trans_lt hρ)).trans_le (min_le_left _ _)
  rw [H.run τ hτ] at hh
  obtain ⟨h0, hg⟩ := cht_gap hL h S hτ hh
  have hcl := N77_5Second.span_room Tr.hb S (h.ord.crosses i) hτ
  have hstub' : ex b τ ∈ w.1.trace ∪ (outS w).trace := by
    have := hstub
    simp only [H.run τ hτ, (inv_spec hv hcl).2] at this
    exact this
  -- a time on the curve over the same point is the same time
  have key : ∀ y ∈ I, ex b y = ex b τ → y = τ := by
    intro y hy e
    obtain ⟨y0, ey⟩ := inner hy (Complex.exp_ne_zero _) (e.trans (ex_mid h0))
    have hslit := hbij.mapsTo (show b.pos (N29_5Fin.lt τ) ∈ (heldLift Y).gapRegion _ from hg)
    have hoff : ∀ x : ℝ, Complex.exp ((heldLift Y).pos x) ≠ Complex.exp (b.pos (N29_5Fin.lt τ)) := fun x hx =>
      hslit (Or.inr ⟨_, ⟨x, rfl⟩, hx⟩)
    have hgy : b.pos (N29_5Fin.lt y) ∈ gap (heldLift Y) ((heldLift Y).translate 1) := by
      refine N77_5Second.mem_gap Tr ?_
      rintro (⟨x, hx⟩ | ⟨x, hx⟩)
      · exact hoff x (by rw [hx, ey])
      · refine hoff x ?_
        rw [← ey, ← hx]
        exact (N77_5Tips.exp_deck 1 _).symm
    have e3 := hbij.injOn hgy hg ey
    exact N77_5Second.arc_inj Tr.hb hy (Ioo_subset_Icc_self h0) (by rw [N77_5Second.arc_mid y0, N77_5Second.arc_mid h0, e3])
  rcases hstub' with h3 | h3
  · obtain ⟨y, hy, e⟩ := A.tr₁ h3
    have := key y ⟨hy.1, hy.2.trans (A.TU.trans A.U1).le⟩ e
    linarith [hy.2]
  · obtain ⟨y, hy, e⟩ := A.tr₂ h3
    have := key y ⟨(A.T0.trans A.TU).le.trans hy.1, hy.2⟩ e
    linarith [hy.1]

end Two

end Len

open Len

/-- **The chords of a curve which keeps the stubs.** -/
theorem lensStep : LensStep := by
  intro Y ι _ L hL X X' s t hn hs hk ε hε
  obtain ⟨T, U, T', U', θ₁, θ₂, A⟩ := stubs_agree hn hs hk
  have h := lift_of hL hn.ord
  have h' := lift_of hL hk.2.2.2.2
  have hbij := (N77_5Second.triple_of (ord_lifts hn.ord)).2.2.2.2.2.1
  obtain ⟨F, η, hη, hF⟩ := lenses_close hL hk.2.2.2.2 hε
  choose σ τ S using fun i => N77_5Second.exists_span (hL.inc i).1.1 h.ord.triple.hb (h.ord.crosses i).1
  choose σ' τ' S' using fun i => N77_5Second.exists_span (hL.inc i).1.1 h'.ord.triple.hb (h'.ord.crosses i).1
  choose χ H using fun i => exists_cht hL h (S i)
  choose χ' H' using fun i => exists_cht hL h' (S' i)
  refine ⟨F.filter fun i => T < τ i ∧ σ i < U, η, fun i => χ i (max T (σ i)), fun i => χ i (min U (τ i)), hη, fun i hi => ?_, fun X₁ h₁ e₁ e₂ => ?_⟩
  · obtain ⟨-, hT, hU⟩ := Finset.mem_filter.1 hi
    refine ⟨cht_chord hL h (S i) (H i), cht_chord hL h' (S' i) (H' i), cht_free hL h (S i) (H i), ?_,
      head_chord h h' A (S i) (S' i) hL (H i) (H' i) hT, tail_chord h h' A (S i) (S' i) hL (H i) (H' i) hU,
      fun a c ha hac hc => off_stubs h A (S i) hL (H i) hbij hT hU ha hac hc⟩
    exact (H i).mono ⟨le_max_right _ _, max_le hT.le (S i).lt.le⟩ ⟨le_min hU.le (S i).lt.le, min_le_right _ _⟩
      (max_lt (lt_min A.TU hT) (lt_min hU (S i).lt))
  · refine hF X₁ h₁ fun i hi => ?_
    by_cases hi' : T < τ i ∧ σ i < U
    · exact Or.inr (e₂ i (Finset.mem_filter.2 ⟨hi, hi'⟩))
    · refine Or.inl ((e₁ i fun hm => hi' (Finset.mem_filter.1 hm).2).trans (outside h h' A (S i) (S' i) ?_).symm)
      rcases not_and_or.1 hi' with h3 | h3
      · exact Or.inl (not_lt.1 h3)
      · exact Or.inr (not_lt.1 h3)

end IGBlueprint.Lib.N77_5FinFst
