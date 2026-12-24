import IGBlueprint.Lib.N11_4TrimChoiceSel
import IGBlueprint.Lib.N11_4ArcMiss
import IGBlueprint.Lib.N67_1FinImg

/-! # Node 11.4: a flank is determined, deep in the window, by its near arc

The record of a chord keeps of each flank the near arc: the flank from the end up to its first arrival at the level
`20 L` below the height.  Here: whatever of the flank is less than `6 L` below the offset of its label lies on the
near arc, so two flanks with the same near arc have the same initial arcs up to such points, and the same cut point
at the gate. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real unitInterval

noncomputable section

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib

namespace Choice

/-! ### Arcs of a simple curve -/

theorem run_cont' (c : Curve) : ContinuousOn c.run (Icc 0 1) := N1_2.continuousOn_run c

/-- A connected part of a simple curve which holds two of its points holds the arc between them. -/
theorem sub_min {c : Curve} (hc : c.Simple) {C : Set Sph} (hC : IsPreconnected C) (hsub : C ⊆ c.trace) {s t : ℝ}
    (hs : s ∈ unitInterval) (ht : t ∈ unitInterval) (h1 : c.run s ∈ C) (h2 : c.run t ∈ C) :
    c.run '' uIcc s t ⊆ C := by
  have key : ∀ m M : ℝ, m ∈ unitInterval → M ∈ unitInterval → c.run m ∈ C → c.run M ∈ C →
      ∀ u ∈ Icc m M, c.run u ∈ C := by
    intro m M hm hM h1 h2 u hu
    by_contra hno
    have hu01 : u ∈ unitInterval := ⟨hm.1.trans hu.1, hu.2.trans hM.2⟩
    set A := c.run '' Icc 0 u with hA
    set B := c.run '' Icc u 1 with hB
    have cA : IsClosed A := (isCompact_Icc.image_of_continuousOn
      ((run_cont' c).mono (Icc_subset_Icc le_rfl hu01.2))).isClosed
    have cB : IsClosed B := (isCompact_Icc.image_of_continuousOn
      ((run_cont' c).mono (Icc_subset_Icc hu01.1 le_rfl))).isClosed
    have cover : C ⊆ A ∪ B := by
      intro q hq
      obtain ⟨w, hw, rfl⟩ := hsub hq
      rcases le_total w u with k | k
      · exact Or.inl ⟨w, ⟨hw.1, k⟩, rfl⟩
      · exact Or.inr ⟨w, ⟨k, hw.2⟩, rfl⟩
    obtain ⟨q, hqC, ⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩ := isPreconnected_closed_iff.1 hC A B cA cB cover
      ⟨_, h1, m, ⟨hm.1, hu.1⟩, rfl⟩ ⟨_, h2, M, ⟨hu.2, hM.2⟩, rfl⟩
    have ha01 : a ∈ unitInterval := ⟨ha.1, ha.2.trans hu01.2⟩
    have hb01 : b ∈ unitInterval := ⟨hu01.1.trans hb.1, hb.2⟩
    have hab : a = b := hc ha01 hb01 (ea.trans eb.symm)
    have hau : a = u := le_antisymm ha.2 (hab ▸ hb.1)
    exact hno (hau ▸ ea.symm ▸ hqC)
  rintro _ ⟨u, hu, rfl⟩
  rcases le_total s t with k | k
  · rw [uIcc_of_le k] at hu
    exact key s t hs ht h1 h2 u hu
  · rw [uIcc_of_ge k] at hu
    exact key t s ht hs h2 h1 u hu

theorem isPreconnected_arc (c : Curve) {s t : ℝ} (hs : s ∈ unitInterval) (ht : t ∈ unitInterval) :
    IsPreconnected (c.run '' uIcc s t) :=
  isPreconnected_uIcc.image _ ((run_cont' c).mono (uIcc_subset_Icc hs ht))

/-- Two simple curves run through common arcs in the same order. -/
theorem ord {c d : Curve} (hc : c.Simple) (hd : d.Simple) {g : Sph → Sph} (hg : Continuous g)
    (hgi : Function.Injective g) (hsub : g '' d.trace ⊆ c.trace) {r0 u v u' v' : ℝ} (hr0 : r0 ∈ unitInterval)
    (h0 : g d.start = c.run r0) (hu : u ∈ unitInterval) (hv : v ∈ unitInterval) (hu' : u' ∈ unitInterval)
    (hv' : v' ∈ unitInterval) (hr0u : r0 ≤ u) (huv : u ≤ v) (eu : g (d.run u') = c.run u) (ev : g (d.run v') = c.run v) :
    u' ≤ v' := by
  set C := g '' (d.run '' uIcc 0 v') with hC
  have pC : IsPreconnected C := (isPreconnected_arc d unitInterval.zero_mem hv').image _ hg.continuousOn
  have sC : C ⊆ c.trace := Subset.trans (image_mono (image_mono (uIcc_subset_Icc unitInterval.zero_mem hv'))) hsub
  have m0 : c.run r0 ∈ C := ⟨d.run 0, ⟨0, left_mem_uIcc, rfl⟩, h0⟩
  have mv : c.run v ∈ C := ⟨d.run v', ⟨v', right_mem_uIcc, rfl⟩, ev⟩
  obtain ⟨q, ⟨w, hw, rfl⟩, e⟩ := sub_min hc pC sC hr0 hv m0 mv
    ⟨u, by rw [uIcc_of_le (hr0u.trans huv)]; exact ⟨hr0u, huv⟩, rfl⟩
  rw [uIcc_of_le hv'.1] at hw
  have hw01 : w ∈ unitInterval := ⟨hw.1, hw.2.trans hv'.2⟩
  have : w = u' := hd hw01 hu' (hgi (e.trans eu.symm))
  exact this ▸ hw.2

/-! ### Depth towards an end -/

theorem near_coe (e : End) (d : ℝ) {w : ℂ} (hw : w ≠ 0) : ((w : Sph)) ∈ e.near d ↔ d < e.sign * Real.log ‖w‖ := by
  have low_iff : ∀ u : ℂ, u ≠ 0 → ∀ h : ℝ, low h (pt u) ↔ Real.log ‖u‖ < h := by
    intro u hu h
    constructor
    · rintro (k | ⟨-, k⟩)
      · exact absurd (OnePoint.coe_injective k) hu
      · exact k
    · exact fun k => Or.inr ⟨pt_ne_pole u, k⟩
  cases e
  · have t : End.turn .bottom (pt w) = pt w := by
      unfold End.turn
      rw [if_pos rfl]
      rfl
    show low (-d) (End.turn .bottom (pt w)) ↔ d < (-1) * Real.log ‖w‖
    rw [t, low_iff w hw]
    constructor <;> intro k <;> linarith
  · have t : End.turn .top (pt w) = pt (-w⁻¹) := by
      unfold End.turn
      rw [if_neg (by decide)]
      rw [N17_2Raw.exchange_pt hw]
      congr 1
      push_cast
      ring
    show low (-d) (End.turn .top (pt w)) ↔ d < 1 * Real.log ‖w‖
    rw [t, low_iff _ (neg_ne_zero.2 (inv_ne_zero hw)), norm_neg, norm_inv, Real.log_inv]
    constructor <;> intro k <;> linarith

theorem exchange_zero' : exchange (pt 0) = pole := by
  simp [exchange, invert, dilation, atInfinity, pt, pole]

theorem exchange_pole' : exchange pole = pt 0 := by
  simp [exchange, invert, dilation, atInfinity, pt, pole]

theorem near_zero (e : End) (d : ℝ) : pt 0 ∈ e.near d ↔ e = .bottom := by
  cases e
  · exact iff_of_true (Or.inl rfl) rfl
  · refine iff_of_false ?_ (by decide)
    have t : End.turn .top (pt 0) = pole := by
      unfold End.turn
      rw [if_neg (by decide), exchange_zero']
    show ¬ low (-d) (End.turn .top (pt 0))
    rw [t]
    rintro (k | ⟨k, -⟩)
    · exact pt_ne_pole 0 k.symm
    · exact k rfl

theorem near_pole (e : End) (d : ℝ) : pole ∈ e.near d ↔ e = .top := by
  cases e
  · refine iff_of_false ?_ (by decide)
    have t : End.turn .bottom pole = pole := by
      unfold End.turn
      rw [if_pos rfl]
      rfl
    show ¬ low (-d) (End.turn .bottom pole)
    rw [t]
    rintro (k | ⟨k, -⟩)
    · exact pt_ne_pole 0 k.symm
    · exact k rfl
  · refine iff_of_true ?_ rfl
    have t : End.turn .top pole = pt 0 := by
      unfold End.turn
      rw [if_neg (by decide), exchange_pole']
    show low (-d) (End.turn .top pole)
    rw [t]
    exact Or.inl rfl

theorem near_dil (e : End) (m d : ℝ) (z : Sph) :
    dilation (Real.exp (-(e.sign * m))) z ∈ e.near d ↔ z ∈ e.near (d + m) := by
  induction z using OnePoint.rec with
  | infty =>
    change pole ∈ e.near d ↔ pole ∈ e.near (d + m)
    rw [near_pole, near_pole]
  | coe w =>
    change (((Real.exp (-(e.sign * m)) : ℂ) * w : ℂ) : Sph) ∈ e.near d ↔ (w : Sph) ∈ e.near (d + m)
    by_cases hw : w = 0
    · subst hw
      rw [mul_zero]
      change pt 0 ∈ e.near d ↔ pt 0 ∈ e.near (d + m)
      rw [near_zero, near_zero]
    have hw' : (Real.exp (-(e.sign * m)) : ℂ) * w ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) hw
    have s2 : e.sign * e.sign = 1 := by
      cases e <;> simp [End.sign]
    have h : e.sign * Real.log ‖(Real.exp (-(e.sign * m)) : ℂ) * w‖ = e.sign * Real.log ‖w‖ - m := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.2 hw), Real.log_exp, mul_add, mul_neg, ← mul_assoc, s2,
        one_mul]
      ring
    rw [near_coe e d hw', near_coe e (d + m) hw, h]
    constructor <;> intro k <;> linarith

theorem near_mono (e : End) {d d' : ℝ} (h : d ≤ d') : e.near d' ⊆ e.near d := by
  intro z hz
  change low (-d) (e.turn z)
  rcases (show low (-d') (e.turn z) from hz) with k | ⟨k, k'⟩
  · exact Or.inl k
  · exact Or.inr ⟨k, k'.trans_le (neg_le_neg h)⟩

/-- A point of a level line is not deeper than the level. -/
theorem level_not_near (e : End) {s d d' : ℝ} {z : Sph} (hz : z ∈ atLevel s) (hs : e.sign * s ≤ d') (h : d' ≤ d) :
    z ∉ e.near d := by
  induction z using OnePoint.rec with
  | infty => exact absurd (Or.inl rfl : high s pole) hz.1
  | coe w =>
    have hw : w ≠ 0 := by
      rintro rfl
      exact hz.2 (Or.inl rfl)
    have h1 : ¬ s < Real.log ‖w‖ := fun k => hz.1 (Or.inr ⟨fun e' => hw (OnePoint.coe_injective e'), k⟩)
    have h2 : ¬ Real.log ‖w‖ < s := fun k => hz.2 (Or.inr ⟨pt_ne_pole w, k⟩)
    have h3 : Real.log ‖w‖ = s := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    rw [near_coe e d hw, h3]
    exact not_lt.2 (hs.trans h)

/-! ### A flank -/

theorem outward_zoom (e : End) (h : ℝ) (c : Curve) :
    e.outward (zoomEnd e h c) = (e.outward c).map (dilation (Real.exp (-(e.sign * h)))) := by
  have hg := N17_2Rev.continuous_dilation (Real.exp_pos (-(e.sign * h)))
  unfold End.outward zoomEnd moveHeight
  split
  · rfl
  · exact N3_2.rev_map isCompact_univ (subset_univ _) hg.continuousOn

theorem outward_simple {c : Curve} (hc : c.Simple) (e : End) : (e.outward c).Simple := by
  unfold End.outward
  split
  · exact hc
  · exact N14_1.simple_rev hc

theorem outward_trace (e : End) (c : Curve) : (e.outward c).trace = c.trace := by
  unfold End.outward
  split
  · rfl
  · exact N14_1.trace_rev_eq _

theorem map_simple' {c : Curve} (hc : c.Simple) {a : ℝ} (ha : 0 < a) : (c.map (dilation a)).Simple := by
  have hg := N17_2Rev.continuous_dilation ha
  have hgi : Function.Injective (dilation a) := (N14_2.dilationHomeo ha).injective
  exact N67_1Fin.simple_map hc hg hgi

/-- The end point of the window at which the outward flank starts, and the one where it finishes. -/
theorem outward_ends (e : End) {c : Curve} (h : halfChord c) :
    (e.outward c).start = e.turn (pt 0) ∧ (e.outward c).finish = e.turn pole := by
  obtain ⟨h0, h1, -⟩ := h
  cases e
  · have t : ∀ z, End.turn .bottom z = z := fun z => by
      unfold End.turn
      rw [if_pos rfl]
      rfl
    have o : End.outward .bottom c = c := by
      unfold End.outward
      rw [if_pos rfl]
    rw [o, t, t]
    exact ⟨h0, h1⟩
  · have o : End.outward .top c = c.rev := by
      unfold End.outward
      rw [if_neg (by decide)]
    have t : ∀ z, End.turn .top z = exchange z := fun z => by
      unfold End.turn
      rw [if_neg (by decide)]
    rw [o, t, t, exchange_zero', exchange_pole']
    refine ⟨?_, ?_⟩
    · show (c.part 1 0).start = pole
      rw [Lib.N1_1J.part_start]
      exact h1
    · show (c.part 1 0).finish = pt 0
      rw [Lib.N1_1J.part_finish]
      exact h0

theorem finish_not_near (e : End) (d : ℝ) : e.turn pole ∉ e.near d := by
  cases e
  · have t : End.turn .bottom pole = pole := by
      unfold End.turn
      rw [if_pos rfl]
      rfl
    rw [t, near_pole]
    decide
  · have t : End.turn .top pole = pt 0 := by
      unfold End.turn
      rw [if_neg (by decide), exchange_pole']
    rw [t, near_zero]
    decide

/-- **What is late on a flank.**  In the coordinates of the label: after the flank has been `8 L` below, it does
not come back within `6 L`. -/
theorem late {A : ArcLabel} {K : Set Curve} {e : End} {L : ℝ} (hL : 0 < L) (b : Curve) (hb : b.Simple)
    (hB : A.B.valid) (htoV : (A.B.toV b).trace ⊆ e.near (-L)) (hfin : b.finish ∉ e.near (-L))
    (hstart : startIn K e (20 * L) (15 * L) (A.B.fromV b)) (hK : ∀ c ∈ K, Staged e L c)
    {u s : ℝ} (hu : u ∈ unitInterval) (hs : s ∈ unitInterval) (hus : u ≤ s) (h8 : b.run u ∉ e.near (-(8 * L))) :
    b.run s ∉ e.near (-(6 * L)) := by
  obtain ⟨T, r0, c, -, -⟩ := N11_3Fin.exists_cut hB b
  have hz := N11_3Fin.run_cont b
  have hr0 : r0 ∈ unitInterval := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
  have hf : A.B.fromV b = b.part r0 1 := by
    change A.B.fromV b = N11_3Fin.seg b.run r0 1
    unfold EndBox.fromV
    rw [c.toV]
    have h := N11_3Fin.seg_after (F := b.run) hz N11_3Fin.I0 N11_3Fin.I1 hr0
    rw [← N11_3Fin.seg_run b, show (0 : ℝ) + (1 - 0) * r0 = r0 by ring] at h
    exact h
  have tv : (A.B.toV b).trace = b.run '' Icc 0 r0 := by
    rw [c.toV, N11_3Fin.seg_trace hz N11_3Fin.I0 hr0, uIcc_of_le c.σ_mem.1]
  have hr0u : r0 < u := by
    refine lt_of_not_ge fun k => h8 ?_
    exact near_mono e (by linarith) (htoV (tv ▸ ⟨u, ⟨hu.1, k⟩, rfl⟩))
  have hr01 : r0 < 1 := hr0u.trans_le hu.2
  set d := b.part r0 1 with hd
  have ds : d.Simple := N4_5B.simple_part hb hr0.1 hr01 le_rfl
  have dt : d.trace = b.run '' Icc r0 1 := N11_4F.part_trace_eq b hr0 N11_3Fin.I1 hr0.2
  have d0 : d.start = b.run r0 := Lib.N1_1J.part_start _ _ _
  have dsub : id '' d.trace ⊆ b.trace := by
    rw [image_id, dt]
    exact image_mono (Icc_subset_Icc hr0.1 le_rfl)
  obtain ⟨u', hu', eu⟩ : b.run u ∈ d.trace := dt ▸ ⟨u, ⟨hr0u.le, hu.2⟩, rfl⟩
  obtain ⟨s', hs', es⟩ : b.run s ∈ d.trace := dt ▸ ⟨s, ⟨hr0u.le.trans hus, hs.2⟩, rfl⟩
  have o1 : u' ≤ s' := ord hb ds continuous_id Function.injective_id dsub hr0 d0 hu hs hu' hs' hr0u.le hus eu es
  rw [hf] at hstart
  obtain ⟨t, ht, hm, -, haft⟩ := hstart
  intro h6
  rcases le_or_gt t s' with k | k
  · exact haft s' ⟨k, hs'.2⟩ (es.symm ▸ near_mono e (by linarith) h6)
  have t0 : 0 < t := hs'.1.trans_lt k
  set m := d.part 0 t with hmdef
  have ms : m.Simple := N4_5B.simple_part ds le_rfl t0 ht.2
  have mt : m.trace = d.run '' Icc 0 t := N11_4F.part_trace_eq d N11_3Fin.I0 ht ht.1
  have m0 : m.start = d.run 0 := Lib.N1_1J.part_start _ _ _
  have msub : id '' m.trace ⊆ d.trace := by
    rw [image_id, mt]
    exact image_mono (Icc_subset_Icc le_rfl ht.2)
  obtain ⟨u'', hu'', eu'⟩ : d.run u' ∈ m.trace := mt ▸ ⟨u', ⟨hu'.1, o1.trans k.le⟩, rfl⟩
  obtain ⟨s'', hs'', es'⟩ : d.run s' ∈ m.trace := mt ▸ ⟨s', ⟨hs'.1, k.le⟩, rfl⟩
  have o2 : u'' ≤ s'' := ord ds ms continuous_id Function.injective_id msub N11_3Fin.I0 m0 hu' hs' hu'' hs''
    hu'.1 o1 eu' es'
  have h := (hK m hm).2 u'' hu'' s'' hs'' o2 (by rw [show m.run u'' = b.run u from eu'.trans eu]; exact h8)
  exact h (by rw [show m.run s'' = b.run s from es'.trans es]; exact h6)

/-- The offsets of the boxes and labels lie between `0` and `max a b · L`. -/
theorem off_bounds {J : Junction} (hJ : J.OK) (κ : Shape) :
    (0 ≤ (J.box κ).off ∧ (J.box κ).off ≤ J.L) ∧ (∀ D, J.deep D - J.L ≤ D ∧ D + (J.box κ).off ≤ J.deep D) ∧
      ∀ t P, J.flank κ t = some P → (0 ≤ P.off ∧ P.off ≤ J.L) ∧ ∀ D, D + P.off ≤ J.deep D := by
  obtain ⟨ha, hb, -⟩ := hJ.small
  have hL := hJ.pos
  have hm : max J.a J.b ≤ 1 := max_le ha hb
  have m1 : ((max J.a J.b : ℕ) : ℝ) * J.L ≤ J.L := by
    have : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hm
    exact (mul_le_mul_of_nonneg_right this hL.le).trans_eq (one_mul _)
  have m0 : 0 ≤ ((max J.a J.b : ℕ) : ℝ) * J.L := mul_nonneg (Nat.cast_nonneg _) hL.le
  have a0 : 0 ≤ (J.a : ℝ) * J.L := mul_nonneg (Nat.cast_nonneg _) hL.le
  have am : (J.a : ℝ) * J.L ≤ ((max J.a J.b : ℕ) : ℝ) * J.L :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left J.a J.b) hL.le
  have mid : 0 ≤ J.midPiece.off ∧ J.midPiece.off ≤ ((max J.a J.b : ℕ) : ℝ) * J.L := ⟨a0, am⟩
  have edge : ∀ s, 0 ≤ (J.edgePiece s).off ∧ (J.edgePiece s).off ≤ ((max J.a J.b : ℕ) : ℝ) * J.L :=
    fun _ => ⟨m0, le_rfl⟩
  have box : 0 ≤ (J.box κ).off ∧ (J.box κ).off ≤ ((max J.a J.b : ℕ) : ℝ) * J.L := by
    cases κ with
    | walk s => exact edge s
    | redraw => exact mid
    | free => exact mid
  have fl : ∀ t P, J.flank κ t = some P → 0 ≤ P.off ∧ P.off ≤ ((max J.a J.b : ℕ) : ℝ) * J.L := by
    intro t P h
    cases κ with
    | redraw =>
      simp only [Junction.flank] at h
      split at h
      · cases h
        exact edge t
      · exact absurd h (by simp)
    | walk s =>
      simp only [Junction.flank] at h
      split at h
      · exact absurd h (by simp)
      · cases h
        exact mid
    | free => exact absurd h (by simp [Junction.flank])
  refine ⟨⟨box.1, box.2.trans m1⟩, fun D => ?_, fun t P h => ?_⟩
  · unfold Junction.deep
    exact ⟨by linarith, by linarith [box.2]⟩
  · obtain ⟨h0, h1⟩ := fl t P h
    refine ⟨⟨h0, h1.trans m1⟩, fun D => ?_⟩
    unfold Junction.deep
    linarith

/-- What is used of the label of a flank. -/
theorem flank_facts {J : Junction} (hJ : J.OK) {κ : Shape} {t : Side} {P : Piece} (h : J.flank κ t = some P) :
    (∃ n, P.X.margins J.e J.L n false) ∧ P.X.B.valid ∧ P.X.B.area ⊆ band 0 (J.L / 2) ∧
      ∀ c ∈ P.K, Staged J.e J.L c := by
  cases κ with
  | redraw =>
    simp only [Junction.flank] at h
    split at h
    · rename_i hw
      cases h
      have v := hJ.valid.2.1 J.h t hw
      exact ⟨⟨12, v.2.2.2.2.2.1⟩, v.1, v.2.1, fun c hc => ((hJ.central.edgeCompact J.h t hw).2 c hc).2.2.2.1⟩
    · exact absurd h (by simp)
  | walk s =>
    simp only [Junction.flank] at h
    split at h
    · exact absurd h (by simp)
    · cases h
      have v := hJ.valid.1 J.i
      exact ⟨⟨8, v.2.2.2.2.2.1⟩, v.1, v.2.1, fun c hc => ((hJ.central.midCompact J.i).2 c hc).2.2.2.2.1⟩
  | free => exact absurd h (by simp [Junction.flank])

/-- `late` for a flank, in the coordinates of the chord. -/
theorem flank_late {J : Junction} (hJ : J.OK) {κ : Shape} {t : Side} {P : Piece} (hP : J.flank κ t = some P)
    {D H : ℝ} {c : Curve} (hc : c.Simple) (hh : halfChord c) (hok : J.flankOK (J.flank κ t) t D H c)
    {u s : ℝ} (hu : u ∈ unitInterval) (hs : s ∈ unitInterval) (hus : u ≤ s)
    (h8 : (J.e.outward c).run u ∉ J.e.near (D + P.off - 8 * J.L)) :
    (J.e.outward c).run s ∉ J.e.near (D + P.off - 6 * J.L) := by
  rw [hP] at hok
  obtain ⟨huses, hstart⟩ := hok
  set h := D + P.off with hh'
  set a := J.e.outward c with ha
  set z := zoomEnd J.e h c with hz
  set b := J.e.outward z with hb
  set g := dilation (Real.exp (-(J.e.sign * h))) with hg
  set g' := dilation (Real.exp (J.e.sign * h)) with hg'
  have gc : Continuous g := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have gc' : Continuous g' := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have gi' : Function.Injective g' := (N14_2.dilationHomeo (Real.exp_pos _)).injective
  have inv : ∀ w, g' (g w) = w := by
    intro w
    induction w using OnePoint.rec with
    | infty => rfl
    | coe q =>
      change (((Real.exp (J.e.sign * h) : ℂ) * ((Real.exp (-(J.e.sign * h)) : ℂ) * q) : ℂ) : Sph) = (q : Sph)
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  have e : b = a.map g := outward_zoom J.e h c
  have as' : a.Simple := outward_simple hc J.e
  have bs : b.Simple := outward_simple huses.2.1 J.e
  have bt : b.trace = g '' a.trace := e ▸ N30_2Trace.trace_map a gc
  have b0 : b.start = g a.start := e ▸ N62_6Fin.start_map' gc.continuousOn
  have back : g' '' b.trace ⊆ a.trace := by
    rw [bt]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [inv]
    exact hw
  have s0 : g' b.start = a.run 0 := by
    rw [b0, inv]
    rfl
  obtain ⟨u', hu', eu⟩ : g (a.run u) ∈ b.trace := bt ▸ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  obtain ⟨s', hs', es⟩ : g (a.run s) ∈ b.trace := bt ▸ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  have o : u' ≤ s' := ord as' bs gc' gi' back N11_3Fin.I0 s0 hu hs hu' hs' hu.1 hus
    (by rw [eu, inv]) (by rw [es, inv])
  obtain ⟨⟨n, hm⟩, hB, -, hK⟩ := flank_facts hJ hP
  have mm := hm z huses.1 huses.2.1 huses.2.2
  have hfin : b.finish ∉ J.e.near (-J.L) := (outward_ends J.e huses.1).2 ▸ finish_not_near J.e _
  have h8' : b.run u' ∉ J.e.near (-(8 * J.L)) := by
    rw [eu, near_dil, neg_add_eq_sub]
    exact h8
  have r := late (K := P.K) hJ.pos b bs hB mm.1 hfin hstart hK hu' hs' o h8'
  rw [es, near_dil, neg_add_eq_sub] at r
  exact r

end Choice

end IGBlueprint.Lib.N11_4
