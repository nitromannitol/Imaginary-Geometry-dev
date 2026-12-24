import IGBlueprint.Lib.N14_1FinTrcChnArcMrk
import IGBlueprint.Lib.N8_2FinCong
import IGBlueprint.Lib.N8_1FinLaw

/-!
# The banks of two chords beyond the cuts

`X` and `Z` are equal from the line `v` of their box on. `first_same`: the cuts meet them first in the same points. `one_lnk`: the banks beyond the
cuts are the same, with the same readings.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N9_3Fin (ext Cht)
open IGBlueprint.Lib.N11_3Fin (seg run_cont)
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not outS_dom outS_cht)

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- **The sums of the restarted word** at a real point off the path (as in `N77_3FinSpb`). -/
theorem rd_zip {w : Word} {a : Stage} (hr : N42_1Fin.Reg w a) (hw : w.ordered) {T : ℝ≥0} (h0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ a.life) {s : Side}
    {x y : ℝ} (hx : x ∈ s.ray) (h1 : a.zipChart T (realPt x) = realPt y) (h2 : realPt y ∉ (a.segment T).trace) :
    y ∈ s.ray ∧ (a.reword w T).cum s |x| = w.cum s |y| := by
  obtain ⟨W, -, hd, b1, -, -, b4, b5⟩ := hr.alive h0 hT
  rcases b1 s x hx with h6 | ⟨y', hy, h6, h7, h8⟩
  · exact absurd (h1 ▸ h6) h2
  obtain rfl : y' = y := N7_3Fin.realPt_inj (h6.symm.trans h1)
  refine ⟨hy, ?_⟩
  have ho := b5 hw
  rw [b4] at ho ⊢
  rw [N8_2Fin.cum_pushed, N14_1.cum_list']
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have e : |N7_3Fin.loc s W T p.1| ≤ |x| ↔ |p.1| ≤ |y'| := by
    have hp1 : 0 ≤ s.sign * N7_3Fin.loc s W T p.1 := by
      have hm : (N7_3Fin.loc s W T p.1, p.2) ∈ (N7_3Fin.pushed w W T).atSide s := by
        rw [N7_3Fin.atSide_pushed]; exact List.mem_map.2 ⟨p, hp, rfl⟩
      exact N42_1Fin.ordered_side ho hm
    rw [N8_1Fin.abs_side hp1, N8_1Fin.abs_side (le_of_lt hx), N8_1Fin.abs_side (N42_1Fin.ordered_side hw hp), N8_1Fin.abs_side (le_of_lt hy), ← h8]
    by_cases hpy : p.1 = y'
    · rw [hpy, hd.loc_self hy h7]; exact iff_of_true le_rfl le_rfl
    · rw [hd.order hy h7 hpy]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h fun h' => hpy (by
        have := congrArg (s.sign * ·) h'
        simpa only [← mul_assoc, N7_3Fin.sign_sq, one_mul] using this)⟩
  simp only [e]


variable {s : Side} {P Q : Tst} {a : ℝ} {β : Bool → ℝ → Sph} {u v : ℂ → ℝ} {X W : Curve} {d d' : ChordData} {c c' : Stage} {t t' : ℝ≥0}
  {ℓ ℓ' : Curve} {κ κ' : Bool → ℝ → ℂ} {y₁ y₀ y₁' y₀' : Bool → ℝ} {u₁ u₁' : ℝ} {e e' : Bool → ℝ}

theorem cur_simple (hc : Cur s X) : InjOn X.run I ∧ X.start = pt 0 ∧ X.finish = pole := by
  cases s
  · exact ⟨hc.simple, hc.chord.1, hc.chord.2.1⟩
  · exact ⟨hc.simple, hc.chord.1, hc.chord.2.1⟩

/-- The order along the curve on the bank of the other side. -/
theorem crv_lt (hc : Cur s X) (hd : OutS s X d) {y z x x' : ℝ} (hy : y ∈ s.opp.ray) (hz : z ∈ s.opp.ray) (hx : x ∈ I) (hx' : x' ∈ I)
    (e1 : d.f (realPt y) = X.run x) (e2 : d.f (realPt z) = X.run x') : |y| < |z| ↔ x < x' := by
  have key : ∀ {y z x x' : ℝ}, y ∈ s.opp.ray → z ∈ s.opp.ray → x ∈ I → x' ∈ I → d.f (realPt y) = X.run x → d.f (realPt z) = X.run x' →
      |y| ≤ |z| → x ≤ x' := fun hy hz hx hx' e1 e2 hl => by
    obtain ⟨r, hr, e3⟩ := N14_1FinTrcFwd.crv_out hc hd hy hz hx' e2 hl
    rw [(cur_simple hc).1 hx ⟨hr.1, hr.2.trans hx'.2⟩ (e1.symm.trans e3)]; exact hr.2
  constructor
  · intro hl
    refine lt_of_le_of_ne (key hy hz hx hx' e1 e2 hl.le) fun e3 => ?_
    rw [e3, ← e2] at e1
    have := N7_3Fin.realPt_inj ((outS_cht hc hd).inj (real_closed y) (real_closed z) e1)
    rw [this] at hl; exact lt_irrefl _ hl
  · intro hl
    by_contra hn
    exact absurd (key hz hy hx' hx e2 e1 (not_lt.1 hn)) (not_le.2 hl)

/-- The curve from the line `v` on. -/
theorem from_clock (hP : P.ok) (hX : P.good X) : ∃ S ∈ Ico (0 : ℝ) 1, P.E.fromV X = seg X.run S 1 ∧ ∀ r ∈ Icc 0 S, X.run r ∈ P.U := by
  obtain ⟨h1, -⟩ := (good_iff hP).1 hX
  obtain ⟨S, T, hc⟩ := cross_of_ext hP.box h1.stop h1.ext.1
  have hz := run_cont X
  have hS : S ∈ I := ⟨hc.S0, hc.ST.trans hc.T1⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.pieces hP.box hz le_rfl hc.S0 hc.T1 le_rfl
  rw [← N11_3Fin.seg_run] at a1 a2 a3 a4 a5
  refine ⟨S, ⟨hc.S0, lt_of_le_of_ne hS.2 fun e1 => ?_⟩, a5, fun r hr => hX.1.out ?_⟩
  · have e2 : T = 1 := le_antisymm hc.T1 (e1 ▸ hc.ST)
    have h2 := hc.v
    have h3 := hc.w
    rw [e1] at h2; rw [e2] at h3
    exact disjoint_left.1 (N11_3Fin.vw_disjoint hP.box) h2 h3
  · rw [a3, N11_3Fin.seg_trace hz Bas.i0 hS, uIcc_of_le hc.S0]; exact ⟨r, hr, rfl⟩

/-- Two curves which are equal from the line `v` on. -/
theorem two_clock (hP : P.ok) (hc : Cur s X) (hX : P.good X) (hW : P.good W) (hs : P.E.fromV X = P.E.fromV W) :
    ∃ S ∈ Ico (0 : ℝ) 1, ∃ S' ∈ Ico (0 : ℝ) 1, SameArc X.run W.run S S' ∧ ∀ r ∈ Icc 0 S, X.run r ∈ P.U := by
  obtain ⟨S, hS, e1, h1⟩ := from_clock hP hX
  obtain ⟨S', hS', e2, -⟩ := from_clock hP hW
  exact ⟨S, hS, S', hS', same_arc (run_cont X) (run_cont W) (cur_simple hc).1 hS hS' (by rw [← e1, hs, e2]), h1⟩

theorem first_sub (hf : Frm s P Q a β u v) (hP : P.ok) (hc : Cur s X) (hX : P.good X) (hW : P.good W) (hs : P.E.fromV X = P.E.fromV W) (i : Bool) :
    {r ∈ I | β i r ∈ X.trace} ⊆ {r ∈ I | β i r ∈ W.trace} := by
  obtain ⟨S, hS, S', hS', hA, hU⟩ := two_clock hP hc hX hW hs
  rintro r ⟨hr, x, hx, e1⟩
  refine ⟨hr, ?_⟩
  have h1 : S ≤ x := by
    by_contra h2
    exact hf.offP i r hr (e1 ▸ hU x ⟨hx.1, (not_le.1 h2).le⟩)
  obtain ⟨x', hx', e2⟩ := hA.pts x ⟨h1, hx.2⟩
  exact ⟨x', ⟨hS'.1.trans hx'.1, hx'.2⟩, e2.trans e1⟩

theorem first_same (hf : Frm s P Q a β u v) (hP : P.ok) (hc : Cur s X) (hc' : Cur s W) (hX : P.good X) (hW : P.good W) (hs : P.E.fromV X = P.E.fromV W)
    (h : One s Q β X d c t ℓ κ y₁ y₀ u₁ e) (h' : One s Q β W d' c' t' ℓ' κ' y₁' y₀' u₁' e') : e' = e := funext fun i => by
  have h1 := h'.least i
  rw [Subset.antisymm (first_sub hf hP hc' hW hX hs.symm i) (first_sub hf hP hc hX hW hs i)] at h1
  exact h1.unique (h.least i)

theorem One.ends (h : One s Q β X d c t ℓ κ y₁ y₀ u₁ e) (i : Bool) : d.f (realPt (y₁ i)) = β i 0 ∧ d.f (realPt (y₀ i)) = β i (e i) := by
  have h1 := h.val i 0 Bas.i0
  have h2 := h.val i 1 Bas.i1
  rw [(h.bas.cx i).zero, mul_zero] at h1
  rw [(h.bas.cx i).one, mul_one] at h2
  exact ⟨h1, h2⟩

theorem after_nil (hd : OutS s X d) (r : ℝ) : (d.after c t).w.cum s.opp r = 0 := by
  have h1 : (d.after c t).w.atSide s.opp = [] := by
    have : (d.after c t).w.atSide s.opp = (d.w.atSide s.opp).map fun p => (c.imageOf s.opp p.1 t - c.W t, p.2) := by cases s <;> rfl
    rw [this, hd.only]; rfl
  unfold Word.cum
  have h2 : IsEmpty (Fin ((d.after c t).w.atSide s.opp).length) := by rw [h1]; exact Fin.isEmpty'
  exact Finset.sum_of_isEmpty _

/-- **The banks beyond the cuts.** -/
theorem one_lnk (hf : Frm s P Q a β u v) (hP : P.ok) (hc : Cur s X) (hc' : Cur s W) (hX : P.good X) (hW : P.good W) (hs : P.E.fromV X = P.E.fromV W)
    (hd : OutS s X d) (hd' : OutS s W d') (hw : SameS s d d') (hA : Aft d Q.E c t ℓ) (hA' : Aft d' Q.E c' t' ℓ')
    (h : One s Q β X d c t ℓ κ y₁ y₀ u₁ e) (h' : One s Q β W d' c' t' ℓ' κ' y₁' y₀' u₁' e') :
    Cuts.Lnk s d.f d'.f (c.zipChart t) (c'.zipChart t') (d.after c t) (d'.after c' t') y₁ y₀ y₁' y₀' := by
  have ee := first_same hf hP hc hc' hX hW hs h h'
  have hC := outS_cht hc hd
  have hC' := outS_cht hc' hd'
  intro i j y hy hl
  have hfr := h.bas.free i j hy hl.le
  rcases side_or s j with rfl | rfl
  · -- the wall
    have o1 : ∀ y₁ y₀ : ℝ, orb j j y₁ y₀ = y₁ := fun _ _ => ite_eq_left rfl
    rw [o1] at hl ⊢
    obtain ⟨r, hr, er⟩ : d.f (realPt y) ∈ j.physicalRay := hd.ray ▸ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨_, ⟨y', hy', rfl⟩, e2⟩ : realPt r ∈ bank d'.f j := by rw [hd'.ray]; exact ⟨r, hr, rfl⟩
    obtain ⟨q, hq, eq⟩ := hf.zero i
    have b1 : d.f (realPt (y₁ i)) = realPt q := (h.ends i).1.trans eq.symm
    have b2 : d'.f (realPt (y₁' i)) = realPt q := (h'.ends i).1.trans eq.symm
    have hlt : |y₁' i| < |y'| := by
      by_contra hn
      obtain ⟨r', -, e3, h3⟩ := N14_1FinTrcFwd.wall_out hc' hd' hy' (h'.bas.end₁ i) b2 (not_lt.1 hn)
      rw [← N7_3Fin.realPt_inj (e2.symm.trans e3)] at h3
      obtain ⟨q', -, e4, h4⟩ := N14_1FinTrcFwd.wall_out hc hd (h.bas.end₁ i) hy er.symm hl.le
      rw [← N7_3Fin.realPt_inj (b1.symm.trans e4)] at h4
      have e5 : q = r := ray_abs hq hr (le_antisymm h4 h3)
      have := N7_3Fin.realPt_inj (hC.inj (real_closed _) (real_closed _) (b1.trans ((congrArg realPt e5).trans er)))
      rw [this] at hl; exact lt_irrefl _ hl
    refine ⟨y', hy', hlt, e2.trans er, fun x hx x' hx' g1 g2 => ?_⟩
    have hfr' := h'.bas.free i j hy' (by rw [o1]; exact hlt.le)
    rw [slit_trace hA.rat.reg hA.pos] at hfr
    rw [slit_trace hA'.rat.reg hA'.pos] at hfr'
    have k1 := (rd_zip hA.rat.reg hd.legal.1 hA.pos (N65_1Fin.le_top' hA.rat.life t) hx g1 hfr).2
    have k2 := (rd_zip hA'.rat.reg hd'.legal.1 hA'.pos (N65_1Fin.le_top' hA'.rat.life t') hx' g2 hfr').2
    rw [(aft_word hd.legal hA).1, (aft_word hd'.legal hA').1, k1, k2]
    exact (hw j y y' hy hy' (er.symm.trans e2.symm) (by rw [← er]; exact ⟨r, hr, rfl⟩)).symm
  · -- the curve
    have o1 : ∀ y₁ y₀ : ℝ, orb s s.opp y₁ y₀ = y₀ := fun _ _ => ite_eq_right (by cases s <;> simp [Side.opp])
    rw [o1] at hl ⊢
    obtain ⟨S, hS, S', hS', hR, hU⟩ := two_clock hP hc hX hW hs
    obtain ⟨x, hx, ex⟩ : d.f (realPt y) ∈ X.openTrace := hd.crv ▸ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨x₀, hx₀, ex₀⟩ := (h.least i).1.2
    have hxI : x ∈ I := ⟨hx.1.le, hx.2.le⟩
    have b1 := (h.ends i).2.trans ex₀.symm
    have b2 := (h'.ends i).2
    rw [ee, ← ex₀] at b2
    have hx0x := (crv_lt hc hd (h.bas.end₀ i) hy hx₀ hxI b1 ex.symm).1 hl
    have hSx₀ : S ≤ x₀ := by
      by_contra h2
      exact hf.offP i _ (h.least i).1.1 (ex₀ ▸ hU x₀ ⟨hx₀.1, (not_le.1 h2).le⟩)
    have m1 : x₀ ∈ Icc S 1 := ⟨hSx₀, hx₀.2⟩
    have m2 : x ∈ Icc S 1 := ⟨hSx₀.trans hx0x.le, hxI.2⟩
    obtain ⟨z₀, hz₀, ez₀⟩ := hR.pts x₀ m1
    obtain ⟨z, hz, ez⟩ := hR.pts x m2
    obtain ⟨z₁, hz₁, ez₁⟩ := hR.pts 1 ⟨hS.2.le, le_rfl⟩
    have h1 := hR.ord x₀ m1 x m2 z₀ hz₀ z hz ez₀ ez hx0x
    have h2 := hR.ord x m2 1 ⟨hS.2.le, le_rfl⟩ z hz z₁ hz₁ ez ez₁ hx.2
    have hz₀I : z₀ ∈ I := ⟨hS'.1.trans hz₀.1, hz₀.2⟩
    have hzI : z ∈ I := ⟨hS'.1.trans hz.1, hz.2⟩
    obtain ⟨_, ⟨y', hy', rfl⟩, e2⟩ : W.run z ∈ bank d'.f s.opp := by
      rw [hd'.crv]; exact ⟨z, ⟨hz₀I.1.trans_lt h1, h2.trans_le hz₁.2⟩, rfl⟩
    refine ⟨y', hy', (crv_lt hc' hd' (h'.bas.end₀ i) hy' hz₀I hzI (b2.trans ez₀.symm) e2).2 h1, e2.trans (ez.trans ex), fun x _ x' _ _ _ => ?_⟩
    rw [after_nil hd, after_nil hd']

end IGBlueprint.Lib.N14_1FinTrc
