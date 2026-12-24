import IGBlueprint.Lib.N79_1RulOrdAbv

/-!
# Node 79.1, second line: the order of two lines which may end at the same point

`PairW`: `N79_1RulOrd.Pair` with weaker conditions at the right edge. A line which has not reached the edge has not been there before, and two lines which meet at
or beyond the edge run together afterwards. `PairW.above`: the upper line stays above. The proofs are those of `N79_1RulOrdLoc` and `N79_1RulOrdAbv`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Dkx

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1RulOrd
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)

structure PairW (k M : ℝ) (x y : Passage) (a b : ℂ) : Prop where
  fst : Line x a
  snd : Line y b
  start : a.im < b.im
  off : y.offset < x.offset
  rule : ∀ s t, x.pos s = y.pos t → (x.pos s).re ∈ Ioo 0 M → Contact k x y s t
  base : ∀ s t, x.pos s = y.pos t → (x.pos s).re = 0 → (∀ v ≤ t, y.pos v ∈ closure (upSet x.pos)) →
    ¬ ∃ᶠ u in 𝓝[>] t, y.pos u ∈ downSet x.pos
  early : ∀ s, (x.pos s).re < M → ∀ r ≤ s, (x.pos r).re < M
  early' : ∀ s, (y.pos s).re < M → ∀ r ≤ s, (y.pos r).re < M
  late : ∀ s t, x.pos s = y.pos t → M ≤ (x.pos s).re → ∀ r ≥ (0:ℝ), y.pos (t + r) = x.pos (s + r)
  thin : ∀ s u, s < u → ∃ r ∈ Ioo s u, (x.pos r).re ≠ 0

variable {k M : ℝ} {x y : Passage} {a b : ℂ}

namespace PairW

theorem re_nonneg (h : PairW k M x y a b) {s t : ℝ} (e : x.pos s = y.pos t) : 0 ≤ (x.pos s).re := by
  by_contra hn
  push Not at hn
  have hs : s < 0 := by by_contra h1; exact absurd (h.fst.tail.right s (not_lt.1 h1)) (not_le.2 hn)
  have ht : t < 0 := by by_contra h1; exact absurd (h.snd.tail.right t (not_lt.1 h1)) (not_le.2 (e ▸ hn))
  rw [h.fst.tail.left s hs, h.snd.tail.left t ht] at e
  have := congrArg Complex.im e
  simp at this
  exact h.start.ne this

theorem contact (h : PairW k M x y a b) {s t : ℝ} (e : x.pos s = y.pos t) (h0 : (x.pos s).re ≠ 0) (hM : (x.pos s).re < M) : Contact k x y s t :=
  h.rule s t e ⟨lt_of_le_of_ne (h.re_nonneg e) (Ne.symm h0), hM⟩

/-- **No common arc in the same direction**, as long as the second line is above. -/
theorem no_common (h : PairW k M x y a b) {s u t v : ℝ} (hsu : s < u) (hM : (x.pos u).re < M) (htv : t < v) (hup : ∀ w ≤ v, y.pos w ∈ closure (upSet x.pos))
    (e : x.piece s u = y.piece t v) : False := by
  obtain ⟨φ, c⟩ := N27_3.corr_of_piece_eq hsu htv h.fst.line.cont.continuousOn h.fst.line.inj.injOn h.snd.line.cont.continuousOn
    (fun w _ => h.snd.localArc w) e
  obtain ⟨r, hr, hr0⟩ := h.thin s u hsu
  have hrI : r ∈ Icc s u := ⟨hr.1.le, hr.2.le⟩
  have hφr : t < φ r := by rw [← c.left]; exact c.mono ⟨le_rfl, hsu.le⟩ hrI hr.1
  have hφv : φ r ≤ v := (c.maps hsu.le hrI).2
  have hc := N28_2.corr_sub c le_rfl hr.1.le hr.2.le
  rw [c.left] at hc
  have e1 : x.piece s r = y.piece t (φ r) :=
    N27_3.piece_eq_of_corr hr.1 hφr hc h.fst.line.cont.continuousOn h.snd.line.cont.continuousOn
  have hI : ∀ q : ℝ, q ∈ x.I := fun q => by rw [h.fst.I]; exact mem_univ q
  have hI' : ∀ q : ℝ, q ∈ y.I := fun q => by rw [h.snd.I]; exact mem_univ q
  obtain ⟨p, -, q, -, hp, hq, -, hag⟩ := (h.contact (c.pos r hrI) hr0 (h.early u hM r hr.2.le)).1 ⟨s, hI s, t, hI' t, hr.1, hφr, e1⟩
  have h1 := hag r ⟨hp.le, le_rfl⟩ (φ r) ⟨hq.le, le_rfl⟩ (c.pos r hrI)
  -- a common point just before
  have hφc : Tendsto φ (𝓝[<] r) (𝓝 (φ r)) :=
    (c.cont.continuousAt (Icc_mem_nhds hr.1 hr.2)).tendsto.mono_left nhdsWithin_le_nhds
  have hT : Tendsto (fun w : ℝ => ((w, φ w), (r, φ r))) (𝓝[<] r) (𝓝 ((r, φ r), (r, φ r))) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hφc).prodMk_nhds tendsto_const_nhds
  obtain ⟨w, h2, h3, h4, h5, h6⟩ := ((hT.eventually h1).and ((eventually_mem_set.2 (Ioo_mem_nhdsLT hr.1)).and ((eventually_mem_set.2 (Ioo_mem_nhdsLT hp)).and
    ((hφc.eventually (lt_mem_nhds hq)).and self_mem_nhdsWithin)))).exists
  have hwr : w < r := h6
  have hwI : w ∈ Icc s u := ⟨h3.1.le, hwr.le.trans hr.2.le⟩
  have hφw : φ w < φ r := c.mono hwI hrI hwr
  have key := h2 ⟨h4.1.le, hwr.le⟩ ⟨h5.le, hφw.le⟩ ⟨hp.le, le_rfl⟩ ⟨hq.le, le_rfl⟩ hwr hφw (c.pos w hwI) (c.pos r hrI)
  obtain ⟨F, hF⟩ := exists_global h.fst.line
  obtain ⟨m, m1, m2⟩ := turns_eq h.fst.line h.snd.line hF h.fst.tail h.snd.tail h.start
  have k1 := m1 w r hwr
  have k2 := m2 (φ w) (φ r) hφw (fun z hz => hup z (hz.trans hφv)) ⟨r, c.pos r hrI⟩
  rw [← c.pos w hwI, ← c.pos r hrI, low_pos (by rw [Complex.sub_im, hF.real, hF.real, sub_zero])
    (by rw [Complex.sub_re]; exact sub_pos.2 (hF.mono hwr)), zero_add] at k2
  rw [← h.fst.arg] at k1
  rw [← h.snd.arg] at k2
  have k3 : x.arg w r = y.arg (φ w) (φ r) := by linarith
  simp only [k3] at key
  exact h.off.ne (by linarith)

/-- **No common arc in opposite directions.** -/
theorem no_reversed (h : PairW k M x y a b) {s u t v : ℝ} (hsu : s < u) (hM : (x.pos u).re < M) (hvt : v < t) (e : x.piece s u = y.piece t v) : False := by
  let y' : Passage := { y with pos := fun r => y.pos (-r) }
  have he : ∀ p q : ℝ, y'.piece (-p) (-q) = y.piece p q := fun p q => by
    show Curve.ofFun (fun r => pt (y.pos (-(-p + (-q - -p) * r)))) = Curve.ofFun fun r => pt (y.pos (p + (q - p) * r))
    congr 1; funext r; congr 2; ring
  have hyc : Continuous y'.pos := h.snd.line.cont.comp continuous_neg
  obtain ⟨φ, c⟩ := N27_3.corr_of_piece_eq (a := y') (b := x) (neg_lt_neg hvt) hsu hyc.continuousOn
    (fun p _ q _ hpq => neg_injective (h.snd.line.inj hpq)) h.fst.line.cont.continuousOn (fun w _ => h.fst.localArc w) ((he t v).trans e.symm)
  obtain ⟨r, hr, hr0⟩ := h.thin s u hsu
  obtain ⟨w, hw, rfl⟩ := c.onto ⟨hr.1.le, hr.2.le⟩
  have hwv : w < -v := lt_of_le_of_ne hw.2 fun h1 => hr.2.ne (by rw [h1, c.right])
  have hc := N28_2.corr_sub c hw.1 hwv.le le_rfl
  rw [c.right] at hc
  have e1 := N27_3.piece_eq_of_corr hwv hr.2 hc hyc.continuousOn h.fst.line.cont.continuousOn
  have hpos : x.pos (φ w) = y.pos (-w) := (c.pos w hw).symm
  have e2 := he (-w) v
  rw [neg_neg] at e2
  exact (h.contact hpos hr0 (h.early u hM _ hr.2.le)).2.2 ⟨u, v, hr.2, by linarith, e1.symm.trans e2⟩

/-- **At a contact in the slab the upper line stays on its side.** -/
theorem stays (h : PairW k M x y a b) {s t : ℝ} (e : x.pos s = y.pos t) (h0 : (x.pos s).re ≠ 0) (hM : (x.pos s).re < M)
    (hup : ∀ w ≤ t, y.pos w ∈ closure (upSet x.pos)) : ¬ ∃ᶠ u in 𝓝[>] t, y.pos u ∈ downSet x.pos := by
  intro hfr
  obtain ⟨c1, c2, c3⟩ := h.contact e h0 hM
  have hs : ¬ x.sameIn y s t := by
    rintro ⟨u, -, v, -, hu, hv, he⟩
    exact h.no_common hu hM hv hup he
  obtain ⟨F, hF⟩ := exists_global h.fst.line
  obtain ⟨m, m1, m2⟩ := turns_eq h.fst.line h.snd.line hF h.fst.tail h.snd.tail h.start
  obtain ⟨r1, r2, r3⟩ := N27_3Fin.recentre hF.lift (hF.real s)
  let G : Flattening := ⟨F.F.trans (Homeomorph.addRight (-F.F (x.pos s))), F.L⟩
  have hG : ∀ z, G.F z = F.F z - F.F (x.pos s) := fun z => by show F.F z + -F.F (x.pos s) = _; ring
  have hh : ∀ u, G.height .left y u = (F.F (y.pos u)).im := fun u => by
    show -Side.sign .left * (G.F (y.pos u)).im = _
    rw [show (G.F (y.pos u)).im = (F.F (y.pos u)).im from r2 _]; simp [Side.sign]
  have hstr : G.straight x s := by
    refine ⟨r1, by rw [hG, sub_self], univ, univ_mem, fun p _ q _ hpq => ?_, fun q _ => ?_⟩
    · show (G.F (x.pos p)).re < (G.F (x.pos q)).re
      rw [show (G.F (x.pos p)).re = _ from r3 _, show (G.F (x.pos q)).re = _ from r3 _]
      exact sub_lt_sub_right (hF.mono hpq) _
    · rw [show (G.F (x.pos q)).im = _ from r2 _]; exact hF.real q
  have hfrom : G.fromSide .left y t := by
    refine ⟨?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with u hu
      rw [hh]; exact hF.closed_up (hup u (le_of_lt hu))
    · intro hn
      obtain ⟨v, hv, hvn⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hn
      have hv : v < t := hv
      obtain ⟨w, hvw, hwt⟩ := exists_between hv
      have hr : ∀ z ∈ Icc w t, y.pos z ∈ range x.pos := fun z hz => by
        rcases hz.2.eq_or_lt with rfl | hzt
        · exact ⟨s, e⟩
        · have h1 : ¬ 0 < G.height .left y z := hvn ⟨hvw.trans_le hz.1, hzt⟩
          rw [hh] at h1
          exact (hF.mem_range h.fst.line).1 (le_antisymm (not_lt.1 h1) (hF.closed_up (hup z hz.2)))
      obtain ⟨p, q, hq, hpr, h2⟩ := piece_of_range h.fst.line h.snd.line hwt hr
      obtain rfl : q = s := h.fst.line.inj (hq.trans e.symm)
      rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact h.no_common h2 hM hwt hup h3
      · exact h.no_reversed h2 (by rw [hpr]; exact h.early' t (by rw [← e]; exact hM) w hwt.le) hwt h3
  have hbr : G.branches .left x y s t m m := by
    refine ⟨?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with u hu
      show x.arg s u + F.L (x.pos s) (x.pos u) = _
      rw [h.fst.arg]; exact m1 s u hu
    · filter_upwards [self_mem_nhdsWithin] with u hu
      show y.arg u t + F.L (y.pos u) (y.pos t) = N79_1RulOrd.low (-G.F (y.pos u)) + _
      rw [h.snd.arg, m2 u t hu hup ⟨s, e⟩, hG, e, neg_sub]
  have hsig : x.signed y k s t .left (y.offset - x.offset) :=
    ⟨⟨h.fst.localArc s, h.snd.localArc t, e⟩, G, hstr, hfrom, m, m, hbr, by simp⟩
  obtain ⟨-, r, -⟩ := c2 hs
  obtain ⟨-, -, -, -, h5⟩ := r _ _ hsig
  obtain ⟨⟨-, f, hf, hev⟩, -⟩ := h5.1 (by simp only [Side.sign]; linarith [h.off])
  obtain ⟨W, hW, hside⟩ := N29_1.oriented_sides_of_turn h.fst.line (N29_1.straightChart hf) f.F.continuous isOpen_univ (mem_univ _)
    (K := f.L) (by simpa using hf.1.1) fun u hu v hv huv => (hf.1.2 u hu v hv huv).1
  have hWt : ∀ᶠ u in 𝓝 t, y.pos u ∈ W := h.snd.line.cont.continuousAt (by rw [← e]; exact hW)
  obtain ⟨u, hu, h6, h7⟩ := (hfr.and_eventually ((hev.and hWt).filter_mono nhdsWithin_le_nhds)).exists
  have h8 := (hside _ h7).2.2 hu
  have h9 : f.height .left y u = (f.F (y.pos u)).im := by simp [Flattening.height, Side.sign]
  linarith

/-- **The upper line stays above.** -/
theorem above (h : PairW k M x y a b) (t : ℝ) : y.pos t ∉ downSet x.pos := by
  intro ht
  obtain ⟨hU, hD, hd, hc, -⟩ := h.fst.line.sides
  set S : Set ℝ := {t | y.pos t ∈ downSet x.pos} with hS
  have hSo : IsOpen S := hD.preimage h.snd.line.cont
  have hneg : ∀ u < 0, u ∉ S := fun u hu h1 => by
    refine Set.disjoint_left.1 hd (h.fst.tail.above h.fst.line ?_ ?_) h1
    · rw [h.snd.tail.re_neg hu]; exact hu
    · rw [h.snd.tail.left u hu]; simpa using h.start
  have hb : BddBelow S := ⟨0, fun u hu => not_lt.1 fun h1 => hneg u h1 hu⟩
  have hne : S.Nonempty := ⟨t, ht⟩
  set τ := sInf S with hτ
  have hlow : ∀ w < τ, w ∉ S := fun w hw h1 => absurd (csInf_le hb h1) (not_le.2 hw)
  have hτS : τ ∉ S := fun h1 => by
    obtain ⟨ε, hε, hb'⟩ := Metric.isOpen_iff.1 hSo τ h1
    exact hlow (τ - ε/2) (by linarith) (hb' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
  have hup : ∀ w ≤ τ, y.pos w ∈ closure (upSet x.pos) := fun w hw => by
    rw [N29_5Fin.mem_closure_upSet h.fst.line]
    rcases hw.eq_or_lt with rfl | hw
    · exact hτS
    · exact hlow w hw
  have hfr : ∃ᶠ u in 𝓝[>] τ, y.pos u ∈ downSet x.pos := by
    intro hn
    obtain ⟨v, hv, hvn⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hn
    obtain ⟨w, hw, hwv⟩ := (csInf_lt_iff hb hne).1 (show sInf S < v from hv)
    have h1 : τ < w := lt_of_le_of_ne (csInf_le hb hw) fun h2 => hτS (h2 ▸ hw)
    exact hvn ⟨h1, hwv⟩ hw
  have hrange : y.pos τ ∈ range x.pos := by
    by_contra h1
    have h2 : y.pos τ ∈ upSet x.pos ∪ downSet x.pos := by rw [hc]; exact h1
    rcases h2 with h2 | h2
    · obtain ⟨u, hu, h3⟩ := (hfr.and_eventually ((h.snd.line.cont.continuousAt.eventually (hU.mem_nhds h2)).filter_mono
        nhdsWithin_le_nhds)).exists
      exact Set.disjoint_left.1 hd h3 hu
    · exact hτS h2
  obtain ⟨s, e⟩ := hrange
  by_cases hM : (x.pos s).re < M
  swap
  · obtain ⟨u, h1, h2⟩ := (hfr.and_eventually self_mem_nhdsWithin).exists
    have h2 : τ < u := h2
    have h3 := h.late s τ e (not_lt.1 hM) (u - τ) (by linarith)
    rw [add_sub_cancel] at h3
    rw [h3] at h1
    exact (N29_5Fin.range_notMem_sides h.fst.line _).2 h1
  by_cases h0 : (x.pos s).re = 0
  · exact h.base s τ e h0 hup hfr
  · exact h.stays e h0 hM hup hfr

/-- The lower line stays below. -/
theorem under (h : PairW k M x y a b) (t : ℝ) : x.pos t ∉ upSet y.pos := by
  refine (N29_5Fin.below_of_up h.fst.line h.snd.line ?_).down h.fst.line t
  rintro _ ⟨u, rfl⟩
  exact (N29_5Fin.mem_closure_upSet h.fst.line).2 (h.above u)

end PairW

end IGBlueprint.Lib.N79_1Dkx
