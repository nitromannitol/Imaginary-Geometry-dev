import IGBlueprint.Lib.N79_1RulStyTrn

/-!
# Step 1b of 79.1, `StayStep`: a stopped line stays on its side of a complete one

`Guest k T x y a b e`: `x` is a complete line, and only the times below `T` of the line `y` count. `y` starts on the side `e` of `x` and its offset is on the
right side of the one of `x`. `Guest.stay`: then `y` stays on the closed side `e` up to `T`. This is `Pair.above` of `N79_1RulOrdAbv`, for both sides and
without a condition on `y` after `T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulSty

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1RulOrd
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

structure Guest (k T : ℝ) (x y : Passage) (a b : ℂ) (e : Side) : Prop where
  fst : Line x a
  snd : Line y b
  start : 0 < -e.sign * (b.im - a.im)
  off : 0 < e.sign * (y.offset - x.offset)
  rule : ∀ s t, t < T → x.pos s = y.pos t → (x.pos s).re ≠ 0 → Contact k x y s t
  base : ∀ s t, t < T → x.pos s = y.pos t → (x.pos s).re = 0 → ¬ ∃ᶠ u in 𝓝[>] t, y.pos u ∈ far e x.pos
  thin : ∀ s u, s < u → ∃ r ∈ Ioo s u, (x.pos r).re ≠ 0

variable {k T : ℝ} {x y : Passage} {a b : ℂ} {e : Side}

namespace Guest

/-- **No common arc in the same direction**, as long as the second line is on its side. -/
theorem no_common (h : Guest k T x y a b e) {s u t v : ℝ} (hsu : s < u) (htv : t < v) (hvT : v ≤ T) (hup : ∀ w ≤ v, y.pos w ∈ closure (near e x.pos))
    (eq : x.piece s u = y.piece t v) : False := by
  obtain ⟨φ, c⟩ := N27_3.corr_of_piece_eq hsu htv h.fst.line.cont.continuousOn h.fst.line.inj.injOn h.snd.line.cont.continuousOn
    (fun w _ => h.snd.localArc w) eq
  obtain ⟨r, hr, hr0⟩ := h.thin s u hsu
  have hrI : r ∈ Icc s u := ⟨hr.1.le, hr.2.le⟩
  have hφr : t < φ r := by rw [← c.left]; exact c.mono ⟨le_rfl, hsu.le⟩ hrI hr.1
  have hφv : φ r ≤ v := (c.maps hsu.le hrI).2
  have hφT : φ r < T := lt_of_lt_of_le (by rw [← c.right]; exact c.mono hrI ⟨hsu.le, le_rfl⟩ hr.2) hvT
  have hc := N28_2.corr_sub c le_rfl hr.1.le hr.2.le
  rw [c.left] at hc
  have e1 : x.piece s r = y.piece t (φ r) :=
    N27_3.piece_eq_of_corr hr.1 hφr hc h.fst.line.cont.continuousOn h.snd.line.cont.continuousOn
  have hI : ∀ q : ℝ, q ∈ x.I := fun q => by rw [h.fst.I]; exact mem_univ q
  have hI' : ∀ q : ℝ, q ∈ y.I := fun q => by rw [h.snd.I]; exact mem_univ q
  obtain ⟨p, -, q, -, hp, hq, -, hag⟩ := (h.rule _ _ hφT (c.pos r hrI) hr0).1 ⟨s, hI s, t, hI' t, hr.1, hφr, e1⟩
  have h1 := hag r ⟨hp.le, le_rfl⟩ (φ r) ⟨hq.le, le_rfl⟩ (c.pos r hrI)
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
  obtain ⟨m, m1, m2⟩ := turns_side e h.fst.line h.snd.line hF h.fst.tail h.snd.tail h.start
  have k1 := m1 w r hwr
  have k2 := m2 (φ w) (φ r) hφw (fun z hz => hup z (hz.trans hφv)) ⟨r, c.pos r hrI⟩
  have hpos : ∀ {z : ℂ}, z.im = 0 → 0 < z.re → Flattening.halfArg e z = 0 := fun h1 h2 => by
    cases e
    · exact N29_13Fin.hf_pos .right h1 h2
    · exact N29_13Fin.hf_pos .left h1 h2
  rw [← c.pos w hwI, ← c.pos r hrI, hpos (by rw [Complex.sub_im, hF.real, hF.real, sub_zero])
    (by rw [Complex.sub_re]; exact sub_pos.2 (hF.mono hwr)), zero_add] at k2
  rw [← h.fst.arg] at k1
  rw [← h.snd.arg] at k2
  have k3 : x.arg w r = y.arg (φ w) (φ r) := by linarith
  simp only [k3] at key
  have h7 : y.offset - x.offset = 0 := by linarith
  have h8 := h.off
  rw [h7, mul_zero] at h8
  exact lt_irrefl _ h8

/-- **No common arc in opposite directions.** -/
theorem no_reversed (h : Guest k T x y a b e) {s u t v : ℝ} (hsu : s < u) (hvt : v < t) (htT : t < T) (eq : x.piece s u = y.piece t v) : False := by
  let y' : Passage := { y with pos := fun r => y.pos (-r) }
  have he : ∀ p q : ℝ, y'.piece (-p) (-q) = y.piece p q := fun p q => by
    show Curve.ofFun (fun r => pt (y.pos (-(-p + (-q - -p) * r)))) = Curve.ofFun fun r => pt (y.pos (p + (q - p) * r))
    congr 1; funext r; congr 2; ring
  have hyc : Continuous y'.pos := h.snd.line.cont.comp continuous_neg
  obtain ⟨φ, c⟩ := N27_3.corr_of_piece_eq (a := y') (b := x) (neg_lt_neg hvt) hsu hyc.continuousOn
    (fun p _ q _ hpq => neg_injective (h.snd.line.inj hpq)) h.fst.line.cont.continuousOn (fun w _ => h.fst.localArc w) ((he t v).trans eq.symm)
  obtain ⟨r, hr, hr0⟩ := h.thin s u hsu
  obtain ⟨w, hw, rfl⟩ := c.onto ⟨hr.1.le, hr.2.le⟩
  have hwv : w < -v := lt_of_le_of_ne hw.2 fun h1 => hr.2.ne (by rw [h1, c.right])
  have hc := N28_2.corr_sub c hw.1 hwv.le le_rfl
  rw [c.right] at hc
  have e1 := N27_3.piece_eq_of_corr hwv hr.2 hc hyc.continuousOn h.fst.line.cont.continuousOn
  have hpos : x.pos (φ w) = y.pos (-w) := (c.pos w hw).symm
  have e2 := he (-w) v
  rw [neg_neg] at e2
  exact (h.rule _ _ (by linarith [hw.1]) hpos hr0).2.2 ⟨u, v, hr.2, by linarith, e1.symm.trans e2⟩

/-- **At a contact off the inner edge the second line stays on its side.** -/
theorem stays (h : Guest k T x y a b e) {s t : ℝ} (htT : t < T) (eq : x.pos s = y.pos t) (h0 : (x.pos s).re ≠ 0)
    (hup : ∀ w ≤ t, y.pos w ∈ closure (near e x.pos)) : ¬ ∃ᶠ u in 𝓝[>] t, y.pos u ∈ far e x.pos := by
  intro hfr
  obtain ⟨c1, c2, c3⟩ := h.rule _ _ htT eq h0
  have hs : ¬ x.sameIn y s t := by
    rintro ⟨u, -, v, -, hu, hv, he⟩
    exact h.no_common hu hv htT.le hup he
  obtain ⟨F, hF⟩ := exists_global h.fst.line
  obtain ⟨m, m1, m2⟩ := turns_side e h.fst.line h.snd.line hF h.fst.tail h.snd.tail h.start
  obtain ⟨r1, r2, r3⟩ := N27_3Fin.recentre hF.lift (hF.real s)
  let G : Flattening := ⟨F.F.trans (Homeomorph.addRight (-F.F (x.pos s))), F.L⟩
  have hG : ∀ z, G.F z = F.F z - F.F (x.pos s) := fun z => by show F.F z + -F.F (x.pos s) = _; ring
  have hh : ∀ u, G.height e y u = -e.sign * (F.F (y.pos u)).im := fun u => by
    show -e.sign * (G.F (y.pos u)).im = _
    rw [show (G.F (y.pos u)).im = (F.F (y.pos u)).im from r2 _]
  have hstr : G.straight x s := by
    refine ⟨r1, by rw [hG, sub_self], univ, univ_mem, fun p _ q _ hpq => ?_, fun q _ => ?_⟩
    · show (G.F (x.pos p)).re < (G.F (x.pos q)).re
      rw [show (G.F (x.pos p)).re = _ from r3 _, show (G.F (x.pos q)).re = _ from r3 _]
      exact sub_lt_sub_right (hF.mono hpq) _
    · rw [show (G.F (x.pos q)).im = _ from r2 _]; exact hF.real q
  have hsgn : -e.sign ≠ 0 := by cases e <;> simp [Side.sign]
  have hfrom : G.fromSide e y t := by
    refine ⟨?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with u hu
      rw [hh]; exact closed_near hF (hup u (le_of_lt hu))
    · intro hn
      obtain ⟨v, hv, hvn⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hn
      have hv : v < t := hv
      obtain ⟨w, hvw, hwt⟩ := exists_between hv
      have hr : ∀ z ∈ Icc w t, y.pos z ∈ range x.pos := fun z hz => by
        rcases hz.2.eq_or_lt with rfl | hzt
        · exact ⟨s, eq⟩
        · have h1 : ¬ 0 < G.height e y z := hvn ⟨hvw.trans_le hz.1, hzt⟩
          rw [hh] at h1
          exact (hF.mem_range h.fst.line).1 ((mul_eq_zero.1 (le_antisymm (not_lt.1 h1) (closed_near hF (hup z hz.2)))).resolve_left hsgn)
      obtain ⟨p, q, hq, -, h2⟩ := piece_of_range h.fst.line h.snd.line hwt hr
      obtain rfl : q = s := h.fst.line.inj (hq.trans eq.symm)
      rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact h.no_common h2 hwt htT.le hup h3
      · exact h.no_reversed h2 hwt htT h3
  have hbr : G.branches e x y s t m m := by
    refine ⟨?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with u hu
      show x.arg s u + F.L (x.pos s) (x.pos u) = _
      rw [h.fst.arg]; exact m1 s u hu
    · filter_upwards [self_mem_nhdsWithin] with u hu
      show y.arg u t + F.L (y.pos u) (y.pos t) = Flattening.halfArg e (-G.F (y.pos u)) + _
      rw [h.snd.arg, m2 u t hu hup ⟨s, eq⟩, hG, eq, neg_sub]
  have hsig : x.signed y k s t e (y.offset - x.offset) :=
    ⟨⟨h.fst.localArc s, h.snd.localArc t, eq⟩, G, hstr, hfrom, m, m, hbr, by simp⟩
  obtain ⟨-, r, -⟩ := c2 hs
  obtain ⟨-, -, -, -, h5⟩ := r _ _ hsig
  obtain ⟨⟨-, f, hf, hev⟩, -⟩ := h5.1 h.off
  obtain ⟨W, hW, hside⟩ := N29_1.oriented_sides_of_turn h.fst.line (N29_1.straightChart hf) f.F.continuous isOpen_univ (mem_univ _)
    (K := f.L) (by simpa using hf.1.1) fun u hu v hv huv => (hf.1.2 u hu v hv huv).1
  have hWt : ∀ᶠ u in 𝓝 t, y.pos u ∈ W := h.snd.line.cont.continuousAt (by rw [← eq]; exact hW)
  obtain ⟨u, hu, h6, h7⟩ := (hfr.and_eventually ((hev.and hWt).filter_mono nhdsWithin_le_nhds)).exists
  have h9 : f.height e y u = -e.sign * (f.F (y.pos u)).im := rfl
  rw [h9] at h6
  cases e
  · have h8 := (hside _ h7).2.2 hu
    simp only [Side.sign] at h6; linarith
  · have h8 := (hside _ h7).1.2 hu
    simp only [Side.sign] at h6; linarith

/-- **The second line stays on its side** up to the time `T`. -/
theorem stay (h : Guest k T x y a b e) {t : ℝ} (htT : t < T) : y.pos t ∉ far e x.pos := by
  intro ht
  obtain ⟨F, hF⟩ := exists_global h.fst.line
  have hcm : Continuous fun z => -e.sign * (F.F z).im := continuous_const.mul (Complex.continuous_im.comp F.F.continuous)
  have hD : IsOpen (far e x.pos) := by
    have : far e x.pos = {z | -e.sign * (F.F z).im < 0} := ext fun z => far_iff hF
    rw [this]; exact isOpen_lt hcm continuous_const
  set S : Set ℝ := {t | y.pos t ∈ far e x.pos} with hS
  have hSo : IsOpen S := hD.preimage h.snd.line.cont
  have hneg : ∀ u < 0, u ∉ S := fun u hu => (mem_near h.fst.line).1 <| subset_closure <| tail_near e h.fst.tail h.fst.line
    (by rw [h.snd.tail.re_neg hu]; exact hu) (by rw [h.snd.tail.left u hu]; simpa using h.start)
  have hb : BddBelow S := ⟨0, fun u hu => not_lt.1 fun h1 => hneg u h1 hu⟩
  have hne : S.Nonempty := ⟨t, ht⟩
  set τ := sInf S with hτ
  have hτT : τ < T := (csInf_le hb ht).trans_lt htT
  have hlow : ∀ w < τ, w ∉ S := fun w hw h1 => absurd (csInf_le hb h1) (not_le.2 hw)
  have hτS : τ ∉ S := fun h1 => by
    obtain ⟨ε, hε, hb'⟩ := Metric.isOpen_iff.1 hSo τ h1
    exact hlow (τ - ε/2) (by linarith) (hb' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
  have hup : ∀ w ≤ τ, y.pos w ∈ closure (near e x.pos) := fun w hw => by
    rw [mem_near h.fst.line]
    rcases hw.eq_or_lt with rfl | hw
    · exact hτS
    · exact hlow w hw
  have hfr : ∃ᶠ u in 𝓝[>] τ, y.pos u ∈ far e x.pos := by
    intro hn
    obtain ⟨v, hv, hvn⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hn
    obtain ⟨w, hw, hwv⟩ := (csInf_lt_iff hb hne).1 (show sInf S < v from hv)
    have h1 : τ < w := lt_of_le_of_ne (csInf_le hb hw) fun h2 => hτS (h2 ▸ hw)
    exact hvn ⟨h1, hwv⟩ hw
  have hrange : y.pos τ ∈ range x.pos := by
    refine (hF.mem_range h.fst.line).1 ?_
    by_contra h1
    have h2 : 0 < -e.sign * (F.F (y.pos τ)).im := lt_of_le_of_ne (closed_near hF (hup τ le_rfl)) fun h3 =>
      h1 ((mul_eq_zero.1 h3.symm).resolve_left (by cases e <;> simp [Side.sign]))
    have h3 : ∀ᶠ u in 𝓝 τ, 0 < -e.sign * (F.F (y.pos u)).im := (hcm.comp h.snd.line.cont).continuousAt.eventually (lt_mem_nhds h2)
    obtain ⟨u, hu, h4⟩ := (hfr.and_eventually (h3.filter_mono nhdsWithin_le_nhds)).exists
    exact lt_asymm h4 ((far_iff hF).1 hu)
  obtain ⟨s, eq⟩ := hrange
  by_cases h0 : (x.pos s).re = 0
  · exact h.base s τ hτT eq h0 hfr
  · exact h.stays hτT eq h0 hup hfr

end Guest

end IGBlueprint.Lib.N79_1RulSty
