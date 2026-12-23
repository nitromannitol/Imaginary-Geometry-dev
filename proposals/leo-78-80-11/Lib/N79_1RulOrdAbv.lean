import IGBlueprint.Lib.N79_1RulOrdLoc
import IGBlueprint.Lib.N29_1Capacity
import IGBlueprint.Lib.N29_1Z
import IGBlueprint.S77OrderedData

/-!
# Step 1b of 79.1, `OrderStep`: a line with a smaller offset which starts above stays above

`Pair.above`: at the first time at which `y` would go below `x` there is a contact. In the slab the signed gap is `x.offset - y.offset > 0`
on the left side, so by the rule `y` stays on the left of `x` near the contact. `Pair.lower`, `Pair.not_shared`: the two conclusions which
`AnnularCut.ordered` needs.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulOrd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)

variable {k M : ℝ} {x y : Passage} {a b : ℂ}

/-- The passage run backwards. -/
def back (y : Passage) : Passage := { y with pos := fun r => y.pos (-r) }

theorem back_piece (y : Passage) (p q : ℝ) : (back y).piece (-p) (-q) = y.piece p q := by
  show Curve.ofFun (fun r => pt (y.pos (-(-p + (-q - -p) * r)))) = Curve.ofFun fun r => pt (y.pos (p + (q - p) * r))
  congr 1; funext r; congr 2; ring

/-- If an arc of `y` runs on the line `x`, then it is an arc of `x`, in one of the two directions. -/
theorem piece_of_range (hx : ProperLine x.pos) (hy : ProperLine y.pos) {v t : ℝ} (hvt : v < t) (h : ∀ w ∈ Icc v t, y.pos w ∈ range x.pos) :
    ∃ r s, x.pos s = y.pos t ∧ x.pos r = y.pos v ∧ (r < s ∧ x.piece r s = y.piece v t ∨ s < r ∧ x.piece s r = y.piece t v) := by
  set φ : ℝ → ℝ := fun w => Function.invFun x.pos (y.pos w) with hφ
  have hpos : ∀ w ∈ Icc v t, x.pos (φ w) = y.pos w := fun w hw => Function.invFun_eq (h w hw)
  have hc : ContinuousOn φ (Icc v t) := (N29_1.continuousOn_time hx).comp hy.cont.continuousOn h
  have hi : InjOn φ (Icc v t) := fun p hp q hq hpq => hy.inj (by rw [← hpos p hp, ← hpos q hq, hpq])
  have hv : v ∈ Icc v t := ⟨le_rfl, hvt.le⟩
  have ht : t ∈ Icc v t := ⟨hvt.le, le_rfl⟩
  refine ⟨φ v, φ t, hpos t ht, hpos v hv, ?_⟩
  rcases hc.strictMonoOn_of_injOn_Icc' hvt.le hi with hm | hm
  · have h1 := hm hv ht hvt
    refine Or.inl ⟨h1, (N27_3.piece_eq_of_corr hvt h1 ⟨hm, hc, rfl, rfl, ?_, fun w hw => (hpos w hw).symm⟩ hy.cont.continuousOn
      hx.cont.continuousOn).symm⟩
    exact intermediate_value_Icc hvt.le hc
  · have h1 := hm hv ht hvt
    refine Or.inr ⟨h1, ?_⟩
    have hbc : Continuous (back y).pos := hy.cont.comp continuous_neg
    have hmem : ∀ w ∈ Icc (-t) (-v), -w ∈ Icc v t := fun w hw => ⟨by linarith [hw.2], by linarith [hw.1]⟩
    have h2 : N27_3.Corr (back y) x (-t) (-v) (φ t) (φ v) (fun w => φ (-w)) := by
      have hc' : ContinuousOn (fun w => φ (-w)) (Icc (-t) (-v)) := hc.comp continuous_neg.continuousOn hmem
      refine ⟨fun p hp q hq hpq => hm (hmem q hq) (hmem p hp) (neg_lt_neg hpq), hc', by simp, by simp, ?_, fun w hw => (hpos _ (hmem w hw)).symm⟩
      have := intermediate_value_Icc (neg_le_neg hvt.le) hc'
      simp only [neg_neg] at this
      exact this
    have h3 := N27_3.piece_eq_of_corr (neg_lt_neg hvt) h1 h2 hbc.continuousOn hx.cont.continuousOn
    rw [← h3, back_piece]

namespace Pair

/-- **At a contact in the slab the upper line stays on its side.** -/
theorem stays (h : Pair k M x y a b) {s t : ℝ} (e : x.pos s = y.pos t) (h0 : (x.pos s).re ≠ 0)
    (hup : ∀ w ≤ t, y.pos w ∈ closure (upSet x.pos)) : ¬ ∃ᶠ u in 𝓝[>] t, y.pos u ∈ downSet x.pos := by
  intro hfr
  obtain ⟨c1, c2, c3⟩ := h.contact e h0
  have hs : ¬ x.sameIn y s t := by
    rintro ⟨u, -, v, -, hu, hv, he⟩
    exact h.no_common hu hv hup he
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
      obtain ⟨p, q, hq, -, h2⟩ := piece_of_range h.fst.line h.snd.line hwt hr
      obtain rfl : q = s := h.fst.line.inj (hq.trans e.symm)
      rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact h.no_common h2 hwt hup h3
      · exact h.no_reversed h2 hwt h3
  have hbr : G.branches .left x y s t m m := by
    refine ⟨?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with u hu
      show x.arg s u + F.L (x.pos s) (x.pos u) = _
      rw [h.fst.arg]; exact m1 s u hu
    · filter_upwards [self_mem_nhdsWithin] with u hu
      show y.arg u t + F.L (y.pos u) (y.pos t) = low (-G.F (y.pos u)) + _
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
theorem above (h : Pair k M x y a b) (t : ℝ) : y.pos t ∉ downSet x.pos := by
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
  by_cases h0 : (x.pos s).re = 0
  · exact h.base s τ e h0 hup hfr
  · exact h.stays e h0 hup hfr

theorem lower (h : Pair k M x y a b) : x.lower y := by
  have h1 : range y.pos ⊆ closure (upSet x.pos) := by
    rintro _ ⟨t, rfl⟩; exact (N29_5Fin.mem_closure_upSet h.fst.line).2 (h.above t)
  have h2 := N29_5Fin.below_of_up h.fst.line h.snd.line h1
  refine ⟨h2.1, h2.2, ?_, h1⟩
  rintro _ ⟨t, rfl⟩
  exact (N29_5Fin.mem_closure_downSet h.snd.line).2 (h2.down h.fst.line t)

theorem not_shared (h : Pair k M x y a b) : ¬ x.sharedAny y := by
  rintro ⟨s, -, u, -, t, -, v, -, hsu, htv, e⟩
  rcases lt_or_gt_of_ne htv with h1 | h1
  · exact h.no_common hsu h1 (fun w _ => (N29_5Fin.mem_closure_upSet h.fst.line).2 (h.above w)) e
  · exact h.no_reversed hsu h1 e

end Pair

end IGBlueprint.Lib.N79_1RulOrd
