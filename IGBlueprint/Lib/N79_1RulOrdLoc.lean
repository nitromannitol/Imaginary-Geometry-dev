import IGBlueprint.Lib.N79_1RulOrdTrn
import IGBlueprint.Lib.N79_1RulOrdPts
import IGBlueprint.Lib.N27_3_Extend
import IGBlueprint.Lib.N28_2RideCorr
import IGBlueprint.Lib.N27_5NearSelection
import IGBlueprint.Lib.N29_5FinOrd

/-!
# Step 1b of 79.1, `OrderStep`: from the local rule at contacts to the order of two lines

`Pair k M x y`: two lines with normalized secants, `y` starts above `x` and has the smaller offset. In the open slab they obey the local rule
(`Contact`), on the left edge `y` does not leave the closed upper side of `x`, and they do not meet at or beyond the right edge.
`Pair.above`: then `y` stays on the closed upper side of `x`. `Pair.not_shared`: they have no common arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulOrd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)

/-- A line with normalized secants. -/
structure Line (x : Passage) (a : ℂ) : Prop where
  I : x.I = univ
  line : ProperLine x.pos
  arg : x.arg = logSecants univ x.pos
  tail : Tail x.pos a

structure Pair (k M : ℝ) (x y : Passage) (a b : ℂ) : Prop where
  fst : Line x a
  snd : Line y b
  start : a.im < b.im
  off : y.offset < x.offset
  rule : ∀ s t, x.pos s = y.pos t → (x.pos s).re ∈ Ioo 0 M → Contact k x y s t
  base : ∀ s t, x.pos s = y.pos t → (x.pos s).re = 0 → (∀ v ≤ t, y.pos v ∈ closure (upSet x.pos)) →
    ¬ ∃ᶠ u in 𝓝[>] t, y.pos u ∈ downSet x.pos
  edge : ∀ s t, x.pos s = y.pos t → (x.pos s).re < M
  thin : ∀ s u, s < u → ∃ r ∈ Ioo s u, (x.pos r).re ≠ 0

variable {k M : ℝ} {x y : Passage} {a b : ℂ}

theorem Line.localArc (h : Line x a) (s : ℝ) : x.localArc s :=
  N29_1.localArc_of_logSecants h.I h.line (by rw [h.arg, h.I]) s

namespace Pair

theorem re_nonneg (h : Pair k M x y a b) {s t : ℝ} (e : x.pos s = y.pos t) : 0 ≤ (x.pos s).re := by
  by_contra hn
  push Not at hn
  have hs : s < 0 := by by_contra h1; exact absurd (h.fst.tail.right s (not_lt.1 h1)) (not_le.2 hn)
  have ht : t < 0 := by by_contra h1; exact absurd (h.snd.tail.right t (not_lt.1 h1)) (not_le.2 (e ▸ hn))
  rw [h.fst.tail.left s hs, h.snd.tail.left t ht] at e
  have := congrArg Complex.im e
  simp at this
  exact h.start.ne this

theorem contact (h : Pair k M x y a b) {s t : ℝ} (e : x.pos s = y.pos t) (h0 : (x.pos s).re ≠ 0) : Contact k x y s t :=
  h.rule s t e ⟨lt_of_le_of_ne (h.re_nonneg e) (Ne.symm h0), h.edge s t e⟩

/-- **No common arc in the same direction**, as long as the second line is above. -/
theorem no_common (h : Pair k M x y a b) {s u t v : ℝ} (hsu : s < u) (htv : t < v) (hup : ∀ w ≤ v, y.pos w ∈ closure (upSet x.pos))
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
  obtain ⟨p, -, q, -, hp, hq, -, hag⟩ := (h.contact (c.pos r hrI) hr0).1 ⟨s, hI s, t, hI' t, hr.1, hφr, e1⟩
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
theorem no_reversed (h : Pair k M x y a b) {s u t v : ℝ} (hsu : s < u) (hvt : v < t) (e : x.piece s u = y.piece t v) : False := by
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
  exact (h.contact hpos hr0).2.2 ⟨u, v, hr.2, by linarith, e1.symm.trans e2⟩

end Pair

end IGBlueprint.Lib.N79_1RulOrd
