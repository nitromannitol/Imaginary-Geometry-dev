import IGBlueprint.Lib.N78_MvcEvt
import IGBlueprint.Lib.N78_MvcUnm
import IGBlueprint.Lib.N78_MshTop

/-!
# Node 78.1, `ContSidesStep`: the word of the slit on the near bank, and the good chords

`near_word`: between the seam and the chosen corner the word of the slit has no mark, weight sum `0` and the height `-lam` (right corner) or `lam` (left corner).
`ae_good`: almost surely the chord of the slit is simple, meets the far corner at most at its end, does not meet the near bank, and the explicit mean
has the values of `PathWideStep'`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Mva
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N5_2Fin (limL limR limL_eq limR_eq word_marks word_heights)

variable {q : ℝ} {w : Word} {z : ℂ}

/-- The value of the word on the near bank. -/
theorem near_word (hq : flowing q) {h : HField} (S : Slit (arr q w z h).stem z (arr q w z h).x (arr q w z h).port (arr q w z h).seam)
    (hG : Goes (arr q w z h)) {t : ℝ} (ht : t ∈ uIoo (off q w z h).1 0) :
    t ∉ (contWord q w z h).marks ∧ (contWord q w z h).heights q t = -(arr q w z h).chosen.sign * lam q ∧
      0 < (arr q w z h).chosen.opp.sign * t ∧ (contWord q w z h).cum (arr q w z h).chosen.opp |t| = 0 := by
  set a := arr q w z h with ha
  have hl := N62_7Fin.lam_pos hq
  have hv : a.slitData.valid := N62_7Fin.slit_valid S (N7_1H.stepsOf_valid q w)
  have hmid : a.corners.1 < a.seam ∧ a.seam < a.corners.2 := S.mid
  have hin : ∀ y, a.corners.1 < y → y < a.corners.2 → a.slitData.value y = arriveHeight q a.index (if y < a.seam then .left else .right) := fun y h1 h2 => by
    show (if y < a.corners.1 ∨ a.corners.2 < y then _ else _) = _
    rw [ite_eq_right (not_or.2 ⟨not_lt.2 h1.le, not_lt.2 h2.le⟩)]; rfl
  obtain ⟨-, hn, hx⟩ := hG
  have ht : t ∈ uIoo (a.seam - a.port a.chosen) 0 := ht
  -- the word from a constant value near the point
  have key : ∀ v : ℝ, t ≠ 0 → (∀ᶠ u in 𝓝 (t + a.port a.chosen), a.slitData.value u = v) →
      t ∉ (contWord q w z h).marks ∧ (contWord q w z h).heights q t = v := fun v h0 h4 => by
    have hL := limL_eq (nhdsWithin_le_nhds h4)
    have hR := limR_eq (nhdsWithin_le_nhds h4)
    have hnm : t ∉ (a.slitData.word q (a.port a.chosen) 0).marks := by
      rw [word_marks hv, not_or, not_not]
      exact ⟨h0, hL.trans hR.symm⟩
    exact ⟨hnm, (word_heights hq.1 hv (a.port a.chosen) 0 (y := t) hnm).trans (by rw [hR, zero_mul, add_zero])⟩
  have hord : (contWord q w z h).ordered := N5_2.word_ordered _ _ _ _
  by_cases hi : a.index ≤ 0
  · have hc : a.chosen = .right := ite_eq_left hi
    have h0 : a.index = 0 := by
      have : a.turns = (-a.index).toNat := ite_eq_left hi
      omega
    rw [hc] at ht key ⊢
    have ht : t ∈ uIoo (a.seam - a.corners.2) 0 := ht
    rw [uIoo_of_lt (by linarith)] at ht
    obtain ⟨k1, k2⟩ := key (-lam q) ht.2.ne (by
      filter_upwards [Ioo_mem_nhds (show a.seam < t + a.corners.2 by linarith [ht.1]) (show t + a.corners.2 < a.corners.2 by linarith [ht.2])] with y hy
      rw [hin y (hmid.1.trans hy.1) hy.2, ite_eq_right (not_lt.2 hy.1.le), h0]
      show -lam q + ((0:ℤ):ℝ) * period q = _
      simp)
    refine ⟨k1, by rw [k2]; show _ = -(1 : ℝ) * _; ring, by show 0 < (-1 : ℝ) * t; linarith [ht.2], ?_⟩
    rw [N14_1.heights_of_unmarked_cum hord q k1, ite_eq_left ht.2] at k2
    show (contWord q w z h).cum .left |t| = 0
    have h5 : lam q * (contWord q w z h).cum .left |t| = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_left hl.ne'
  · have hc : a.chosen = .left := ite_eq_right hi
    have h0 : a.index = 1 := by
      have : a.turns = (a.index - 1).toNat := ite_eq_right hi
      omega
    rw [hc] at ht key ⊢
    have ht : t ∈ uIoo (a.seam - a.corners.1) 0 := ht
    rw [uIoo_of_gt (by linarith)] at ht
    obtain ⟨k1, k2⟩ := key (lam q) ht.1.ne' (by
      filter_upwards [Ioo_mem_nhds (show a.corners.1 < t + a.corners.1 by linarith [ht.1]) (show t + a.corners.1 < a.seam by linarith [ht.2])] with y hy
      rw [hin y hy.1 (hy.2.trans hmid.2), ite_eq_left hy.2, h0]
      show lam q - period q + ((1:ℤ):ℝ) * period q = _
      push_cast; ring)
    refine ⟨k1, by rw [k2]; show _ = -(-1 : ℝ) * _; ring, by show 0 < (1 : ℝ) * t; linarith [ht.1], ?_⟩
    rw [N14_1.heights_of_unmarked_cum hord q k1, ite_eq_right (not_lt.2 ht.1.le)] at k2
    show (contWord q w z h).cum .right |t| = 0
    have h5 : lam q * (contWord q w z h).cum .right |t| = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_left hl.ne'

/-- What the chord of the slit does. -/
structure Good (q : ℝ) (v : Word) (c : Curve) (o : ℝ × ℝ) : Prop where
  inn : Inn c
  far : realPt o.2 ∈ c.trace → c.finish = realPt o.2
  near : ∀ t ∈ uIoo o.1 0, realPt t ∉ c.trace
  wide : WideGood q v c

/-- **Almost every chord of the slit is good.** -/
theorem ae_good (hW : PathWideStep') (hq : flowing q) (hw : w.legal) (hz : z ∈ H) :
    ∀ᵐ h ∂w.field q, Goes (arr q w z h) → Good q (contWord q w z h) (chd q w z h) (off q w z h) := by
  obtain ⟨A, hA, hA1, hA2⟩ := hW q hq
  have hk : ordinary q := ⟨hq.1, hq.2.le⟩
  have hav : avoid q ≤ 0 := by unfold avoid; linarith [hq.2]
  let B : Set ((Word × Curve) × (ℝ × ℝ)) := {x | x.1 ∈ A ∧ Inn x.1.2 ∧ (realPt x.2.2 ∈ x.1.2.trace → x.1.2.finish = realPt x.2.2) ∧
    ∀ t ∈ uIoo x.2.1 0, realPt t ∉ x.1.2.trace}
  have hB : UMeas B := by
    have h1 : Measurable fun x : (Word × Curve) × (ℝ × ℝ) => x.1.2 := measurable_snd.comp measurable_fst
    exact (hA.pre measurable_fst).inter (.of ((h1 meas_inn).inter (((h1.prodMk (measurable_snd.comp measurable_snd)) meas_far).inter
      ((h1.prodMk (measurable_fst.comp measurable_snd)) meas_near))))
  have h1 := ae_ev hq hw hz hB fun h₀ hG S => by
    obtain ⟨r1, r2⟩ := corner_word hq hw S hG
    obtain ⟨o1, o2⟩ := N78_Msh.offsets S (arr q w z h₀).chosen
    set v := contWord q w z h₀
    set s := (arr q w z h₀).chosen
    have o1 : 0 < s.opp.sign * (off q w z h₀).1 := o1
    have o2 : (off q w z h₀).2 ≠ 0 := o2
    have hne : (off q w z h₀).1 ≠ 0 := fun h => by rw [h, mul_zero] at o1; exact lt_irrefl _ o1
    have hJ : OpenReading v s.opp (uIoo (off q w z h₀).1 0) 0 :=
      ⟨isOpen_Ioo, ⟨nonempty_Ioo.2 (min_lt_max.2 hne), isPreconnected_Ioo⟩, fun y hy => (near_word hq S hG hy).2.2.1,
        fun y hy => (near_word hq S hG hy).2.2.2⟩
    have f1 := (N7_4Fin.ae_chordal hq.1 r1.1 (Q := fun c => realPt (off q w z h₀).2 ∈ c.trace → c.finish = realPt (off q w z h₀).2)).1
      (N79_1RulMrk.ae_point hk r1 o2)
    have f2 := (N7_4Fin.ae_chordal hq.1 r1.1 (Q := fun c => Disjoint c.realTrace (uIoo (off q w z h₀).1 0))).1
      (N5_1Full.n5_1_full q v s.opp _ 0 hk r1 hJ hav)
    filter_upwards [hA1 v r1, ae_inn hq r1 r2, f1, f2] with h a1 a2 a3 a4
    exact ⟨a1, a2, a3, fun t ht h => disjoint_left.1 a4 h ht⟩
  filter_upwards [h1, fibres (w := w) hq hz] with h a F hG
  obtain ⟨a1, a2, a3, a4⟩ := a hG
  exact ⟨a2, a3, a4, hA2 _ _ (corner_word hq hw (F.goes hG).1 hG).1 a1⟩

/-- The value of the mean on the near bank. -/
theorem Good.lim (hq : flowing q) {h : HField} (S : Slit (arr q w z h).stem z (arr q w z h).x (arr q w z h).port (arr q w z h).seam)
    (hG : Goes (arr q w z h)) (g : Good q (contWord q w z h) (chd q w z h) (off q w z h)) {t : ℝ} (ht : t ∈ uIoo (off q w z h).1 0) :
    Tendsto (flowMean q (contWord q w z h) (chd q w z h)) (𝓝[H] (t : ℂ)) (𝓝 (-(arr q w z h).chosen.sign * lam q)) := by
  obtain ⟨n1, n2, -⟩ := near_word hq S hG ht
  have h1 : (t : ℂ) ∉ closure (chd q w z h).finiteTrace := by
    rw [(ChartChoice.isClosed_finiteTrace _).closure_eq]
    exact g.near t ht
  have h2 := (N37_3.mean_spec q (contWord q w z h)).2.2 t n1
  have h3 := (g.wide.wall t h1).add h2
  rw [zero_add, n2] at h3
  exact h3.congr fun u => by ring

end IGBlueprint.Lib.N78_Mvc
