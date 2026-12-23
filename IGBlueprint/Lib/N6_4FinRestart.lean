import IGBlueprint.Lib.N6_4FinStage

/-!
# Node 6.4: the restart at the first visit of the far part

`restart_far`: given the path up to the first visit of `far j`, the remaining path of the chord of a
legal word is the chart image of the chord of the reworded word of a fine stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint InteractingSLE MartChar.RealFlow IGBlueprint.Lib.StrongMarkov

/-- The first visit of the far part. -/
def farStop (j : ℝ) : PrefixStop := N4_6ClosedHit.closedHit (far j)

theorem farStop_valid (j : ℝ) : (farStop j).Valid := N4_6ClosedHit.closedHit_valid (isClosed_far j)

theorem c0_far {j : ℝ} (hj : 0 < j) : c0 ∉ (farStop j).hits := by
  intro h
  refine h ?_
  rw [trace_c0, disjoint_singleton_left]
  intro h0
  have h1 : realPt 0 ∈ far j := by simpa [realPt] using h0
  exact absurd (real_far.1 h1) (not_le.2 hj)

/-- A remaining law read off a fine stopped stage. -/
def Reads (k : ℝ) (w : Word) (j : ℝ) (y : Curve) (ν : Measure Curve) : Prop :=
  ∃ (a : Stage) (t : ℝ≥0), Fine w a ∧ Stops a t j ∧ a.segment t = y ∧
    ν = (chordal k (a.reword w t)).map fun x => x.map (a.zipChart t)

theorem reword_congr {w : Word} {a a' : Stage} (ha : Fine w a) (ha' : Fine w a') {t t' : ℝ≥0}
    (ht : 0 < t) (ht' : 0 < t') (h : a.segment t = a'.segment t') :
    a.reword w t = a'.reword w t' := by
  obtain ⟨rfl, hE⟩ := driver_eq_of_segment ha.good ha'.good ht ht' h
  have hW := continuous_realDriver ha'.good
  have hend : a.toDrive.realDriver t = a'.toDrive.realDriver t := hE ⟨t.coe_nonneg, le_rfl⟩
  have e1 : (a.reword w t).left = (a'.reword w t).left := by
    rw [reword_left ha, reword_left ha']
    refine List.map_congr_left fun p _ => ?_
    unfold posL
    rw [hend, Sec7.Lemma71B.rightImg_congr (w' := fun s => -a'.toDrive.realDriver s) hW.neg
      t.coe_nonneg (fun r hr => congrArg Neg.neg (hE hr)) (-p.1)]
  have e2 : (a.reword w t).right = (a'.reword w t).right := by
    rw [reword_right ha, reword_right ha']
    refine List.map_congr_left fun p _ => ?_
    unfold posR
    rw [hend, Sec7.Lemma71B.rightImg_congr hW t.coe_nonneg hE p.1]
  exact congrArg₂ Word.mk e1 e2

/-- **A live path of a fine stage stops at its hitting time.** -/
theorem stops_hit {j : ℝ} (hj : 0 < j) {a : Stage} (ha : a ∈ GoodSt)
    (hp : a.path ∈ (farStop j).live) : Stops a (hitE (farStop j) a).toNNReal j := by
  have hS := farStop_valid j
  have hpos : 0 < (hitE (farStop j) a).toNNReal :=
    ENNReal.toNNReal_pos (hitE_ne_zero hS (c0_far hj) ha) (hitE_lt_top hS ha hp).ne
  set t := (hitE (farStop j) a).toNNReal with ht
  have hcoe : hitE (farStop j) a = t := (ENNReal.coe_toNNReal (hitE_lt_top hS ha hp).ne).symm
  have hoff : ∀ u < t, pt (a.η u) ∉ far j := by
    intro u hu hf
    rcases eq_or_ne u 0 with rfl | h0
    · rw [ha.1.1.1] at hf
      have h1 : realPt 0 ∈ far j := by simpa [realPt] using hf
      exact absurd (real_far.1 h1) (not_le.2 hj)
    · have hu0 := pos_iff_ne_zero.2 h0
      have h1 : a.segment u ∈ (farStop j).hits := by
        refine not_disjoint_iff.2 ⟨pt (a.η u), ?_, hf⟩
        rw [trace_segment ha hu0]
        exact ⟨_, ⟨u, ⟨zero_le, le_rfl⟩, rfl⟩, rfl⟩
      have h2 := (hitE_le_iff hS ha u).2 h1
      rw [hcoe] at h2
      exact absurd (ENNReal.coe_le_coe.1 h2) (not_le.2 hu)
  refine ⟨hpos, ?_, hoff⟩
  have h1 := segment_hitE hS ha hp
  rw [← ht] at h1
  have h2 : pt (a.η t) ∈ far j := by
    rw [← finish_segment ha hpos, h1]
    show (a.path.part 0 (a.path.firstTime (far j))).finish ∈ far j
    rw [N1_1J.part_finish]
    exact N4_6ClosedHit.first_hits (isClosed_far j) hp.1
  rcases h2 with h2 | ⟨x, hx, h2⟩
  · exact absurd h2 (OnePoint.coe_ne_infty _)
  · exact ⟨x, hx, (OnePoint.coe_injective h2).symm⟩

/-- **The restart at the first visit of the far part.** -/
theorem restart_far {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) {j : ℝ} (hj : 0 < j) :
    IGBlueprint.Conditional ((chordal k w).restrict (farStop j).live) (farStop j).cut
      (farStop j).tail (Reads k w j) := by
  set S := farStop j with hSdef
  have hS : S.Valid := farStop_valid j
  have hfine := ae_fine hk hw
  have hgood : ∀ᵐ a ∂stageLaw k w, a ∈ GoodSt := hfine.mono fun a h => h.good
  set Q : Curve → Stage × ℝ≥0 → Prop := fun y p =>
    Fine w p.1 ∧ Stops p.1 p.2 j ∧ p.1.segment p.2 = y with hQ
  let Λ : Curve → Measure Curve := fun y =>
    if h : ∃ p, Q y p then chordal k (h.choose.1.reword w h.choose.2) else 0
  have hΛ : ∀ a t, Fine w a → Stops a t j → Λ (a.segment t) = chordal k (a.reword w t) := by
    intro a t ha ht
    have h : ∃ p, Q (a.segment t) p := ⟨(a, t), ha, ht, rfl⟩
    obtain ⟨h1, h2, h3⟩ := h.choose_spec
    show (if h : ∃ p, Q (a.segment t) p then _ else _) = _
    rw [dite_eq_left h, reword_congr h1 ha h2.pos ht.pos h3]
  have h := restart_live hk hw.1 hS hgood (c0_far hj) (Λ := Λ)
    (R := fun y f ν' => ∃ (a : Stage) (t : ℝ≥0), Fine w a ∧ Stops a t j ∧ a.segment t = y ∧
      f = segChart y ∧ ν' = chordal k (a.reword w t)) (by
      filter_upwards [hfine] with a ha hp
      rw [← segment_hitE hS ha.good hp, hΛ a _ ha (stops_hit hj ha.good hp)]) (by
      filter_upwards [hfine] with a ha hp
      have hst := stops_hit hj ha.good hp
      refine ⟨a, _, ha, hst, segment_hitE hS ha.good hp, rfl, ?_⟩
      rw [← hΛ a _ ha hst, segment_hitE hS ha.good hp])
  obtain ⟨K, hK, hR⟩ := h
  refine ⟨K, hK, hR.mono ?_⟩
  rintro y ⟨U, f, ν', -, -, ⟨a, t, ha, ht, hy, rfl, rfl⟩, -, hlaw⟩
  refine ⟨a, t, ha, ht, hy, ?_⟩
  rw [← hlaw]
  refine Measure.map_congr ?_
  filter_upwards [N3_2.ae_trace hk (reword_ordered hw.1 ha t)] with x hx
  refine N17_2Chart.map_congr hx ?_
  rw [← hy]
  exact segChart_spec ha.good ht.pos

end IGBlueprint.Lib.N6_4Fin
