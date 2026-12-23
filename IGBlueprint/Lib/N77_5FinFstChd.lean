import IGBlueprint.Lib.N77_5FinFstChdMid
import IGBlueprint.Lib.N77_5FinFstChdCut
import IGBlueprint.Lib.N77_2FinSec
import IGBlueprint.Lib.N14_4
import IGBlueprint.Lib.N73_1FinTwo
import IGBlueprint.Lib.N27_1FinUni

/-!
# Node 77.5, support of the first path given the second one: `ChordStep`

`chordStep`: given its two end pieces, the chord with two boundary weights charges the neighbourhoods of all simple chords with these
end pieces. The conditional law of the middle piece is the one of the second clause of 77.3 (`second_fix`), read through the cuts
(`cut_pieces`), and its support is `mid_support`. The chord is the join of the three pieces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical Real ENNReal

namespace IGBlueprint.Lib.N77_5FinFst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N77_3Fin (cutEvent)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The middle piece. -/
def md (c : Disc × Disc) (X : Curve) : Curve := X.part (X.firstTime c.1.set) (lastT X c.2.set)

/-- Reversal of the second piece. -/
def turn (y : Curve × Curve) : Curve × Curve := (y.1, y.2.rev)

theorem turn_turn (y : Curve × Curve) : turn (turn y) = y := Prod.ext rfl (N14_1.rev_rev_curve y.2)

theorem turn_meas : Measurable turn := measurable_fst.prodMk (N17_2Rev.continuous_rev.measurable.comp measurable_snd)

theorem md_meas (c : Disc × Disc) : Measurable (md c) :=
  (CurveMeas.measurable_part).comp (measurable_id.prodMk ((N2_9.measurable_firstTime (disc_compact c.1).isClosed).prodMk
    (measurable_lastT (disc_compact c.2) (disc_compact c.2).isClosed)))

variable {c : Disc × Disc} {X : Curve}

/-- The three pieces give the chord. -/
theorem glue (hX : N5_3Fin.Good X) (h : isCut c X) :
    (ends c X).1.finish = (md c X).start ∧ ((ends c X).1.join (md c X)).finish = (ends c X).2.start ∧
      ((ends c X).1.join (md c X)).join (ends c X).2 = X := by
  obtain ⟨h1, -⟩ := first_inner hX (not_disjoint_iff_nonempty_inter.2 h.1)
  obtain ⟨h2, -⟩ := last_inner hX h.2.1
  have e1 : (ends c X).1.join (md c X) = X.part 0 (lastT X c.2.set) := N14_1.join_prefix_tail hX.1 h1.1 h.2.2 h2.le
  refine ⟨?_, ?_, ?_⟩
  · show (X.part 0 _).finish = (X.part _ _).start
    rw [N1_1J.part_finish, N31_6.start_part]
  · rw [e1]
    show _ = (X.part _ 1).start
    rw [N1_1J.part_finish, N31_6.start_part]
  · rw [e1]
    exact (N14_1.join_prefix_tail hX.1 (h1.1.trans h.2.2) h2 le_rfl).trans (N1_1.part_zero_one X)

/-- The strict cuts are the cuts with different tips. -/
theorem strict_iff (hX : N5_3Fin.Good X) :
    isCut c X ↔ ends c X ∈ {y : Curve × Curve | y.1.finish ≠ y.2.start} ∧ X ∈ cutEvent (st c.1) (st c.2) := by
  have e : (ends c X).1.finish = X.run (X.firstTime c.1.set) ∧ (ends c X).2.start = X.run (lastT X c.2.set) :=
    ⟨N1_1J.part_finish _ _ _, N31_6.start_part _ _ _⟩
  rw [cut_iff hX, mem_ofPred_eq, e.1, e.2]
  constructor
  · intro h
    obtain ⟨h1, -⟩ := first_inner hX (not_disjoint_iff_nonempty_inter.2 h.1)
    refine ⟨fun e => h.2.2.ne (hX.1 ⟨h1.1.le, h1.2.le⟩ ⟨lastT_nonneg X _, lastT_le X _⟩ e), h.1, h.2.1, h.2.2.le⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2, h3, lt_of_le_of_ne h4 fun e => h1 (by rw [e])⟩

/-- **Support of the chord from the support of its middle piece.** -/
theorem join_support {y : Curve × Curve} {ν : Measure Curve} {Z : Curve} (hZ : N5_3Fin.Good Z) (hc : isCut c Z) (he : ends c Z = y)
    (hν : ∀ᵐ X ∂ν, y.1.finish = (md c X).start ∧ (y.1.join (md c X)).finish = y.2.start ∧ (y.1.join (md c X)).join y.2 = X)
    (hs : supportAt (ν.map (md c)) (md c Z)) : supportAt ν Z := by
  intro ε hε
  obtain ⟨S, hS, hSs, hpos⟩ := hs (ε / 2) (half_pos hε)
  rw [Measure.map_apply (md_meas c) hS] at hpos
  have hm : MeasurableSet {B : Curve | Z.fd B < ε} :=
    (isOpen_lt (continuous_const.dist continuous_id) continuous_const).measurableSet
  refine ⟨_, hm, subset_rfl, hpos.trans_le (measure_mono_ae ?_)⟩
  filter_upwards [hν] with X hX hXS
  have h1 : (md c Z).fd (md c X) < ε / 2 := hSs hXS
  obtain ⟨g1, g2, g3⟩ := glue hZ hc
  rw [he] at g1 g2 g3
  have self : ∀ A : Curve, A.fd A ≤ ε / 2 := fun A => by
    rw [← CurveBorel.dist_eq_fd, dist_self]; exact (half_pos hε).le
  have h2 := N77_3Fin.Sup.fd_join g2 hX.2.1 (N77_3Fin.Sup.fd_join g1 hX.1 (self y.1) h1.le) (self y.2)
  rw [g3, hX.2.2] at h2
  exact h2.trans_lt (half_lt_self hε)

/-- **Given its two end pieces, the chord charges the neighbourhoods of all simple chords with these end pieces.** -/
theorem chordStep : ChordStep := by
  intro q l r hq hl hr c
  have hk : ordinary q := ⟨hq.1, hq.2.le⟩
  have hw : (Word.adjacent l r).legal := N7_1.legal_adj hl hr
  have hP : IsProbabilityMeasure (chordal q (.adjacent l r)) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  obtain ⟨K, hK, hR⟩ := N77_3Fin.second_fix hq hl hr (st c.1) (st c.2) (st_valid _) (st_valid _)
  set μ := chordal q (.adjacent l r) with hμ
  have hgood : ∀ᵐ X ∂μ, N5_3Fin.Good X := N5_3Fin.legal_good hk hw
  obtain ⟨hcm, hem⟩ := cutMeasStep c
  set P₀ := μ.restrict (cutEvent (st c.1) (st c.2)) with hP₀
  set P := μ.restrict {Z | isCut c Z} with hPd
  have hEm : NullMeasurableSet (cutEvent (st c.1) (st c.2)) μ :=
    (weak_meas c).nullMeasurableSet.congr (hgood.mono fun X hX => propext (cut_iff hX).symm)
  have h0 : ∀ᵐ X ∂P₀, N5_3Fin.Good X ∧ X ∈ cutEvent (st c.1) (st c.2) :=
    (ae_restrict_of_ae hgood).and (ae_restrict_mem₀ hEm)
  -- the law of the middle piece given the end pieces
  have e1 : (fun X => twoStopped X (st c.1) (st c.2)) =ᵐ[P₀] turn ∘ ends c :=
    h0.mono fun X h => (cut_pieces h.1 h.2).2.1
  have e2 : (fun X => middleChord X (st c.1) (st c.2)) =ᵐ[P₀] md c := h0.mono fun X h => (cut_pieces h.1 h.2).2.2
  have eK : K = (K ∘ turn) ∘ turn := funext fun y => by simp only [Function.comp_apply, turn_turn]
  have G1 : Given P₀ (turn ∘ ends c) (md c) ((K ∘ turn) ∘ turn) := eK ▸ RMk.given_congr hK e1 e2
  have G2 : Given P₀ (ends c) (md c) (K ∘ turn) := (N14_4.given_comp_iff turn_meas turn_meas turn_turn).1 G1
  have hSm : MeasurableSet {y : Curve × Curve | y.1.finish ≠ y.2.start} :=
    (measurableSet_eq_fun ((N1_1.measurable_run 1).comp measurable_fst) ((N1_1.measurable_run 0).comp measurable_snd)).compl
  have eP : P₀.restrict (ends c ⁻¹' {y | y.1.finish ≠ y.2.start}) = P := by
    rw [hP₀, Measure.restrict_restrict (hem hSm)]
    exact Measure.restrict_congr_set (hgood.mono fun X hX => propext (strict_iff hX).symm)
  have G3 : Given P (ends c) (md c) (K ∘ turn) := eP ▸ (N77_2Fin.given_restrict hem G2 hSm.nullMeasurableSet).1
  -- the law of the chord
  have G4 : Given P (ends c) id (condDistrib id (ends c) P) := N77_3Fin.Sup.given_dist hem.aemeasurable aemeasurable_id
  have G5 := N73_1Fin.given_map_right G4 (md_meas c)
  refine ⟨_, G4, ?_⟩
  set κ := condDistrib id (ends c) P with hκ
  have h1 : ∀ᵐ y ∂P.map (ends c), (κ y).map (md c) = K (turn y) :=
    N22_1Fin.ae_map_of_ae' hem (N24_2Fin.stdAe_std _) (N24_2Fin.stdAe_std _) (N27_1Fin.given_unique G5 G3 (N24_2Fin.stdAe_std _))
  have hle : P.map (ends c) ≤ P₀.map (ends c) := by
    rw [← eP]; exact Measure.map_mono Measure.restrict_le_self hem
  have h2 := ae_mono hle (by
    rw [Measure.map_congr e1, ← Measure.map_map turn_meas hem] at hR
    exact ae_of_ae_map turn_meas.aemeasurable hR)
  -- almost every chord is the join of its pieces
  have mj : Measurable fun x : (Curve × Curve) × Curve => x.1.1.join (md c x.2) :=
    CurveMeas.measurable_join.comp ((measurable_fst.comp measurable_fst).prodMk ((md_meas c).comp measurable_snd))
  have m2 : Measurable fun x : (Curve × Curve) × Curve => x.1.2 := measurable_snd.comp measurable_fst
  have hJ : MeasurableSet {x : (Curve × Curve) × Curve | x.1.1.finish = (md c x.2).start ∧
      (x.1.1.join (md c x.2)).finish = x.1.2.start ∧ (x.1.1.join (md c x.2)).join x.1.2 = x.2} :=
    (measurableSet_eq_fun ((N1_1.measurable_run 1).comp (measurable_fst.comp measurable_fst))
      ((N1_1.measurable_run 0).comp ((md_meas c).comp measurable_snd))).inter
      ((measurableSet_eq_fun ((N1_1.measurable_run 1).comp mj) ((N1_1.measurable_run 0).comp m2)).inter
        (measurableSet_eq_fun (CurveMeas.measurable_join.comp (mj.prodMk m2)) measurable_snd))
  have h3 := N5_2Fin.ae_kernel_of_ae G4 hJ (by
    filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hcm] with X hX hXc
    exact glue hX hXc)
  filter_upwards [h1, h2, h3] with y a1 a2 a3 Z hZ hZc hZe
  have hZg : N5_3Fin.Good Z := ⟨hZ.1, hZ.2⟩
  obtain ⟨b1, b2⟩ := first_inner hZg (not_disjoint_iff_nonempty_inter.2 hZc.1)
  obtain ⟨b3, b4⟩ := last_inner hZg hZc.2.1
  have hM : Mid Z (Z.firstTime c.1.set) (lastT Z c.2.set) :=
    ⟨hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2, b1.1, hZc.2.2, b3, disc_half _ b2, disc_half _ b4⟩
  refine join_support hZg hZc hZe a3 ?_
  rw [a1]
  refine mid_support hM fun B d1 d2 d3 d4 d5 => (a2 B d1 ?_ ?_ ?_ ?_).1
  all_goals subst hZe
  · exact d2
  · exact d3.trans (N1_1J.part_finish Z 0 _).symm
  · refine d4.trans ?_
    show _ = (Z.part _ 1).rev.finish
    rw [N13_1Fin.part_flip, N1_1J.part_finish]
  · exact d5

end IGBlueprint.Lib.N77_5FinFst
