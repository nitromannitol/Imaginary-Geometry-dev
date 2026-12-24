import IGBlueprint.Lib.N11_4Rdm2Scl
import IGBlueprint.Lib.N11_4Rdm2DefsA
import IGBlueprint.Lib.N11_4RgdCor
import IGBlueprint.Lib.N11_4RdlMeas
import IGBlueprint.Lib.N11_4RdrKer
import IGBlueprint.Lib.N13_1FinScale
import IGBlueprint.Lib.N7_4FinAX

/-! # Node 11.4: the redrawn chords as a Borel family of chords

`exists_scale`: the chart between two shields, in one of its scales, is a Borel function of the shields. `redraw_fam`: so the redrawn chords over the
records of the walks in `liveS` are, in these scales, a Borel family in the sense of `N11_4RgdCor`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdl IGBlueprint.Lib.N11_4Rgd

section chart
open IGBlueprint.Lib.N8_1Fin IGBlueprint.Lib.N7_4Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1)
open IGBlueprint.Lib.N9_4Fin (Btw)

/-- The Borel chart between two usable shields (from the proof of `rdk_two`). -/
theorem chart_two {S : Shields} (hS : S ∈ D2) : ∃ f, Btw S.1 S.2 f ∧ gB .right S = bk f := by
  obtain ⟨⟨h1, h2⟩, h3, ⟨h4, h5⟩, h6, h7⟩ := hS
  obtain ⟨hL, sL⟩ := side_of (s := .left) h1 h2 h3
  obtain ⟨hR', sR⟩ := side_of (s := .right) h4 h5 h6
  set R' := lo .right S with hR'd
  have e1 : bk (N3_2.fillChart (N3_2.wallChart .right S.1)) = bk (ret .left S.1) := bk_congr (wch_eq hL h3)
  have e2 : R'.map (ret .left S.1) = S.2 := by
    rw [← h7, ← bk_fill (N3_2.wallChart .right S.1), e1, imgB_bk (g := ret .left S.1) sL.emb.cont h4.2.2]
  have eL : Emb (ret .left S.1) := sL.emb
  have eR : Emb (ret .right R') := sR.emb
  have o2 : S.2.openTrace = ret .left S.1 '' R'.openTrace := by rw [← e2, open_map eL h4.2.2 h5]
  refine ⟨ret .left S.1 ∘ ret .right R', ⟨eL.comp eR, ?_, ?_, ?_⟩, ?_⟩
  · show ret .left S.1 (ret .right R' (pt 0)) = _
    rw [show ret .right R' (pt 0) = pt 0 from sR.ends.1]; exact sL.ends.1
  · have := sR.base
    rw [Pocket.base, sR.side] at this
    unfold bank
    rw [image_comp, show ret .right R' '' Side.left.physicalRay = Side.left.physicalRay from this]
    exact N9_3Fin.S1.bank_opp sL
  · unfold bank
    rw [image_comp, show ret .right R' '' Side.right.physicalRay = R'.openTrace from N9_3Fin.S1.bank_opp sR, o2]
  · refine bk_congr fun p hp => ?_
    have h8 : N3_2.fillChart (N3_2.wallChart .left R') p = ret .right R' p := wch_eq hR' h6 hp
    show N3_2.fillChart (N3_2.wallChart .right S.1) (N3_2.fillChart (N3_2.wallChart .left R') p) = _
    rw [h8]
    exact wch_eq hL h3 (eR.maps hp)

theorem exists_scale {S : Shields} (hS : usable S) :
    ∃ s : ℝ, 0 < s ∧ EqOn (betweenChart S.1 S.2 ∘ dilation s) (N3_2.fillChart (gB .right S)) (closure half) := by
  obtain ⟨M, hM⟩ := N12_1Fin.usable_gp hS
  obtain ⟨f, hf, e⟩ := chart_two (gp_d2 hM)
  obtain ⟨s, hs, h⟩ := N13_1Fin.btw_unique hf (N13_1Fin.btw_of_usable hS)
  refine ⟨s, hs, fun q hq => ?_⟩
  rw [e]
  refine Eq.trans ?_ (fill_bk hf.emb.cont hq).symm
  rw [N17_2Chart.dilation_eq]
  exact (h hq).symm

end chart

/-- The scale in which the chart between the shields is the Borel one. -/
def sg (S : Shields) : ℝ := if h : usable S then (exists_scale h).choose else 1

theorem sg_pos (S : Shields) : 0 < sg S := by
  unfold sg
  split_ifs with h
  exacts [(exists_scale h).choose_spec.1, one_pos]

theorem sg_chart {S : Shields} (h : usable S) :
    EqOn (betweenChart S.1 S.2 ∘ dilation (sg S)) (N3_2.fillChart (N7_4Fin.gB .right S)) (closure half) := by
  unfold sg
  rw [dite_eq_left h]
  exact (exists_scale h).choose_spec.2

/-- The walks with the record `r`. -/
def wk (r : Rec) : Walks := restoreWalks r.1 r.2

theorem meas_wk : Measurable wk := N11_4Rdr.meas_restoreWalks measurable_fst measurable_snd

theorem meas_shw : Measurable fun r => shields (wk r) := N13_2Fin.measurable_shields.comp meas_wk

variable {A : Scheme} {p : Profile} {k L D : ℝ}

/-- The records of the walks in `liveS`. -/
def recs (C : Copy A) (p : Profile) (k L D : ℝ) : Set Rec := recEnds C p L D '' liveS C p k L D

theorem ana_recs (hk : ordinary k) (hp : p.valid) (hA : ∀ e, (A e).valid p e L) (C : Copy A) : Ana (recs C p k L D) := by
  have mr : Measurable (readRec (C.wCut p L D)) := measurable_readRec _ (wCut_closed hA C)
  have mT := measurableSet_wTest (L := L) (D := D) hA C
  have ml := meas_live (L := L) (D := D) hk hp hA C
  let T : Set ((Rec × Walks) × Walks) := {y | y.1.2 ∈ C.wTest p L D ∧ y.2 ∈ live C p k L D ∧
    (readRec (C.wCut p L D) y.2).1 = (readRec (C.wCut p L D) y.1.2).1 ∧ readRec (C.wCut p L D) y.1.2 = y.1.1}
  have m12 : Measurable fun y : (Rec × Walks) × Walks => y.1.2 := measurable_snd.comp measurable_fst
  have hT : MeasurableSet T := (m12 mT).inter ((measurable_snd ml).inter ((measurableSet_eq_fun
    (measurable_fst.comp (mr.comp measurable_snd)) (measurable_fst.comp (mr.comp m12))).inter
    (measurableSet_eq_fun (mr.comp m12) (measurable_fst.comp measurable_fst))))
  refine (congrArg Ana (Set.ext fun r => ?_)).mp hT.ana.proj.proj
  constructor
  · rintro ⟨w, w', h1, h2, h3, h4⟩
    refine ⟨w, ⟨h1, w', h2, ?_⟩, ?_⟩
    · rw [recEnds_read h1, recEnds_read h2.1]; exact h3
    · rw [recEnds_read h1]; exact h4
  · rintro ⟨w, ⟨h1, w', h2, h3⟩, h4⟩
    rw [recEnds_read h1, recEnds_read h2.1] at h3
    rw [recEnds_read h1] at h4
    exact ⟨w, w', h1, h2, h3, h4⟩

theorem recs_back (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) {C : Copy A} (hD : 40 * L < D) {r : Rec} (hr : r ∈ recs C p k L D) :
    wk r ∈ liveS C p k L D ∧ recEnds C p L D (wk r) = r := by
  obtain ⟨w, hw, rfl⟩ := hr
  have e : wk (recEnds C p L D w) = w := restore_walks hL hA C hD w hw.1
  rw [e]
  exact ⟨hw, rfl⟩

/-- The redrawn chord of a record in the scale of its shields. -/
def gf (k : ℝ) (p : Profile) (r : Rec) : ChordData := rsc (sg (shields (wk r))) (redrawData k p (shields (wk r)))

theorem wdil_adj (a x y : ℝ) : N61_1.wdil a (Word.adjacent x y) = Word.adjacent x y := by
  simp [N61_1.wdil, Word.adjacent]

/-- **The redrawn chords are a Borel family.** -/
theorem redraw_fam (hk : ordinary k) (hp : p.valid) (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) {C : Copy A} (hD : 40 * L < D) :
    ChordFam (recs C p k L D) (gf k p) := by
  have us : ∀ r ∈ recs C p k L D, usable (shields (wk r)) := fun r hr => (recs_back hL hA hD hr).1.1.1.1
  refine ⟨ana_recs hk hp hA C, fun r hr => rsc_good (sg_pos _) (redraw_good hk hp (us r hr)).1,
    ⟨fun _ => .adjacent (p.redrawWeight k .left) (p.redrawWeight k .right), measurable_const, fun r _ => wdil_adj _ _ _⟩,
    ⟨fun x => N3_2.fillChart (N7_4Fin.gB .right (shields (wk x.1))) x.2, ?_, fun r hr => sg_chart (us r hr)⟩⟩
  exact N7_3Fin.measurable_fillChart.comp (((N7_4Fin.measurable_gB .right).comp (meas_shw.comp measurable_fst)).prodMk measurable_snd)

end IGBlueprint.Lib.N11_4Rdm2
