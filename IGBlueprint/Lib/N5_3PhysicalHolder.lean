import IGBlueprint.Lib.N5_3GeneralHolder
import IGBlueprint.Lib.N5_3PocketChartLaw
import IGBlueprint.Lib.N14_1

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib N3_2

def sideDiskLaw {side : Side} {c : Curve} (k : ℝ) (w : Word) (b : ℝ) (i : SideDisks side c) :=
  inChart (sideRepresentative i).chart (chordal k (pocketWord (sideRepresentative i) w b))

theorem representative_word {side : Side} {c : Curve} {w : Word} (hw : w.legal) {b : ℝ} (hb : -2 < b)
    (i : SideDisks side c) :
    (pocketWord (sideRepresentative i) w b).legal ∧
      (sideRepresentative i).readsWord w (pocketWord (sideRepresentative i) w b) b :=
  pocketWord_legal_reads (side_rep_info i).1 (pocket_atReal_strictMono (side_rep_info i).1) hw hb

theorem ae_legal_chord {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k w, c.Simple ∧ halfChord c := by
  exact (N4_5I.C3a k w hk (N5_2.ready_of_legal hw) hw).mono fun _ h =>
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem sideDisk_prob {k b : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (hb : -2 < b)
    {side : Side} {c : Curve} (i : SideDisks side c) : IsProbabilityMeasure (sideDiskLaw k w b i) := by
  have hv := (representative_word hw hb i).1.1
  haveI := StageLaw.isProbabilityMeasure_chordal hk.1 hv
  exact (Measure.isProbabilityMeasure_map_iff (N14_1.aemeasurable_map_chordal hk.1 hv
    (side_rep_info i).1.2.2.2.2.1.1.1.2)).2 inferInstance

theorem sideDisk_piece {k b : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (hb : -2 < b)
    {side : Side} {c : Curve} (i : SideDisks side c) :
    ∀ᵐ z ∂sideDiskLaw k w b i, SidePiece side c i z := by
  have hv := (representative_word hw hb i).1
  haveI := StageLaw.isProbabilityMeasure_chordal hk.1 hv.1
  obtain ⟨hp,_,hd⟩ := side_rep_info i
  have hm := N14_1.aemeasurable_map_chordal hk.1 hv.1 hp.2.2.2.2.1.1.1.2
  rw [sideDiskLaw,inChart,Measure.map_congr hm.ae_eq_mk]
  apply AeFactor.ae_map_of_ae hm.measurable_mk
  filter_upwards [hm.ae_eq_mk,ae_legal_chord hk hv] with y he hy
  rw [←he]
  obtain ⟨hs,he₀,he₁,ht⟩ := in_disk hp hy.1 hy.2
  rw [hd] at ht
  exact ⟨hs,he₀.trans hp.2.2.2.2.1.1.2.1,he₁.trans hp.2.2.2.2.1.1.2.2,ht⟩

theorem sideDisk_read {k b : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (hb : -2 < b)
    {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) {p : Pocket} (hp : p.ofChord c) (hs : p.side = side) :
    HasLawOn (sideDiskLaw k w b (sideDiskOf hp hs))
      (pullArc p) (chordal k (pocketWord p w b)) := by
  let i := sideDiskOf hp hs
  let v := pocketWord p w b
  obtain ⟨hv,hvread⟩ := pocketWord_legal_reads hp (pocket_atReal_strictMono hp) hw hb
  haveI := StageLaw.isProbabilityMeasure_chordal hk.1 hv.1
  obtain ⟨hq,ht,hd⟩ := side_rep_info i
  have hqr := (representative_word hw hb i).2
  have hd' : (sideRepresentative i).dom = p.dom := hd
  have hl := pocket_chart_law hk.1 hc hq hp hd' (ht.trans hs.symm) hqr hvread
  have hm := N14_1.aemeasurable_map_chordal hk.1 hv.1 hp.2.2.2.2.1.1.1.2
  have he : ∀ᵐ y ∂chordal k v, id y = pullArc p (hm.mk _ y) := by
    filter_upwards [hm.ae_eq_mk,ae_legal_chord hk hv] with y h hy
    rw [← h]
    exact (undo_chart hp hy.2).symm
  have h := AeFactor.aemeasurable_of_factor hm.measurable_mk measurable_id he
  change HasLawOn (sideDiskLaw k w b i) (pullArc p) (chordal k v)
  rw [sideDiskLaw,hl,inChart,Measure.map_congr hm.ae_eq_mk]
  refine ⟨h,?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable h hm.measurable_mk.aemeasurable]
  exact (Measure.map_congr (g := id) (Filter.EventuallyEq.symm he)).trans Measure.map_id

/-- The general two-sided holder law always exists for a simple legal
holder with dense component gaps and any legal second word. -/
theorem holder_exists {k b : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (hb : -2 < b)
    {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) (hm : SideThin side c) :
    ∃ Q, HolderLaw k w side b c Q := by
  letI := countable_disks (side := side) hc
  letI : ∀ i : SideDisks side c, IsProbabilityMeasure (sideDiskLaw k w b i) := sideDisk_prob hk hw hb
  let P := Measure.infinitePi (sideDiskLaw (side := side) (c := c) k w b)
  letI : IsProbabilityMeasure P := by unfold P; infer_instance
  have hP : ∀ᵐ Y ∂P, ∀ i, SidePiece side c i (Y i) := by
    refine ae_all_iff.mpr fun i => ?_
    have h := sideDisk_piece hk hw hb i
    rw [← Measure.infinitePi_map_eval (sideDiskLaw (side := side) (c := c) k w b) i] at h
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h
  have hreads (p : Pocket) (hp : p.ofChord c) (hs : p.side = side) :
      HasLawOn P (fun Y => pullArc p (Y (sideDiskOf hp hs))) (chordal k (pocketWord p w b)) := by
    have h := sideDisk_read hk hw hb hc hp hs
    have hM := (measurable_pi_apply (sideDiskOf hp hs) :
      Measurable (fun Y : SideDisks side c → Curve => Y (sideDiskOf hp hs)))
    rw [← Measure.infinitePi_map_eval (sideDiskLaw (side := side) (c := c) k w b) (sideDiskOf hp hs)] at h
    exact ⟨h.1.comp_aemeasurable hM.aemeasurable,
      (AEMeasurable.map_map_of_aemeasurable h.1 hM.aemeasurable).symm.trans h.2⟩
  refine holder_of_pieces hc hm hP (fun p hp hs => ⟨pocketWord p w b,
    (pocketWord_legal_reads hp (pocket_atReal_strictMono hp) hw hb).2,hreads p hp hs⟩) ?_
  intro n p hp hi
  let j := fun i => sideDiskOf (hp i).1 (hp i).2
  have hj : Function.Injective j := fun _ _ he => hi (congrArg Subtype.val he)
  have h : iIndepFun (fun i (Y : SideDisks side c → Curve) => Y i) P :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  refine (h.precomp hj).comp₀ (fun i => pullArc (p i))
    (fun i => (measurable_pi_apply (j i)).aemeasurable) ?_
  intro i
  change AEMeasurable _ ((Measure.infinitePi (sideDiskLaw (side := side) (c := c) k w b)).map _ )
  rw [Measure.infinitePi_map_eval]
  exact (sideDisk_read hk hw hb hc (hp i).1 (hp i).2).1

end IGBlueprint.Lib.N5_3
