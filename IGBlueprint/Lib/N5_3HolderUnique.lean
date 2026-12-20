import IGBlueprint.Lib.N5_3PhysicalHolder
import IGBlueprint.Lib.N19_2
import IGBlueprint.Lib.N5_3PassivePolarity

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib N3_2

def sideReadPieces {side : Side} {c : Curve} (y : Curve) (i : SideDisks side c) : Curve :=
  ((sideRepresentative i).branch y).map (sideRepresentative i).chart

theorem pasted_branch_subset {p : Pocket} {y : Curve} (hp : p.follows y) :
    (y.between p.entry p.exit).trace ⊆ y.trace := by
  obtain ⟨u,_⟩ := N17_2Step.firstTime_spec hp.1.1
  obtain ⟨v,_⟩ := N17_2Step.firstTime_spec hp.1.2.1
  unfold Curve.between
  rw [N15_1.trace_part _ u.1 hp.1.2.2 v.2]
  exact image_mono (Icc_subset_Icc u.1 v.2)

theorem pasted_chart_trace {c y : Curve} {side : Side} (hy : Pasted c y side)
    {p : Pocket} (hp : p.ofChord c) (hs : p.side = side) :
    ((p.branch y).map p.chart).trace = (y.between p.entry p.exit).trace := by
  obtain ⟨_,_,_,ht,himg⟩ := N6_6Branch.branch_geometry hp hy.2.1 (hy.2.2.2.1 p hp hs)
  rw [N19_2.trace_map_eq ht hp.2.2.2.2.1.1.1.2]
  exact himg

theorem sideReadPieces_good {c y : Curve} {side : Side} (hy : Pasted c y side) :
    ∀ i, SidePiece side c i (sideReadPieces y i) := by
  intro i
  obtain ⟨hp,hs,hd⟩ := side_rep_info i
  obtain ⟨hS,h0,h1,hT,_⟩ := N6_6Branch.branch_geometry hp hy.2.1 (hy.2.2.2.1 _ hp hs)
  obtain ⟨hSimple,he₀,he₁,ht⟩ := in_disk hp hS ⟨h0,h1,hT⟩
  rw [hd] at ht
  exact ⟨hSimple,he₀.trans hp.2.2.2.2.1.1.2.1,he₁.trans hp.2.2.2.2.1.1.2.2,ht⟩

/-- For a pasted curve, the closure of its physical component segments is
exactly its trace. -/
theorem pasted_trace_components {c y : Curve} {side : Side} (hy : Pasted c y side) :
    y.trace = closure (⋃ p : Pocket, ⋃ (_ : p.ofChord c ∧ p.side = side), (y.between p.entry p.exit).trace) := by
  refine Subset.antisymm hy.2.2.2.2.2 (closure_minimal ?_ (N9_8.isClosed_trace y))
  intro z hz
  obtain ⟨p,hp,hz⟩ := mem_iUnion₂.1 hz
  exact pasted_branch_subset (hy.2.2.2.1 p hp.1 hp.2) hz

/-- Pasting the physical segments of an already pasted curve returns
that same directed curve. -/
theorem paste_read_eq {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c) (hm : SideThin side c)
    (hy : Pasted c y side) :
    pastedPath hc (sideReadPieces_good hy) = y := by
  let z := pastedPath hc (sideReadPieces_good hy)
  have hz : Pasted c z side := pasted hc (sideReadPieces_good hy) hm
  have ht : z.trace = y.trace := by
    rw [pasted_trace_components hz,pasted_trace_components hy]
    congr 1
    apply Set.iUnion_congr
    intro p
    apply Set.iUnion_congr
    intro hp
    change (z.between p.entry p.exit).trace = (y.between p.entry p.exit).trace
    rw [show z = pastedPath hc (sideReadPieces_good hy) from rfl,between_pasted hc (sideReadPieces_good hy) hp.1 hp.2]
    let i := sideDiskOf hp.1 hp.2
    obtain ⟨hq,hs,hd⟩ := side_rep_info i
    obtain ⟨hf,hl⟩ := times_of_dom hc hq hp.1 (show (sideRepresentative i).dom = p.dom from hd)
    have he : (sideRepresentative i).entry = p.entry :=
      hq.2.2.2.2.1.1.2.1.trans (by rw [hf]; exact hp.1.2.2.2.2.1.1.2.1.symm)
    have hx : (sideRepresentative i).exit = p.exit :=
      hq.2.2.2.2.1.1.2.2.trans (by rw [hl]; exact hp.1.2.2.2.2.1.1.2.2.symm)
    change ((sideRepresentative i).branch y |>.map (sideRepresentative i).chart).trace = _
    rw [pasted_chart_trace hy hq hs,he,hx]
  have h0 : z.rep 0 = y.rep 0 := by
    rw [N7_1C.rep_zero,N7_1C.rep_zero]
    change z.start = y.start
    rw [hz.1.1,hy.1.1]
  have h1 : z.rep 1 = y.rep 1 := by
    rw [N7_1C.rep_one,N7_1C.rep_one]
    change z.finish = y.finish
    rw [hz.1.2.1,hy.1.2.1]
  have h := N7_1C.ofRaw_eq_of_range (N7_1C.injective_rep hz.2.1) (N7_1C.injective_rep hy.2.1)
    (by rw [←N7_1C.trace_eq_range,←N7_1C.trace_eq_range,ht]) h0 h1
  rwa [N17_2Chart.ofRaw_rep,N17_2Chart.ofRaw_rep] at h

/-- The physical components of any holder law have the prescribed
independent product law, with no ambiguity from repeated force marks. -/
theorem holder_read_product {k b : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (hb : -2 < b)
    {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) {P : Measure Curve}
    (hP : HolderLaw k w side b c P) :
    HasLawOn P (sideReadPieces (side := side) (c := c)) (Measure.infinitePi (sideDiskLaw k w b)) := by
  letI := hP.1
  letI := countable_disks (side := side) hc
  have hbranch (i : SideDisks side c) :
      HasLawOn P (sideRepresentative i).branch
        (chordal k (pocketWord (sideRepresentative i) w b)) := by
    obtain ⟨hv,hread,hl⟩ := hP.2.2.1 _ (side_rep_info i).1 (side_rep_info i).2.1
    rw [N14_1.chordal_eq_of_cum hk.1 hread.1 (representative_word hw hb i).1.1
      (readsWord_cum_eq hread (representative_word hw hb i).2)] at hl
    exact hl
  have hchart (i : SideDisks side c) : AEMeasurable (fun y : Curve => y.map (sideRepresentative i).chart)
      (P.map (sideRepresentative i).branch) := by
    rw [(hbranch i).2]
    exact N14_1.aemeasurable_map_chordal hk.1 (representative_word hw hb i).1.1
      (side_rep_info i).1.2.2.2.2.1.1.1.2
  have hread (i : SideDisks side c) : HasLawOn P (fun y => sideReadPieces y i) (sideDiskLaw k w b i) := by
    refine ⟨(hchart i).comp_aemeasurable (hbranch i).1,?_⟩
    change P.map ((fun y : Curve => y.map (sideRepresentative i).chart) ∘ (sideRepresentative i).branch) = _
    rw [←AEMeasurable.map_map_of_aemeasurable (hchart i) (hbranch i).1,(hbranch i).2]
    rfl
  have hi : iIndepFun (fun i : SideDisks side c => (sideRepresentative i).branch) P := by
    rw [iIndepFun_iff_finset]
    intro s
    let e := Fintype.equivFin s
    let p : Fin (Fintype.card ↥s) → Pocket := fun j => sideRepresentative (e.symm j).val
    have hp (j : Fin (Fintype.card ↥s)) : (p j).ofChord c ∧ (p j).side = side := ⟨(side_rep_info (e.symm j).val).1,(side_rep_info (e.symm j).val).2.1⟩
    have hpinj : Function.Injective (Pocket.dom ∘ p) := by
      intro i j he
      apply e.symm.injective
      apply Subtype.ext
      apply Subtype.ext
      simpa [p,Function.comp_def,(side_rep_info (e.symm i).val).2.2,(side_rep_info (e.symm j).val).2.2] using he
    have h := hP.2.2.2 _ p hp hpinj
    exact (h.precomp e.injective).congr (fun i => ae_of_all _ fun y => by simp [p])
  have hi' := hi.comp₀ (fun i y => y.map (sideRepresentative i).chart) (fun i => (hbranch i).1) hchart
  refine ⟨aemeasurable_pi_iff.2 (fun i => (hread i).1),?_⟩
  rw [hi'.map_fun_eq_infinitePi_map₀' (fun i => (hread i).1)]
  congr 1
  funext i
  exact (hread i).2

/-- The geometric and probabilistic specification determines one holder
law, even with infinitely many components. -/
theorem holder_unique {k b : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (hb : -2 < b)
    {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) (hm : SideThin side c)
    {P Q : Measure Curve} (hP : HolderLaw k w side b c P) (hQ : HolderLaw k w side b c Q) :
    P = Q := by
  letI := countable_disks (side := side) hc
  let R := Measure.infinitePi (sideDiskLaw (side := side) (c := c) k w b)
  have hP' := holder_read_product hk hw hb hc hP
  have hQ' := holder_read_product hk hw hb hc hQ
  have hgood : ∀ᵐ Y ∂R, ∀ i, SidePiece side c i (Y i) := by
    have he : P.map (sideReadPieces (side := side) (c := c)) = R := hP'.2
    rw [←he]
    letI := hP.1
    rw [Measure.map_congr hP'.1.ae_eq_mk]
    apply AeFactor.ae_map_of_ae hP'.1.measurable_mk
    filter_upwards [hP.2.1,hP'.1.ae_eq_mk] with y hy he
    rw [←he]
    exact sideReadPieces_good hy
  obtain ⟨F,hF,hFa⟩ := sample_map hc R hgood
  have hEq (M : Measure Curve) (hM : HolderLaw k w side b c M)
      (hM' : HasLawOn M (sideReadPieces (side := side) (c := c)) R) : R.map F = M := by
    have he : ∀ᵐ y ∂M, F (sideReadPieces y) = y := by
      rw [←hM'.2] at hFa
      filter_upwards [ae_of_ae_map hM'.1 hFa,hM.2.1] with y h hy
      obtain ⟨hY,he⟩ := h
      exact he.trans (paste_read_eq hc hm hy)
    rw [←hM'.2,AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hM'.1,
      Measure.map_congr (f := F ∘ sideReadPieces) (g := id) he,Measure.map_id]
  exact (hEq P hP hP').symm.trans (hEq Q hQ hQ')

theorem holderDraw_spec {k b : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (hb : -2 < b)
    {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) (hm : SideThin side c) :
    HolderLaw k w side b c (holderDraw k w side b c) :=
  Classical.epsilon_spec (holder_exists hk hw hb hc hm)

theorem ae_holderDraw_spec {k b : ℝ} (hk : ordinary k) {w v : Word} (hw : w.legal) (hv : v.legal)
    (hb : -2 < b) (side : Side) :
    ∀ᵐ c ∂chordal k w, HolderLaw k v side b c (holderDraw k v side b c) :=
  (ae_ordinary_holder hk hw side).mono fun _ h => holderDraw_spec hk hv hb h.1 h.2

end IGBlueprint.Lib.N5_3
