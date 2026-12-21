import IGBlueprint.Lib.N5_3ActualPocketGraph
import IGBlueprint.Lib.N5_3UniformGraph

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib N3_2

private theorem law_factor_any {Ω X Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X} {f : X → Y} {g : Ω → Y} {ν : Measure Y}
    (hF : Measurable F) (hg : HasLawOn P g ν) (he : g =ᵐ[P] f ∘ F) :
    HasLawOn (P.map F) f ν := by
  have h := AeFactor.aemeasurable_of_factor (ψ := f) hF hg.1.measurable_mk
    (hg.1.ae_eq_mk.symm.trans he)
  refine ⟨h,?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable h hF.aemeasurable,Measure.map_congr he.symm,hg.2]

private theorem across_factor_any {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X} {n : ℕ}
    {f : Fin n → X → Y} {g : Fin n → Ω → Y}
    (hF : Measurable F) (hf : ∀ i, AEMeasurable (f i) (P.map F))
    (hi : iIndepFun g P) (he : ∀ i, g i =ᵐ[P] f i ∘ F) :
    iIndepFun f (P.map F) := by
  haveI : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hg (i : Fin n) : AEMeasurable (g i) P :=
    ((hf i).comp_aemeasurable hF.aemeasurable).congr (he i).symm
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' hf,
    AEMeasurable.map_map_of_aemeasurable (aemeasurable_pi_iff.mpr hf) hF.aemeasurable]
  have e : (fun ω i => g i ω) =ᵐ[P] (fun z i => f i z) ∘ F :=
    (ae_all_iff.mpr he).mono fun _ h => funext h
  rw [Measure.map_congr e.symm,hi.map_fun_eq_infinitePi_map₀' hg]
  congr 1
  funext i
  rw [AEMeasurable.map_map_of_aemeasurable (hf i) hF.aemeasurable,Measure.map_congr (he i)]

/-- For a fixed holder, the actual shifted conditional field recovers a
measurable pasted path whose full joint law satisfies ReadsSecond. -/
theorem fixed_holder_graph_explicit_reads {k d b : ℝ} (hk : ordinary k)
    {w v : Word} (hw : w.legal) (hv : v.legal) (h : DiffBy k d w v)
    {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) (hm : SideThin side c)
    (hb : -2 < b) (hsep : side.sign*lam k-d = -side.sign*lam k*(1+b))
    {P : Measure HField} [IsProbabilityMeasure P] (hP : PocketFields k w c P) :
    ∃ C : HField → Curve, Measurable C ∧
      ReadsSecond k side v b c (P.map fun H => (C H,shift H (-d))) ∧
      (∀ᵐ H ∂P, ∃ hY : ∀ i : SideDisks side c, SidePiece side c i
        ((secondPocketPath k d b w (sideRepresentative i) H).map (sideRepresentative i).chart),
        C H = pastedPath hc hY) ∧
      (∀ p : Pocket, p.ofChord c → p.side = side →
        secondPocketPath k d b w p =ᵐ[P] p.branch ∘ C) := by
  letI := countable_disks (side := side) hc
  let G := secondPocketPath k d b w
  let U := secondPocketWord k d b w
  let V := fun (p : Pocket) H => p.inPocket k (shift H (-d))
  have hlocal (p : Pocket) (hp : p.ofChord c) (hs : p.side = side) :
      (U p).legal ∧ p.readsWord v (U p) b ∧ HasLawOn P (V p) ((U p).field k) := by
    exact shifted_pocket_fieldLaw_fixed hk.1 hw hv h hp hb (by rw [hs]; exact hsep) hP
  have hpPath (p : Pocket) (hp : p.ofChord c) (hs : p.side = side) : PathOf k (U p) P (V p) (G p) :=
    pathOf_graphPath hk.1 (hlocal p hp hs).1.1 (hlocal p hp hs).2.2
  have hpLaw (p : Pocket) (hp : p.ofChord c) (hs : p.side = side) : HasLawOn P (G p) (chordal k (U p)) := by
    have hpath := hpPath p hp hs
    refine ⟨measurable_fst.comp_aemeasurable hpath.1,?_⟩
    rw [←N4_5ZT.paired_fst hk.1 (hlocal p hp hs).1.1,←hpath.2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpath.1]
    rfl
  have hpGood (p : Pocket) (hp : p.ofChord c) (hs : p.side = side) :
      ∀ᵐ H ∂P, (G p H).Simple ∧ halfChord (G p H) := by
    have hgood := ae_legal_chord hk (hlocal p hp hs).1
    rw [←(hpLaw p hp hs).2] at hgood
    exact ae_of_ae_map (hpLaw p hp hs).1 hgood
  let Y := fun H (i : SideDisks side c) => (G (sideRepresentative i) H).map (sideRepresentative i).chart
  have hYm : AEMeasurable Y P := by
    apply aemeasurable_pi_iff.2
    intro i
    obtain ⟨hp,hs,_⟩ := side_rep_info i
    have h := hpLaw _ hp hs
    have hM := N14_1.aemeasurable_map_chordal hk.1 (hlocal _ hp hs).1.1 hp.2.2.2.2.1.1.1.2
    rw [←h.2] at hM
    exact hM.comp_aemeasurable h.1
  have hY : ∀ᵐ H ∂P, ∀ i, SidePiece side c i (Y H i) := by
    refine ae_all_iff.2 fun i => ?_
    obtain ⟨hp,hs,hd⟩ := side_rep_info i
    filter_upwards [hpGood _ hp hs] with H hG
    obtain ⟨hS,h0,h1,hT⟩ := in_disk hp hG.1 hG.2
    rw [hd] at hT
    exact ⟨hS,h0.trans hp.2.2.2.2.1.1.2.1,h1.trans hp.2.2.2.2.1.1.2.2,hT⟩
  let Y' := hYm.mk Y
  have hY' : ∀ᵐ ys ∂P.map Y', ∀ i, SidePiece side c i (ys i) := by
    apply AeFactor.ae_map_of_ae hYm.measurable_mk
    filter_upwards [hY,hYm.ae_eq_mk] with H hY hEq
    rw [←hEq]
    exact hY
  obtain ⟨F,hF,hFa⟩ := sample_map hc (P.map Y') hY'
  let C := F ∘ Y'
  have hCm : Measurable C := hF.comp hYm.measurable_mk
  have hCa : ∀ᵐ H ∂P, ∃ hY : ∀ i, SidePiece side c i (Y H i),
      C H = pastedPath hc hY := by
    filter_upwards [ae_of_ae_map hYm.measurable_mk.aemeasurable hFa,hYm.ae_eq_mk] with H h' hEq
    obtain ⟨hY',he⟩ := h'
    have hgood : ∀ i, SidePiece side c i (Y H i) := hEq.symm ▸ hY'
    have hpaste (A B : SideDisks side c → Curve) (he : A = B)
        (hA : ∀ i, SidePiece side c i (A i)) (hB : ∀ i, SidePiece side c i (B i)) :
        pastedPath hc hA = pastedPath hc hB := by subst B; rfl
    exact ⟨hgood,he.trans (hpaste _ _ hEq.symm hY' hgood)⟩
  have hCp : ∀ᵐ H ∂P, Pasted c (C H) side := by
    filter_upwards [hCa] with H hC
    obtain ⟨hY,he⟩ := hC
    rw [he]
    exact pasted hc hY hm
  have hbranch (p : Pocket) (hp : p.ofChord c) (hs : p.side = side) :
      G p =ᵐ[P] p.branch ∘ C := by
    let i := sideDiskOf hp hs
    obtain ⟨hq,ht,hd⟩ := side_rep_info i
    have hs' : (sideRepresentative i).side = p.side := ht.trans hs.symm
    have hsep' : (sideRepresentative i).side.sign*lam k-d = -(sideRepresentative i).side.sign*lam k*(1+b) := by rw [ht]; exact hsep
    have he := actual_pocket_graph_chart hk.1 hw hv h hc hq hp hd hs' hb hsep' hP
    filter_upwards [hCa,he,hpGood p hp hs] with H hC he hG
    obtain ⟨hY,hC⟩ := hC
    change G p H = p.branch (C H)
    rw [hC,Pocket.branch,between_pasted hc hY hp hs]
    change G p H = (Y H i).map (InverseOn p.chart (closure half))
    change (G (sideRepresentative i) H).map (sideRepresentative i).chart = (G p H).map p.chart at he
    rw [show Y H i = _ from he,undo_chart hp hG.2]
  let S : HField → HField := fun H => shift H (-d)
  let Z : HField → Curve × HField := fun H => (C H,S H)
  have hSm : Measurable S := N25_2.measurable_add_fld _
  have hZm : Measurable Z := hCm.prodMk hSm
  let Q := P.map Z
  have hQprob : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).2 inferInstance
  have hQfst : Q.map Prod.fst = P.map C := by rw [Measure.map_map measurable_fst hZm]; rfl
  have hbranchLaw (p : Pocket) (hp : p.ofChord c) (hs : p.side = side) :
      HasLawOn (P.map C) p.branch (chordal k (U p)) := law_factor hCm (hpLaw p hp hs) (hbranch p hp hs)
  have hInd := shifted_pocket_across (d := d) hw hP side
  have hgraphInd {n : ℕ} (p : Fin n → Pocket) (hp : ∀ i, (p i).ofChord c ∧ (p i).side = side)
      (hinj : Function.Injective (Pocket.dom ∘ p)) : iIndepFun (fun i => G (p i)) P := by
    exact (hInd n p hp hinj).comp (fun i => graphPath k (U (p i))) (fun i =>
      (show FieldGraph k (U (p i)) (graphPath k (U (p i))) from Classical.epsilon_spec
        (N4_1Stage.exists_fieldGraph hk.1 (hlocal _ (hp i).1 (hp i).2).1.1)).1)
  have hHolder : HolderLaw k v side b c (P.map C) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hCm.aemeasurable).2 inferInstance,
      AeFactor.ae_map_of_ae hCm hCp,?_,?_⟩
    · intro p hp hs
      exact ⟨U p,(hlocal p hp hs).2.1,hbranchLaw p hp hs⟩
    · intro n p hp hinj
      exact across_factor hCm (fun i => (hbranchLaw _ (hp i).1 (hp i).2).1)
        (hgraphInd p hp hinj) (fun i => hbranch _ (hp i).1 (hp i).2)
  have hFieldLaw (p : Pocket) (hp : p.ofChord c) (hs : p.side = side) :
      HasLawOn Q (fun x => p.inPocket k x.2) ((U p).field k) := by
    exact law_factor_any hZm (hlocal p hp hs).2.2 (ae_of_all _ fun _ => rfl)
  have hJoint (p : Pocket) (hp : p.ofChord c) (hs : p.side = side) :
      PathOf k (U p) Q (fun x => p.inPocket k x.2) (fun x => p.branch x.1) := by
    exact law_factor_any hZm (hpPath p hp hs) ((hbranch p hp hs).mono fun _ h => Prod.ext h rfl)
  have hRecover (p : Pocket) (hp : p.ofChord c) (hs : p.side = side) :
      Recovers Q (fun x => p.inPocket k x.2) (fun x => p.branch x.1) := by
    have hG : FieldGraph k (U p) (graphPath k (U p)) :=
      Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hk.1 (hlocal p hp hs).1.1)
    refine ⟨(hFieldLaw p hp hs).1,graphPath k (U p),hG.1,?_⟩
    apply AeFactor.ae_map_of_ae hZm
    exact (hbranch p hp hs).mono fun _ h => h
  refine ⟨C,hCm,?_,hCa,hbranch⟩
  change ReadsSecond k side v b c Q
  refine ⟨by rw [hQfst]; exact hHolder,?_,?_⟩
  · intro p hp hs
    exact ⟨U p,(hlocal p hp hs).2.1,hJoint p hp hs,hRecover p hp hs⟩
  · intro n p hp hinj
    exact across_factor_any hZm (fun i => (hFieldLaw _ (hp i).1 (hp i).2).1)
      (hInd n p hp hinj) (fun _ => ae_of_all _ fun _ => rfl)

theorem fixed_holder_graph_explicit {k d b : ℝ} (hk : ordinary k)
    {w v : Word} (hw : w.legal) (hv : v.legal) (h : DiffBy k d w v)
    {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) (hm : SideThin side c)
    (hb : -2 < b) (hsep : side.sign*lam k-d = -side.sign*lam k*(1+b))
    {P : Measure HField} [IsProbabilityMeasure P] (hP : PocketFields k w c P) :
    ∃ C : HField → Curve, Measurable C ∧
      ReadsSecond k side v b c (P.map fun H => (C H,shift H (-d))) ∧
      (∀ᵐ H ∂P, ∃ hY : ∀ i : SideDisks side c, SidePiece side c i
        ((secondPocketPath k d b w (sideRepresentative i) H).map (sideRepresentative i).chart),
        C H = pastedPath hc hY) := by
  obtain ⟨C,hCm,hC,hCa,_⟩ := fixed_holder_graph_explicit_reads hk hw hv h hc hm hb hsep hP
  exact ⟨C,hCm,hC,hCa⟩

theorem fixed_holder_graph {k d b : ℝ} (hk : ordinary k)
    {w v : Word} (hw : w.legal) (hv : v.legal) (h : DiffBy k d w v)
    {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) (hm : SideThin side c)
    (hb : -2 < b) (hsep : side.sign*lam k-d = -side.sign*lam k*(1+b))
    {P : Measure HField} [IsProbabilityMeasure P] (hP : PocketFields k w c P) :
    ∃ C : HField → Curve, Measurable C ∧
      ReadsSecond k side v b c (P.map fun H => (C H,shift H (-d))) := by
  obtain ⟨C,hCm,hC,_⟩ := fixed_holder_graph_explicit hk hw hv h hc hm hb hsep hP
  exact ⟨C,hCm,hC⟩

end IGBlueprint.Lib.N5_3
