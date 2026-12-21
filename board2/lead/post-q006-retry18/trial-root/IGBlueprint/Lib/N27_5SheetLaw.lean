import IGBlueprint.Lib.N27_5LocalField

/-! The actual harmonic insertion on a sheet is a locally admissible
Cameron--Martin change of the proper absolute reference law, through
one containing compact buffer, so it retains absolute continuity. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace IGBlueprint.Lib.N27_5SheetLaw
open N25_2 N25_2Pin N27_5LocalField N27_5Sheet LQGMetric InteractingSLE.GFF Laplacian

/-- Any smooth harmonic addition on the larger window has an exact
compact Dirichlet cutoff on the closed smaller observation, so the
actual shifted and original restricted laws are equivalent. -/
theorem harmonic_shift_reference {V W : Window} (hW : Greenian W) (hVW : insideCompactly V W)
    {m : ℂ→ℝ} (hm : Harmonic (points W) m) :
    Equivalent (((gffLaw W 0).map (restrictField (U:=W) V)).map (fun g=>g+regular V m))
      ((gffLaw W 0).map (restrictField (U:=W) V)) := by
  have hVW' : V≤W := subset_closure.trans hVW.2
  obtain ⟨f,hf,hfg⟩ := exists_cutoff hVW.1 hVW.2 hm
  have hfloc : LocallyIntegrableOn f (points W) := hf.1.continuous.locallyIntegrable.locallyIntegrableOn _
  have hmloc : LocallyIntegrableOn m (points V) :=
    ((continuousOn_of_harmonic hm).mono hVW').locallyIntegrableOn V.isOpen.measurableSet
  have hEq : restrictField V (regular W f)=regular V m := by
    rw [N4_1.restrictField_regular hVW' hfloc]
    exact N4_1.regular_congr (hfloc.mono_set hVW') hmloc hfg
  have hcomp : (fun g : Fld V=>g+regular V m)∘restrictField (U:=W) V=
      restrictField V∘(fun g : Fld W=>g+regular W f) := by
    funext g
    change restrictField V g+regular V m=restrictField V (g+regular W f)
    rw [N4_1.restrictField_add hVW',hEq]
  have hR := measurable_restrictField hVW'
  rw [Measure.map_map (measurable_add_fld _) hR,hcomp,←Measure.map_map hR (measurable_add_fld _)]
  have hCM := equivalent_shift_zb hW.2 hW.1 (isZeroBoundaryGFF_gffLaw_zero hW.2) ⟨f,hf⟩
  rw [Measure.map_id] at hCM
  exact equivalent_map hR hCM

/-- On a compact subwindow of the legitimate sheet, the actual field
including the conic insertion is absolutely continuous relative to
the fixed proper reference window. This applies before selecting the
contact and on the original sample space. -/
theorem local_sheet_ac {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {p : Seed} (hp : p.good) (b : Background) (hb : b.fits p) (h : Ω→Fld b.U)
    (hLaw : HasLawOn P h b.law) {O W V : Window} {l : Sheet} (hl : l.«over» O)
    (hO : O≤b.U) (hWO : W≤O) (hW : Greenian W) (hV : (points V).Nonempty)
    (hVW : insideCompactly V W) :
    P.map (fun ω=>l.field V p (h ω))≪(gffLaw W 0).map (restrictField V) := by
  have hVB : insideCompactly V b.U := ⟨hVW.1,hVW.2.trans (hWO.trans hO)⟩
  have hm : Harmonic (points W) (l.insertion p) := (insertion_harmonic hl p).mono hWO
  have hR := local_regular_ac hp b hb h hLaw hV hVB hVW hW
  let k := fun g : Fld V=>g+regular V (l.insertion p)
  have hk : Measurable k := measurable_add_fld _
  have hVb : V≤b.U := subset_closure.trans hVB.2
  have hmap : P.map (fun ω=>l.field V p (h ω))=(P.map (fun ω=>restrictField V (h ω))).map k := by
    rw [AEMeasurable.map_map_of_aemeasurable hk.aemeasurable ((measurable_restrictField hVb).comp_aemeasurable hLaw.1)]
    rfl
  rw [hmap]
  exact (hR.map hk).trans (harmonic_shift_reference hW hVW hm).1

end IGBlueprint.Lib.N27_5SheetLaw

#print axioms IGBlueprint.Lib.N27_5SheetLaw.harmonic_shift_reference
#print axioms IGBlueprint.Lib.N27_5SheetLaw.local_sheet_ac
