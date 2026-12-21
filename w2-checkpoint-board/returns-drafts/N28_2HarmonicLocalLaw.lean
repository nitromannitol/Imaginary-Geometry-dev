import IGBlueprint.Lib.N28_2PlaneLocalLaw
import IGBlueprint.Lib.N28_2FieldTransport
import IGBlueprint.Lib.N21_3Mode

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The fixed insertion in a single-valued sheet is harmonic. -/
theorem sheet_insertion_harmonic {l : Sheet} {O : Window} {p : Seed}
    (hl : l.«over» O) : Harmonic (points O) (l.insertion p) := by
  have hre := N21_3.harmonicOnNhd_re_of_differentiableOn O.isOpen hl.1
  have him := N21_3.harmonicOnNhd_im_of_differentiableOn O.isOpen hl.1
  exact (him.const_smul (c := -p.A)).sub (hre.const_smul (c := p.b))

/-- A harmonic insertion on a larger neighborhood preserves the
absolute local Dirichlet law on the buffered observation window. -/
theorem harmonic_shift_equiv {U V : Window} (hU : Greenian U)
    (hV : (points V).Nonempty) (hVU : insideCompactly V U)
    {g : ℂ → ℝ} (hg : Harmonic (points U) g) :
    Equivalent (((gffLaw U fun _ => 0).map (restrictField (U := U) V)).map
      (fun h => h + regular V g)) ((gffLaw U fun _ => 0).map (restrictField (U := U) V)) := by
  have hVU' : V ≤ U := fun z hz => hVU.2 (subset_closure hz)
  have hUne : (points U).Nonempty := hV.mono hVU'
  haveI := N25_2.isProbabilityMeasure_gffLaw hU.2 (m := fun _ => 0) locallyIntegrableOn_zero
  obtain ⟨f,hf,hfg⟩ := N25_2.exists_cutoff hVU.1 hVU.2 hg
  have hfi : LocallyIntegrableOn f (points U) := hf.1.continuous.locallyIntegrable.locallyIntegrableOn _
  have hgi : LocallyIntegrableOn g (points V) :=
    (N25_2.continuousOn_of_harmonic hg).locallyIntegrableOn U.isOpen.measurableSet |>.mono_set hVU'
  have hR := N25_2.measurable_restrictField hVU'
  have hAddU := N25_2.measurable_add_fld (regular U f)
  have hAddV := N25_2.measurable_add_fld (regular V g)
  have he : (fun h : Fld V => h + regular V g) ∘ restrictField V =
      (restrictField V : Fld U → Fld V) ∘ (fun h => h + regular U f) := by
    funext h
    simp only [Function.comp_apply]
    rw [N4_1.restrictField_add hVU',N4_1.restrictField_regular hVU' hfi,
      N4_1.regular_congr (hfi.mono_set hVU') hgi hfg]
  rw [Measure.map_map hAddV hR,he,← Measure.map_map hR hAddU]
  have hcm := N25_2.equivalent_shift_zb hU.2 hUne (N25_2.isZeroBoundaryGFF_gffLaw_zero hU.2) ⟨f,hf⟩
  rw [Measure.map_id] at hcm
  exact N25_2.equivalent_map hR hcm

end IGBlueprint.Lib.N28_2
