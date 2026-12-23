import IGBlueprint.Lib.N37_4FinGau
import IGBlueprint.Lib.N37_4FinFld
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N79_2Collar

/-!
# `ReadStep` (step 1b of node 79.1): a free field in the clopen parts of a window

The restriction of a field on `U` to the window `W ≤ U` is a free field with a harmonic mean `M`. In an open part `C` of `W` with `W \ C`
open the field is the free field of `C` with the same mean (`part_law`). In disjoint parts the fields are independent, for any index set
(`part_indep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Rdg

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N37_4Fin (Gau law_part indep_parts harm_part)

variable {U W : Window} {M : ℂ → ℝ}

theorem locInt (hM : Harmonic (points W) M) : LocallyIntegrableOn M (points W) :=
  (show ContinuousOn M (points W) from fun z hz => (hM z hz).1.continuousAt.continuousWithinAt).locallyIntegrableOn
    W.isOpen.measurableSet

/-- The characters of the free field. -/
theorem gau (hW : ZBAdmissible W) (hM : Harmonic (points W) M) :
    IsProbabilityMeasure (gffLaw W M) ∧ Gau W (gffLaw W M) (fun T => T) (regular W M) := by
  have hG := N25_2.gff_gffLaw hW (locInt hM)
  have := hG.1
  refine ⟨hG.1, fun φ => ?_⟩
  rw [N25_2.regular_apply (locInt hM)]
  exact N26_1Fin.gff_char hW hG φ

theorem harm_regular (hM : Harmonic (points W) M) : HarmonicDist (regular W M) (points W) :=
  ⟨M, hM, fun φ _ => N25_2.regular_apply (locInt hM) φ⟩

theorem restrict_comp {C : Window} (hCW : C ≤ W) (hWU : W ≤ U) :
    (restrictField C : Fld U → Fld C) = (restrictField C : Fld W → Fld C) ∘ restrictField W := by
  funext T
  exact (N28_2Fin.restrict_restrict hCW hWU T).symm

/-- The free field in a clopen part of its window. -/
theorem gff_part (hW : ZBAdmissible W) (hM : Harmonic (points W) M) {C : Window} (hCW : C ≤ W) (hsp : IsOpen (points W \ points C)) :
    (gffLaw W M).map (restrictField C) = gffLaw C M := by
  obtain ⟨hP, hG⟩ := gau hW hM
  have hh := harm_part (harm_regular hM) hCW hCW
  refine (law_part hW le_rfl measurable_id hG hCW hsp hh).trans (N79_2.gffLaw_congr fun z hz => ?_)
  refine N26_2.hvalue_eq C.isOpen subset_rfl (fun z hz => hM z (hCW hz)) (fun φ _ => ?_) hz
  rw [N37_4Fin.part_apply hCW, N25_2.regular_apply (locInt hM), InteractingSLE.GFF.coe_testIncl hCW]

variable {J : Measure (Fld U)}

/-- **The law in one part.** -/
theorem part_law (hWU : W ≤ U) (hW : ZBAdmissible W) (hM : Harmonic (points W) M) (hJ : HasLawOn J (restrictField W) (gffLaw W M))
    {C : Window} (hCW : C ≤ W) (hsp : IsOpen (points W \ points C)) : HasLawOn J (restrictField C) (gffLaw C M) := by
  refine ⟨(N2_3R.measurable_restrictField (hCW.trans hWU)).aemeasurable, ?_⟩
  rw [restrict_comp hCW hWU, ← Measure.map_map (N2_3R.measurable_restrictField hCW) (N2_3R.measurable_restrictField hWU), hJ.2]
  exact gff_part hW hM hCW hsp

/-- **The fields in disjoint parts are independent.** -/
theorem part_indep (hWU : W ≤ U) (hW : ZBAdmissible W) (hM : Harmonic (points W) M) (hJ : HasLawOn J (restrictField W) (gffLaw W M))
    {ι : Type} (C : ι → Window) (hCW : ∀ i, C i ≤ W) (hsp : ∀ i, IsOpen (points W \ points (C i)))
    (hd : ∀ i j, i ≠ j → Disjoint (points (C i)) (points (C j))) :
    iIndepFun (fun i (h : Fld U) => restrictField (C i) h) J := by
  obtain ⟨hP, hG⟩ := gau hW hM
  rw [iIndepFun_iff_finset]
  intro s
  have h1 := indep_parts hW le_rfl measurable_id hG (fun i : Fin s.card => C (s.equivFin.symm i)) (fun i => hCW _) (fun i => hsp _)
    fun i j hij => hd _ _ fun h => hij (s.equivFin.symm.injective (Subtype.ext h))
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h1
  have h2 : iIndepFun (fun (i : Fin s.card) (h : Fld U) => restrictField (C (s.equivFin.symm i)) h) J := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S B hB
    have hm : ∀ i ∈ S, MeasurableSet ((restrictField (C (s.equivFin.symm i)) : Fld W → _) ⁻¹' B i) := fun i hi =>
      N2_3R.measurable_restrictField (hCW _) (hB i hi)
    have e : ∀ i, (restrictField (C (s.equivFin.symm i)) : Fld U → _) ⁻¹' B i =
        restrictField W ⁻¹' ((restrictField (C (s.equivFin.symm i)) : Fld W → _) ⁻¹' B i) := fun i => by
      rw [restrict_comp (hCW _) hWU]; rfl
    have hr := N2_3R.measurable_restrictField hWU
    have h3 := h1 S hB
    rw [← hJ.2] at h3
    calc J (⋂ i ∈ S, (restrictField (C (s.equivFin.symm i)) : Fld U → _) ⁻¹' B i)
        = J (restrictField W ⁻¹' ⋂ i ∈ S, (restrictField (C (s.equivFin.symm i)) : Fld W → _) ⁻¹' B i) := by
          simp only [e, preimage_iInter]
      _ = J.map (restrictField W) (⋂ i ∈ S, (restrictField (C (s.equivFin.symm i)) : Fld W → _) ⁻¹' B i) :=
          (Measure.map_apply hr (S.measurableSet_biInter hm)).symm
      _ = ∏ i ∈ S, J.map (restrictField W) ((restrictField (C (s.equivFin.symm i)) : Fld W → _) ⁻¹' B i) := h3
      _ = _ := Finset.prod_congr rfl fun i hi => by rw [Measure.map_apply hr (hm i hi), e]
  exact iIndepFun.of_precomp (g := s.equivFin.symm) s.equivFin.symm.surjective h2

end IGBlueprint.Lib.N79_1Rul.Rdg
