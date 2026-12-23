import IGBlueprint.Lib.N37_4FinTipChr
import IGBlueprint.Lib.N37_4FinTipVwC
import IGBlueprint.Lib.N37_4FinPsI
import IGBlueprint.Lib.N37_4FinGrpMst
import IGBlueprint.Lib.N37_4FinGrpLcs

/-!
# Node 37.4: the field given a stopped part with a free tip, and the view at its tip

`tipKernel : TipKernel`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N22_1Fin

variable {U C : Window}

/-- The Green form of a law, with the trivial record. -/
theorem green_of_gau {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Window} {h : Ω → Fld U} {M : Fld U}
    (hg : Gau A P h M) : GreenGiven P ⊥ h (fun _ => M) (fun _ => points A) := by
  refine ⟨aemeasurable_const, fun B _ => ?_, fun φ => ?_⟩
  · by_cases hM : M ∈ B
    · rw [preimage_const_of_mem hM]; exact ⟨univ, @MeasurableSet.univ _ ⊥, ae_of_all _ fun _ => Iff.rfl⟩
    · rw [preimage_const_of_notMem hM]; exact ⟨∅, @MeasurableSet.empty _ ⊥, ae_of_all _ fun _ => Iff.rfl⟩
  · rw [condExp_bot]
    exact ae_of_all _ fun _ => hg φ

/-- **`TipKernel`.** -/
theorem tipKernel : TipKernel := by
  unfold TipKernel TipFib
  refine @AeLaw.of_can _ ?_
  intro p U θ m Q hstd hd K hK
  have hQ := isProb hd
  have hF : ∀ᵐ z ∂Q, _ := ae_of_ae_map measurable_fst.aemeasurable (ae_fibre faceStep passStep measStep fieldStep (localStep passStep) hd hK)
  have hL : ∀ᵐ z ∂Q, _ := ae_of_ae_map measurable_fst.aemeasurable (fieldStep (can U p θ) m Q hd K hK)
  filter_upwards [ae_fib' hd hK, hF, hL, fibre_can hK (R := fun z => Vb U z.2.1) (ae_vb_can hd)] with z h hf hfl hvb
  obtain ⟨D₀, G, F⟩ := hf
  intro d hdv hni h0 S hS K' hK'
  have hC : Face U z.1 d.C := hdv.1
  have hr : ∀ C, Face U z.1 C → Measurable fun h : Fld U => restrictField C h := fun C hC => N2_3R.measurable_restrictField hC.le
  obtain ⟨M₀, hM₀⟩ := hfl.1 d.C hC
  obtain ⟨i, hok⟩ := ae_tok h F
  have hview : ∀ᵐ c ∂(tipLaw S (arrival d.C (K z.1))).map (tipPart S), ∃ v : SlitView, v.atTip (Rm d.C c) c := by
    refine tip_transfer h F hr hC h0 hS (R := fun c => ∃ v : SlitView, v.atTip (Rm d.C c) c) ?_
    filter_upwards [hok, hvb] with y hy hv hE
    rw [hy.tip_eq hC hS hE]
    have hT := Tt_hit hy.gd.fine hS hE
    exact tip_view hy.gd.fine hv hT.1 hT.2.2.2
  filter_upwards [tip_mean h F hr hC h0 hS hM₀ hK', hview, hK'.2.2.2.1] with c h1 h2 h3
  obtain ⟨M, h4, h5⟩ := h1
  obtain ⟨v, hv⟩ := h2
  refine ⟨⟨?_, ?_⟩, ⟨M, green_of_gau h4, h5⟩, v, hv⟩
  · obtain ⟨x, hx⟩ := hv.1.2.2.2.2.1.2.1.2.nonempty
    obtain ⟨w, hw, -⟩ := hx
    exact ⟨w, hv.1.1 hw⟩
  · exact InteractingSLE.GFF.zbAdmissible_mono ((rm_le d.C c).trans hC.le) h.adm

end IGBlueprint.Lib.N37_4Fin
