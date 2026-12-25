import MoT.S06P3B
import MoT.S03S2AA

/-!
# 6.P3, part C: the Dirichlet field split off in a disk of the half-strip
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P3

open Anc6 Anc S03S2 S03S2A

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- On `b` the field `G` is the independent sum of a zero boundary field `Z'` and of a harmonic function (as a field: `S`). -/
structure Cut (P : Measure Ω) (G : Ω → Fld rightStrip) (b : Window) (Z' S : Ω → Fld b) : Prop where
  zb : LQGMetric.IsZeroBoundaryGFF b Z' P
  mS : Measurable S
  ind : IndepFun Z' S P
  harm : ∀ᵐ ω ∂P, ∃ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points b) ∧ S ω = regular b g
  sum : ∀ᵐ ω ∂P, restrictField b (G ω) = Z' ω + S ω

theorem exists_cut [IsProbabilityMeasure P] {Z : Ω → Fld uW} (hZ : LQGMetric.IsZeroBoundaryGFF uW Z P) {b : Window} (hb : b ≤ rightStrip) :
    ∃ Z' S : Ω → Fld b, Cut P (fun ω => mixed (Z ω)) b Z' S := by
  have hf : Conf Ex b uW := conf_mono conf_Ex hb
  let B : Window := ⟨Ex '' points b, SmallGammaGeodesics.CC.isOpen_image_conf b.isOpen hf.diff hf.inj⟩
  have hB : B ≤ uW := image_subset_iff.2 hf.maps
  have hfB : Conf Ex b B := ⟨hf.diff, hf.inj, mapsTo_image _ _⟩
  have hBim : ∀ z ∈ (B : Set ℂ), z.im < 0 := by
    rintro _ ⟨w, hw, rfl⟩; exact Ex_im (hb hw)
  have hV : dbl B ≤ uW := by
    rintro z (h | h)
    · exact hB h
    · have := uW_star (hB h); rwa [star_star] at this
  have hd : Disjoint (B : Set ℂ) (starWin B) := Set.disjoint_left.2 fun z h1 h2 => by
    have a := hBim z h1
    have b := hBim (star z) h2
    have : (star z).im = -z.im := Complex.conj_im z
    linarith
  have hbd : Bornology.IsBounded (points (dbl B)) := Metric.isBounded_ball.subset hV
  obtain ⟨T, mT, hT⟩ := InteractingSLE.GFF.exists_markovMap hV (LQGMetric.zbAdmissible_of_isBounded (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)))
  have H := hT hZ
  let F : Fld uW → Fld b := fun h => S03F1.comp b Ex (S03F1.evenFld B (InteractingSLE.GFF.restrictDist (dbl B) h))
  have mF : Measurable F := (S03F1.measurable_comp hfB).comp ((S03F1.measurable_evenFld (dbl_star B) (le_dbl B)).comp
    (InteractingSLE.GFF.measurable_restrictDist _))
  have mR : Measurable fun ω => Z ω - T (Z ω) := LQGMetric.measurable_distOn_iff.2 fun φ =>
    ((LQGMetric.measurable_distOn_apply φ).comp hZ.measurable).sub ((LQGMetric.measurable_distOn_apply φ).comp (mT.comp hZ.measurable))
  refine ⟨fun ω => F (T (Z ω)), fun ω => F (Z ω - T (Z ω)), ?_, mF.comp mR, H.indepFun.comp mF mF, ?_, Eventually.of_forall fun ω => ?_⟩
  · have h1 := even_zb hbd hd H.isZeroBoundaryGFF
    exact (gff_iff_zb.1 (comp_zb hfB rfl (gff_iff_zb.2 ⟨inferInstance, h1⟩))).2
  · filter_upwards [H.ae_harmonic] with ω ⟨g, hg, hgφ⟩
    have hgc : ContinuousOn g (points (dbl B)) := fun z hz => (hg z hz).1.continuousAt.continuousWithinAt
    refine ⟨fun z => evenFn g (Ex z), fun z hz => ?_, ?_⟩
    · have h1 : Ex z ∈ (dbl B : Set ℂ) := le_dbl B (hfB.maps hz)
      have h2 := hg _ h1
      have h3 := QuantumZipper.FieldLawler.fl_harmonicAt_conj (hg _ (dbl_star B h1))
      have h4 : InnerProductSpace.HarmonicAt (evenFn g) (Ex z) := (h2.add h3).const_smul (c := (√2)⁻¹)
      exact QuantumZipper.FieldLawler.fl_harmonicAt_comp (ψ := Ex) (by unfold Ex; fun_prop) h4
    · show S03F1.comp b Ex (S03F1.evenFld B (InteractingSLE.GFF.restrictDist (dbl B) (Z ω - T (Z ω)))) = _
      rw [S03F2.eq_regular hgφ, even_reg (dbl_star B) (le_dbl B) hgc,
        comp_reg hfB ((evenFn_cont (dbl_star B) hgc).mono (le_dbl B))]
  · have e1 : restrictField b (mixed (Z ω)) = S03F1.comp b Ex (S03F1.evenFld uW (Z ω)) :=
      Lib.N21_2.restrictField_pullAdd hb conf_Ex.diff conf_Ex.inj conf_Ex.maps continuousOn_const _
    have e2 : S03F1.evenFld B (Z ω) = S03F1.evenFld B (InteractingSLE.GFF.restrictDist (dbl B) (T (Z ω))) +
        S03F1.evenFld B (InteractingSLE.GFF.restrictDist (dbl B) (Z ω - T (Z ω))) := by
      rw [← even_add (dbl_star B) (le_dbl B), ← Lib.N25_2.restrictField_eq hV, ← Lib.N25_2.restrictField_eq hV, ← rest_add hV, add_sub_cancel,
        even_rest uW_star (dbl_star B) hV (le_dbl B)]
    rw [e1, ← comp_rest hfB hB, rest_even uW_star le_rfl hB, e2, comp_lin hfB]

end MoT.S06P3
