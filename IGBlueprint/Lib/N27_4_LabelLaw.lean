import IGBlueprint.Lib.N30_2Ker
import IGBlueprint.Lib.N22_1AmbientGaussian
import IGBlueprint.Lib.N22_1AmbientCollarEquiv
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N25_2FieldBasics

/-!
# Node 27.4: the conditional field given two windows and the joint mean

Given two windows and the mean of the split on their intersection, the conditional law of the field on the
intersection is the Gaussian free field with that mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem labelled_law {m : ℂ → ℝ} {P : Measure HField} [IsProbabilityMeasure P]
    {A B : HField → Window} {M : HField → HField}
    (hA : Measurable A) (hB : Measurable B) (hM : Measurable M)
    (hle : ∀ h, A h ≤ hWin)
    (hs : SplitMean (Background.proper hWin m) P
      (readSigma P (fun h => ((A h, B h), M h))) id (fun h => A h ⊓ B h) M) :
    ∀ᵐ h ∂P, let U := A h ⊓ B h
             let R := fun x => ((A x, B x), M x)
             Harmonic (points U) (hvalue (M h)) ∧
               (condDistrib id R P (R h)).map (restrictField U) = gffLaw U (hvalue (M h)) := by
  let R : HField → (Window × Window) × HField := fun x => ((A x, B x), M x)
  have hR : Measurable R := (hA.prodMk hB).prodMk hM
  have hrec : Recovers P R M := ⟨hR.aemeasurable, Prod.snd, measurable_snd, ae_of_all _ fun _ => rfl⟩
  have hpair : readSigma P (fun x => (R x, M x)) = readSigma P R :=
    N30_2Ker.readSigma_pair_eq measurable_snd (ae_of_all _ fun _ => rfl)
  have hsplit : GreenGiven P (readSigma P (fun x => (R x, M x))) (fun x : HField => x - M x) (fun _ => 0)
      (fun x => points (A x ⊓ B x)) := by
    rw [hpair]
    exact hs.2.2.2.2
  have hG : GreenGiven P (readSigma P R) (fun x : HField => x) M (fun x => points (A x ⊓ B x)) :=
    N30_2Ker.greenGiven_of_split (pin := fun T : HField => T) (h := fun x : HField => x) (M := M) (M' := M)
      (F := fun x : HField => x) hsplit hrec hrec (fun _ => rfl) aemeasurable_id hM.aemeasurable
  have hsub : ∀ x, A x ⊓ B x ≤ hWin := fun x => inf_le_left.trans (hle x)
  have hadm : ∀ {U : Window}, U ≤ hWin → LQGMetric.ZBAdmissible U := fun {U} hU =>
    LQGMetric.zbAdmissible_of_subset_H (fun _ hz => hU hz)
  have hlaw := N22_1.greenGiven_condDistrib_full (hadm le_rfl) (F := fun x : HField => x) (M := M) (R := R)
    aemeasurable_id hR (A := fun x => points (A x ⊓ B x))
    (ae_of_all _ fun x => ⟨(A x ⊓ B x).isOpen, hsub x⟩) hG
  filter_upwards [hlaw, hs.2.2.2.1] with h h1 h2
  obtain ⟨ν, hν, hZ, hc⟩ := h1
  obtain ⟨g, hg, hgr⟩ := h2
  haveI := hν
  intro U R'
  have hUle : U ≤ hWin := hsub h
  have hwin : win (points U) = U := TopologicalSpace.Opens.ext U.isOpen.interior_eq
  have hval : ∀ z ∈ points U, hvalue (M h) z = g z := fun z hz =>
    N26_2.hvalue_eq U.isOpen hUle hg hgr hz
  have hharm : Harmonic (points U) (hvalue (M h)) := fun z hz =>
    (InnerProductSpace.harmonicAt_congr_nhds
      (Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds hz) hval)).2 (hg z hz)
  have hrep : Represents (M h) (points U) (hvalue (M h)) := fun φ hφ => by
    refine (hgr φ hφ).trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    show g z * φ z = hvalue (M h) z * φ z
    by_cases hz : z ∈ points U
    · rw [hval z hz]
    · rw [image_eq_zero_of_notMem_tsupport fun ht => hz (hφ ht), mul_zero, mul_zero]
  have hZ' : InteractingSLE.GFF.IsZBGFFExtOn U hWin id ν :=
    Eq.mp (congrArg (fun D => InteractingSLE.GFF.IsZBGFFExtOn D hWin id ν) hwin) hZ
  have hfin := N22_1.ambient_restrict_gffLaw (P := ν) hUle (hadm hUle) hZ' hharm hrep
  have hc' : condDistrib id R' P (R' h) = ν.map (fun T => T + M h) := hc
  refine ⟨hharm, ?_⟩
  rw [hc', Measure.map_map (N2_3R.measurable_restrictField hUle) (N25_2.measurable_add_fld _), ← hfin]
  refine congrArg (fun F => ν.map F) ?_
  funext T
  exact N25_2.restrictField_eq hUle _

end IGBlueprint.Lib.N27_4
