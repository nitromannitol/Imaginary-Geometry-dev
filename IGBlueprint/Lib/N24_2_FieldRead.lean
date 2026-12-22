import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N24_2_RestLaw
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N25_5BankDenseMoment
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N77_5Cond
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N24_2_GivenCode
import IGBlueprint.Lib.N35_2ExpandedRecord

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

def fieldAt (P : Measure Run) [IsProbabilityMeasure P] (s : ℝ≥0) (c : RadialCode) :
    Measure DiskField := (condDistrib id (hist s) P c).map Prod.snd

def phaseAt (M : Measure DiskField) (φ : DiskTest) : ℂ := ∫ h, cis (h φ) ∂M

theorem measurable_cis_test (φ : DiskTest) : Measurable (fun h : DiskField => cis (h φ)) := by
  unfold cis
  exact Complex.measurable_exp.comp
    ((Complex.measurable_ofReal.comp (LQGMetric.measurable_distOn_apply φ)).mul_const _)

theorem norm_cis_one (u : ℝ) : ‖cis u‖ = 1 := by
  unfold cis
  exact Complex.norm_exp_ofReal_mul_I u

theorem field_read {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J : Measure DiskPair} (hJ : DiskSurvival q b C a J) (s : ℝ≥0)
    [IsProbabilityMeasure (J.map pack)] (φ : DiskTest) :
    ∀ᵐ x ∂J.map pack,
      condExp (readSigma J (fun y : DiskPair => y.1.record a s)) J
        (fun y => cis (y.2 φ)) (unpack x) =
      phaseAt (fieldAt (J.map pack) s (hist s x)) φ := by
  obtain ⟨hpack, hunpack, hhist, hunp, hae⟩ := run_data hq ha hJ
  obtain ⟨hrm, hrec, F, hF, hFr⟩ := hist_record a s
  haveI : IsProbabilityMeasure J := hJ.1
  have hsnd : Measurable (Prod.snd : Run → DiskField) := measurable_snd
  have h1 : Given (J.map pack) (hist s) id (condDistrib id (hist s) (J.map pack)) :=
    N21_2.given_condDistrib (hhist s).aemeasurable aemeasurable_id
  have h2 := N29_2.given_comp_output h1 hsnd
  set κ := (condDistrib id (hist s) (J.map pack)).map (Prod.snd : Run → DiskField) with hκ
  haveI : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hsnd
  have hκa : ∀ c, κ c = fieldAt (J.map pack) s c := fun c => by
    rw [hκ, Kernel.map_apply _ hsnd]; rfl
  have h3 : Given (J.map pack) (hist s) (Prod.snd : Run → DiskField) (fun c => κ c) := by
    have he : (fun x => (condDistrib id (hist s) (J.map pack) x).map Prod.snd)
        = (fun c => κ c) := funext fun c => by rw [hκ, Kernel.map_apply _ hsnd]
    rw [he] at h2
    exact h2
  have hR : Measurable (fun y : DiskPair => y.1.record a s) :=
    (N35_2.measurable_fixed_record a s).comp measurable_fst
  have hr : ∀ᵐ x ∂J.map pack, F ((unpack x).1.record a s) = hist s x := by
    filter_upwards [hae] with x hx using hFr x hx.2
  have h4 := RMk.given_congr h3
    (F' := F ∘ ((fun y : DiskPair => y.1.record a s) ∘ unpack))
    (hr.mono fun x hx => hx.symm) (Filter.EventuallyEq.rfl)
  have hinv : ∀ᵐ x ∂J.map pack,
      recAt a s (F (((fun y : DiskPair => y.1.record a s) ∘ unpack) x))
        = ((fun y : DiskPair => y.1.record a s) ∘ unpack) x := by
    filter_upwards [hr] with x hx
    show recAt a s (F ((unpack x).1.record a s)) = (unpack x).1.record a s
    rw [hx, hrec x]
  have h5 := given_code (H := (fun y : DiskPair => y.1.record a s) ∘ unpack)
    (D := F) (F := recAt a s) (K := fun c => κ c) (hR.comp hunpack) hF hrm hinv h4
  have h6 : Given (J.map pack) (((fun y : DiskPair => y.1.record a s)) ∘ unpack)
      ((Prod.snd : DiskPair → DiskField) ∘ unpack) (κ.comap F hF) := h5
  have h7 := N21_2.given_pushforward (P := J.map pack) (I := unpack) hunpack.aemeasurable
    (H := fun y : DiskPair => y.1.record a s) (F := (Prod.snd : DiskPair → DiskField))
    (K := κ.comap F hF) hR.aemeasurable measurable_snd.aemeasurable h6
  rw [hunp] at h7
  have h8 := N21_2.condExp_readSigma_given (P := J) hR h7 (measurable_cis_test φ)
    (fun h => (norm_cis_one _).le)
  rw [← hunp] at h8
  have h9 := ae_of_ae_map hunpack.aemeasurable h8
  rw [hunp] at h9
  filter_upwards [h9, hr] with x hx hx'
  refine hx.trans ?_
  show ∫ h, cis (h φ) ∂(κ (F ((unpack x).1.record a s))) = _
  rw [hx', hκa]
  rfl

end IGBlueprint.Lib.N24_2
