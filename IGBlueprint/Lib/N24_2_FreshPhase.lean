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
import IGBlueprint.Lib.N24_2_DensePhase

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem phase_rechart {r : Radial} (hc : Continuous r.W) (a : CircleWord) (q b : ℝ) (s : ℝ≥0)
    (φ ψ : DiskTest) (d : ℝ)
    (hψ : ∀ h : DiskField, r.rechart (a.strength q) (chi q) b s h φ = h ψ + d)
    (M : Measure DiskField) :
    phaseAt (M.map (r.rechart (a.strength q) (chi q) b s)) φ = phaseAt M ψ * cis d := by
  unfold phaseAt
  rw [integral_map (measurable_diskRechart_field hc a q b s).aemeasurable
    (measurable_cis_test φ).aestronglyMeasurable, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  show cis (r.rechart (a.strength q) (chi q) b s h φ) = cis (h ψ) * cis d
  rw [hψ h]
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem fresh_phase {M N : Measure DiskField} [IsProbabilityMeasure M] [IsProbabilityMeasure N]
    {r : Radial} (hc : Continuous r.W) (a : CircleWord) (q b : ℝ) (s t : ℝ≥0)
    (h : agreesOn M N (r.dom (s+t))) :
    agreesOn (M.map (r.rechart (a.strength q) (chi q) b s))
      (N.map (r.rechart (a.strength q) (chi q) b s)) ((r.rest s).dom t) := by
  intro φ hφ
  obtain ⟨ψ, hψS, hψF, -, -, -, hψz⟩ := exists_diskRechartTest_read hc a q b 0 s φ
  have hcW : ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 (s : ℝ)) :=
    (hc.comp continuous_real_toNNReal).continuousOn
  have hg : ContinuousOn (r.g s) (r.dom s) := RadGen.continuousOn_radialMap hcW
  have hopen : IsOpen (r.dom s) := RadGen.isOpen_radialDomain hcW
  have hV : IsOpen (r.dom s ∩ r.g s ⁻¹' (tsupport (⇑φ))ᶜ) :=
    hg.isOpen_inter_preimage hopen (isClosed_tsupport _).isOpen_compl
  have hdis : Disjoint (tsupport (⇑ψ)) (r.dom s ∩ r.g s ⁻¹' (tsupport (⇑φ))ᶜ) := by
    refine Disjoint.closure_left (Set.disjoint_left.2 fun z hz hzV => hz ?_) hV
    rw [hψz z, if_pos hzV.1, image_eq_zero_of_notMem_tsupport hzV.2, mul_zero]
  have hsup : tsupport (⇑ψ) ⊆ r.dom (s+t) := by
    intro z hz
    have hzd := hψS hz
    have hgz : r.g s z ∈ tsupport (⇑φ) := by
      by_contra hn
      exact Set.disjoint_left.1 hdis hz ⟨hzd, hn⟩
    exact RadSew.mem_radialDomain_add_iff.2 ⟨hzd, hφ hgz⟩
  rw [phase_rechart hc a q b s φ ψ _ hψF M, phase_rechart hc a q b s φ ψ _ hψF N, h ψ hsup]

theorem fresh_phase_full {M N : Measure DiskField} [IsProbabilityMeasure M] [IsProbabilityMeasure N]
    {r : Radial} (hc : Continuous r.W) (a : CircleWord) (q b : ℝ) (s : ℝ≥0)
    (h : agreesOn M N (r.dom s)) :
    M.map (r.rechart (a.strength q) (chi q) b s) =
    N.map (r.rechart (a.strength q) (chi q) b s) := by
  have hF := measurable_diskRechart_field hc a q b s
  have hph : ∀ φ : DiskTest, phaseAt (M.map (r.rechart (a.strength q) (chi q) b s)) φ
      = phaseAt (N.map (r.rechart (a.strength q) (chi q) b s)) φ := by
    intro φ
    obtain ⟨ψ, hψS, hψF, -⟩ := exists_diskRechartTest hc a q b 0 s φ
    rw [phase_rechart hc a q b s φ ψ _ hψF M, phase_rechart hc a q b s φ ψ _ hψF N, h ψ hψS]
  have hexp : ∀ (L : Measure DiskField) (φ : DiskTest),
      ∫ h, Complex.exp (Complex.I * ((r.rechart (a.strength q) (chi q) b s h φ : ℝ) : ℂ)) ∂L
        = phaseAt (L.map (r.rechart (a.strength q) (chi q) b s)) φ := by
    intro L φ
    unfold phaseAt
    rw [integral_map hF.aemeasurable (measurable_cis_test φ).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    show _ = cis _
    unfold cis
    rw [mul_comm]
  have key : (M.prod N).map (r.rechart (a.strength q) (chi q) b s ∘ Prod.fst)
      = (M.prod N).map (r.rechart (a.strength q) (chi q) b s ∘ Prod.snd) := by
    refine diskField_map_eq_of_char (hF.comp measurable_fst) (hF.comp measurable_snd) fun φ => ?_
    simp only [Function.comp_apply]
    rw [integral_fun_fst (μ := M) (ν := N) (f := fun h => Complex.exp (Complex.I *
        ((r.rechart (a.strength q) (chi q) b s h φ : ℝ) : ℂ))),
      integral_fun_snd (μ := M) (ν := N) (f := fun h => Complex.exp (Complex.I *
        ((r.rechart (a.strength q) (chi q) b s h φ : ℝ) : ℂ)))]
    simp only [probReal_univ, one_smul]
    rw [hexp M, hexp N, hph]
  rw [← Measure.map_map hF measurable_fst, ← Measure.map_map hF measurable_snd,
    Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul,
    one_smul] at key
  exact key

end IGBlueprint.Lib.N24_2
