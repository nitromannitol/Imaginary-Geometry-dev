import IGBlueprint.Lib.N30_2LocalizedDifference
import IGBlueprint.Lib.N30_2AmbientMean
import IGBlueprint.Lib.N30_2ComponentMaximum

/-! Proper-domain almost-sure germ-mean equality using the countably
localized completed Dirichlet energy and the ambient thin trace cutoff.
The remaining geometric inputs are explicit near-trace values and the
Hausdorff dimension bound, and the localized conditional-noise tests
are precisely the containment inputs. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
open IGBlueprint LQGMetric InteractingSLE.Sobolev LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace IGBlueprint.Lib.N30_2ConditionalUniqueness

open N30_2LocalizedDifference N30_2CountableCutoffs N30_2AmbientMean N30_2EnergyTesting
open N30_2CompletedMultiplier

/-- The two actual centered proper-GFF laws can live on any common
probability space, including the conditionally independent pair space.
Their conditional means agree once their difference has the retained
bank values and their smooth exterior noise tests vanish on the
corresponding containment events. -/
theorem ae_eq_of_component_germ_inputs {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Window} (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) {h₁ h₂ M N : Ω → Fld U}
    (hh₁ : IsZeroBoundaryGFF U h₁ μ) (hh₂ : IsZeroBoundaryGFF U h₂ μ)
    {G J : MeasurableSpace Ω} (hG : G ≤ mΩ) (hJ : J ≤ mΩ)
    (hM : ∀ φ : Test U, (fun ω => M ω φ) =ᵐ[μ] condExp G μ (fun ω => h₁ ω φ))
    (hN : ∀ φ : Test U, (fun ω => N ω φ) =ᵐ[μ] condExp J μ (fun ω => h₂ ω φ))
    {K : Ω → Set ℂ} {q : Ω → ℂ → ℝ}
    (hK : ∀ᵐ ω ∂μ, IsCompact (K ω))
    (hrep : ∀ᵐ ω ∂μ, Harmonic ((U : Set ℂ) \ K ω) (q ω) ∧ Represents (M ω-N ω) ((U : Set ℂ) \ K ω) (q ω))
    (hnear : ∀ᵐ ω ∂μ, ∀ x ∈ (U : Set ℂ) \ K ω, ∀ a > 0, ∃ O : Set ℂ, IsOpen O ∧ K ω ⊆ O ∧ O ⊆ U ∧
      ∀ z ∈ connectedComponentIn ((U : Set ℂ) \ K ω) x ∩ O, |q ω z| ≤ a)
    (hdim : ∀ᵐ ω ∂μ, ∀ C, IsCompact C → C ⊆ U → dimH (K ω ∩ C) < ENNReal.ofReal (7/4 : ℝ))
    (hE : ∀ i : CutoffIdx, MeasurableSet[mΩ] {ω | K ω ⊆ interior (fixedCutoff i).F})
    (hz₁ : ∀ (i : CutoffIdx) (f : zsSub U), (ratUnion i.1.2 : Set ℂ) ⊆ U → tsupport f.1 ⊆ (fixedCutoff i).Fᶜ →
      condExp G μ (fun ω => h₁ ω (cmTestOn f)) =ᵐ[μ.restrict {ω | K ω ⊆ interior (fixedCutoff i).F}] 0)
    (hz₂ : ∀ (i : CutoffIdx) (f : zsSub U), (ratUnion i.1.2 : Set ℂ) ⊆ U → tsupport f.1 ⊆ (fixedCutoff i).Fᶜ →
      condExp J μ (fun ω => h₂ ω (cmTestOn f)) =ᵐ[μ.restrict {ω | K ω ⊆ interior (fixedCutoff i).F}] 0) :
    M =ᵐ[μ] N := by
  letI := mΩ
  have hloc (i : CutoffIdx) : ∀ᵐ ω ∂μ, K ω ⊆ interior (fixedCutoff i).F → (ratUnion i.1.2 : Set ℂ) ⊆ U →
      ∃ v : supportedEnergy U (fixedCutoff i).Fᶜ, EnergyRep v.1 (fun z => (fixedCutoff i).ψ z*q ω z) := by
    by_cases hi : (ratUnion i.1.2 : Set ℂ) ⊆ U
    · let s := {ω | K ω ⊆ interior (fixedCutoff i).F}
      have hinc : ∀ᵐ ω ∂μ.restrict s, K ω ⊆ interior (fixedCutoff i).F := ae_restrict_mem (hE i)
      have h := ae_localized_difference hUne hU hh₁ hh₂ hG hJ hM hN i hinc (ae_restrict_of_ae hrep)
        (fun f hf => hz₁ i f hi hf) (fun f hf => hz₂ i f hi hf)
      have h' := (ae_restrict_iff' (hE i)).1 h
      exact h'.mono fun ω hω hin _ => hω hin
    · exact ae_of_all _ fun _ _ h => (hi h).elim
  have hq0 := N30_2ComponentMaximum.ae_harmonic_zero_of_component_countable_energy hUne hU hK (hrep.mono fun _ h => h.1) hnear hloc
  have hoff (φ : Test U) : ∀ᵐ ω ∂μ, Disjoint (tsupport φ) (K ω) → M ω φ = N ω φ := by
    filter_upwards [hq0,hrep] with ω hzero ⟨hhq,hr⟩ hdis
    have hs : tsupport φ ⊆ (U : Set ℂ) \ K ω := fun z hz => ⟨φ.tsupport_subset hz,fun hk => Set.disjoint_left.1 hdis hz hk⟩
    have he := hr φ hs
    have hInt : ∫ z, q ω z*φ z = 0 := integral_eq_zero_of_ae (ae_of_all _ fun z => by
      change q ω z*φ z = 0
      by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
      · rw [hzero z (hs hz),zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero])
    rw [hInt] at he
    exact sub_eq_zero.1 he
  have hgg₁ : GFF μ h₁ (fun _ => 0) := ⟨inferInstance,hh₁.measurable,by simp only [zero_mul,integral_zero,sub_zero]; exact hh₁.process⟩
  have hgg₂ : GFF μ h₂ (fun _ => 0) := ⟨inferInstance,hh₂.measurable,by simp only [zero_mul,integral_zero,sub_zero]; exact hh₂.process⟩
  have hcut (n : ℕ) : ∃ ζ : Test U, EqOn ζ 1 (exhaustK U n) := by
    obtain ⟨ζ,_,hz⟩ := exists_cutoff_testOn (D := U) (exhaustK U n).isCompact (exhaustK_subset U n)
    exact ⟨ζ,hz⟩
  choose ζ hζ using hcut
  have hMr : ∀ᵐ ω ∂μ, ∀ n, negSobolevSq (1/8) (M ω) (ζ n) < ⊤ := ae_all_iff.2 (fun n =>
    condMean_regular hgg₁ hU (InnerProductSpace.harmonicOnNhd_const (0 : ℝ)) hG hM (by norm_num) (by norm_num) (ζ n))
  have hNr : ∀ᵐ ω ∂μ, ∀ n, negSobolevSq (1/8) (N ω) (ζ n) < ⊤ := ae_all_iff.2 (fun n =>
    condMean_regular hgg₂ hU (InnerProductSpace.harmonicOnNhd_const (0 : ℝ)) hJ hN (by norm_num) (by norm_num) (ζ n))
  have hcl : ∀ᵐ ω ∂μ, closure (K ω) ∩ U ⊆ K ω := hK.mono fun _ hk => by rw [hk.isClosed.closure_eq]; exact inter_subset_left
  exact ae_eq_of_ae_eq_off (ε := 1/8) (by norm_num) (by norm_num) hζ hMr hNr hcl
    (by convert hdim using 1 <;> norm_num) hoff

/-- Global near-trace vanishing is the special case where the same
open neighborhood can be used for every complementary component. -/
theorem ae_eq_of_germ_inputs {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Window} (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) {h₁ h₂ M N : Ω → Fld U}
    (hh₁ : IsZeroBoundaryGFF U h₁ μ) (hh₂ : IsZeroBoundaryGFF U h₂ μ)
    {G J : MeasurableSpace Ω} (hG : G ≤ mΩ) (hJ : J ≤ mΩ)
    (hM : ∀ φ : Test U, (fun ω => M ω φ) =ᵐ[μ] condExp G μ (fun ω => h₁ ω φ))
    (hN : ∀ φ : Test U, (fun ω => N ω φ) =ᵐ[μ] condExp J μ (fun ω => h₂ ω φ))
    {K : Ω → Set ℂ} {q : Ω → ℂ → ℝ}
    (hK : ∀ᵐ ω ∂μ, IsCompact (K ω))
    (hrep : ∀ᵐ ω ∂μ, Harmonic ((U : Set ℂ) \ K ω) (q ω) ∧ Represents (M ω-N ω) ((U : Set ℂ) \ K ω) (q ω))
    (hnear : ∀ᵐ ω ∂μ, ∀ a > 0, ∃ O : Set ℂ, IsOpen O ∧ K ω ⊆ O ∧ O ⊆ U ∧
      ∀ z ∈ ((U : Set ℂ) \ K ω) ∩ O, |q ω z| ≤ a)
    (hdim : ∀ᵐ ω ∂μ, ∀ C, IsCompact C → C ⊆ U → dimH (K ω ∩ C) < ENNReal.ofReal (7/4 : ℝ))
    (hE : ∀ i : CutoffIdx, MeasurableSet[mΩ] {ω | K ω ⊆ interior (fixedCutoff i).F})
    (hz₁ : ∀ (i : CutoffIdx) (f : zsSub U), (ratUnion i.1.2 : Set ℂ) ⊆ U → tsupport f.1 ⊆ (fixedCutoff i).Fᶜ →
      condExp G μ (fun ω => h₁ ω (cmTestOn f)) =ᵐ[μ.restrict {ω | K ω ⊆ interior (fixedCutoff i).F}] 0)
    (hz₂ : ∀ (i : CutoffIdx) (f : zsSub U), (ratUnion i.1.2 : Set ℂ) ⊆ U → tsupport f.1 ⊆ (fixedCutoff i).Fᶜ →
      condExp J μ (fun ω => h₂ ω (cmTestOn f)) =ᵐ[μ.restrict {ω | K ω ⊆ interior (fixedCutoff i).F}] 0) :
    M =ᵐ[μ] N := by
  have hn : ∀ᵐ ω ∂μ, ∀ x ∈ (U : Set ℂ) \ K ω, ∀ a > 0, ∃ O : Set ℂ, IsOpen O ∧ K ω ⊆ O ∧ O ⊆ U ∧
      ∀ z ∈ connectedComponentIn ((U : Set ℂ) \ K ω) x ∩ O, |q ω z| ≤ a := hnear.mono fun ω hw x _ a ha => by
    obtain ⟨O,hO,hKO,hOU,hb⟩ := hw a ha
    exact ⟨O,hO,hKO,hOU,fun z hz => hb z ⟨connectedComponentIn_subset _ _ hz.1,hz.2⟩⟩
  exact ae_eq_of_component_germ_inputs hUne hU hh₁ hh₂ hG hJ hM hN hK hrep hn hdim hE hz₁ hz₂

end IGBlueprint.Lib.N30_2ConditionalUniqueness
