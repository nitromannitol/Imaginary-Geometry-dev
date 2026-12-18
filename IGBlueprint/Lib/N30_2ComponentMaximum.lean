import IGBlueprint.Lib.N30_2ComponentEnergy
import IGBlueprint.Lib.N30_2CountableCutoffs

/-! The boundary maximum argument needs uniform near-trace vanishing
separately in each component, as in the original proof. Restrict the
completed energy approximants to the component before applying the
existing positive-part argument. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB InteractingSLE.Sobolev

namespace IGBlueprint.Lib.N30_2ComponentMaximum

open N30_2CountableCutoffs N30_2ComponentTest N30_2ComponentEnergy N30_2EnergyTesting
open N30_2BoundaryUniqueness N30_2EnergyHarmonic N30_2CompletedMultiplier

/-- The indicator of one component preserves harmonicity on the
entire original open complement. -/
theorem harmonic_indicator_component {W : Set ℂ} (hW : IsOpen W) (x : ℂ) {q : ℂ → ℝ}
    (hh : InnerProductSpace.HarmonicOnNhd q W) :
    InnerProductSpace.HarmonicOnNhd ((connectedComponentIn W x).indicator q) W := by
  let C := connectedComponentIn W x
  have hC : IsOpen C := hW.connectedComponentIn
  have hCc : IsOpen (W \ C) := isOpen_diff_connectedComponentIn hW x
  intro z hz
  by_cases hc : z ∈ C
  · have he : C.indicator q =ᶠ[𝓝 z] q := (show ∀ᶠ w in 𝓝 z, w ∈ C from hC.mem_nhds hc).mono fun w hw => indicator_of_mem hw q
    exact (InnerProductSpace.harmonicAt_congr_nhds he).2 (hh z hz)
  · have he : C.indicator q =ᶠ[𝓝 z] (fun _ => 0) := (show ∀ᶠ w in 𝓝 z, w ∈ W \ C from hCc.mem_nhds ⟨hz,hc⟩).mono fun w hw => indicator_of_notMem hw.2 q
    exact (InnerProductSpace.harmonicAt_congr_nhds he).2 (InnerProductSpace.harmonicOnNhd_const (0:ℝ) z hz)

/-- The precise component-wise near-trace estimate is sufficient for
original-boundary uniqueness using the fixed countable energy cutoffs. -/
theorem harmonic_zero_of_component_countable_energy {U : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty)
    (hU : ZBAdmissible U) {K : Set ℂ} (hK : IsCompact K) {q : ℂ → ℝ}
    (hh : InnerProductSpace.HarmonicOnNhd q ((U : Set ℂ) \ K))
    (hnear : ∀ x ∈ (U : Set ℂ) \ K, ∀ a > 0, ∃ O : Set ℂ, IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧
      ∀ z ∈ connectedComponentIn ((U : Set ℂ) \ K) x ∩ O, |q z| ≤ a)
    (hloc : ∀ i : CutoffIdx, K ⊆ interior (fixedCutoff i).F → (ratUnion i.1.2 : Set ℂ) ⊆ U →
      ∃ v : supportedEnergy U (fixedCutoff i).Fᶜ, EnergyRep v.1 (fun z => (fixedCutoff i).ψ z*q z)) :
    ∀ x ∈ (U : Set ℂ) \ K, q x = 0 := by
  intro x hx
  let W := (U : Set ℂ) \ K
  let C := connectedComponentIn W x
  have hW : IsOpen W := U.isOpen.sdiff hK.isClosed
  have hC : IsOpen C := hW.connectedComponentIn
  let qC := C.indicator q
  have hhC : InnerProductSpace.HarmonicOnNhd qC W := harmonic_indicator_component hW x hh
  have hnearC (a : ℝ) (ha : 0 < a) : ∃ O : Set ℂ, IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧
      ∀ z ∈ W ∩ O, |qC z| ≤ a := by
    obtain ⟨O,hO,hKO,hOU,hn⟩ := hnear x hx a ha
    refine ⟨O,hO,hKO,hOU,fun z hz => ?_⟩
    by_cases hzC : z ∈ C
    · change |C.indicator q z| ≤ a
      rw [indicator_of_mem hzC]
      exact hn z ⟨hzC,hz.2⟩
    · change |C.indicator q z| ≤ a
      rw [indicator_of_notMem hzC,abs_zero]
      exact ha.le
  have hlocC (i : CutoffIdx) (hiK : K ⊆ interior (fixedCutoff i).F) (hiU : (ratUnion i.1.2 : Set ℂ) ⊆ U) :
      ∃ w : supportedEnergy U (fixedCutoff i).Fᶜ, EnergyRep w.1 (fun z => (fixedCutoff i).ψ z*qC z) := by
    obtain ⟨v,hv⟩ := hloc i hiK hiU
    have hp : ContinuousOn (fun z => (fixedCutoff i).ψ z*q z) U :=
      continuousOn_exterior_mul hh (retargetCutoff (fixedCutoff i) hiK subset_rfl)
    have hBW : (U : Set ℂ) ∩ (fixedCutoff i).Fᶜ ⊆ W := fun z hz => ⟨hz.1,fun h => hz.2 (interior_subset (hiK h))⟩
    obtain ⟨w,hw⟩ := exists_component_energyRep hUne hU hW hBW x v hp hv
    refine ⟨w,N30_2EnergyHarmonic.EnergyRep.congr hw (fun z _ => ?_)⟩
    by_cases hz : z ∈ C <;> simp [qC,C,hz]
  have h0 := harmonic_zero_of_countable_energy hUne hU hK hhC hnearC hlocC x hx
  change C.indicator q x = 0 at h0
  rwa [indicator_of_mem (mem_connectedComponentIn hx)] at h0

/-- Countably localized energy estimates give a simultaneous
component-wise maximum argument on the random compact complement. -/
theorem ae_harmonic_zero_of_component_countable_energy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U)
    {K : Ω → Set ℂ} {q : Ω → ℂ → ℝ}
    (hK : ∀ᵐ ω ∂P, IsCompact (K ω)) (hh : ∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (q ω) ((U : Set ℂ) \ K ω))
    (hnear : ∀ᵐ ω ∂P, ∀ x ∈ (U : Set ℂ) \ K ω, ∀ a > 0, ∃ O : Set ℂ, IsOpen O ∧ K ω ⊆ O ∧ O ⊆ U ∧
      ∀ z ∈ connectedComponentIn ((U : Set ℂ) \ K ω) x ∩ O, |q ω z| ≤ a)
    (hloc : ∀ i : CutoffIdx, ∀ᵐ ω ∂P, K ω ⊆ interior (fixedCutoff i).F → (ratUnion i.1.2 : Set ℂ) ⊆ U →
      ∃ v : supportedEnergy U (fixedCutoff i).Fᶜ, EnergyRep v.1 (fun z => (fixedCutoff i).ψ z*q ω z)) :
    ∀ᵐ ω ∂P, ∀ z ∈ (U : Set ℂ) \ K ω, q ω z = 0 := by
  have hlocs := ae_all_iff.2 hloc
  filter_upwards [hK,hh,hnear,hlocs] with ω hk hhw hn hl
  exact harmonic_zero_of_component_countable_energy hUne hU hk hhw hn hl

end IGBlueprint.Lib.N30_2ComponentMaximum
