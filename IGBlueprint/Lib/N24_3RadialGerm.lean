import IGBlueprint.Lib.N21_1PairStrongRecovery
import IGBlueprint.Lib.N21_1PairGlobalRadial
import QuantumZipper.Proofs.Probability.GermZeroOne

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib
open QuantumZipper.GermZeroOne

/-- A common almost-sure event with a read at every decreasing Brownian
past has probability zero or one. The actual limsup of raw measurable
reads lies in the uncompleted Brownian germ. -/
theorem brownian_completed_germ_zero_one {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0→Ω→ℝ}
    (hB : IsBrownianReal B P) (hBm : ∀ t,Measurable (B t))
    {A : Set Ω} (hRead : ∀ n,∃ C : Set Ω,MeasurableSet[bmPast B (epsSeq n)] C ∧
      ∀ᵐ ω∂P,ω∈A↔ω∈C) : P A=0∨P A=1 := by
  choose C hCm hCe using hRead
  let E : Set Ω := ⋂ k : ℕ,⋃ n≥k,C n
  have hEm : MeasurableSet[⨅ n,bmPast B (epsSeq n)] E := by
    rw [MeasurableSpace.measurableSet_iInf]
    intro k
    have he : E=⋂ j : ℕ,⋃ n≥(max j k),C n := by
      ext ω
      simp only [E,mem_iInter,mem_iUnion]
      exact ⟨fun h j=>h (max j k),fun h j=>by
        obtain ⟨n,hn,hC⟩ := h j
        exact ⟨n,(le_max_left _ _).trans hn,hC⟩⟩
    rw [he]
    refine MeasurableSet.iInter fun j=>MeasurableSet.biUnion (Set.to_countable _) fun n hn=>?_
    exact bmPast_mono (epsSeq_antitone ((le_max_right j k).trans hn)) _ (hCm n)
  have hEq : A=ᵐ[P] E := by
    filter_upwards [ae_all_iff.2 hCe] with ω he
    change (ω∈A)=(ω∈E)
    apply propext
    simp only [E,mem_iInter,mem_iUnion]
    exact ⟨fun h k=>⟨k,le_rfl,(he k).1 h⟩,fun h=>by
      obtain ⟨n,_,hn⟩ := h 0
      exact (he n).2 hn⟩
  rw [measure_congr hEq]
  exact isTrivialSigma_iInf_bmPast hB hBm E hEm

/-- The restarted radial germ is trivial in its actual specified law.
The strong read recovers each radial prefix from the corresponding
Brownian prefix, and the agreement is used only at the countable cuts. -/
theorem radial_completed_germ_zero_one {q μ : ℝ} {a : CircleWord}
    {ν : Measure Radial} (hLaw : RadialLaw q μ a ν) (hStrong : RadialStrong q μ a)
    {A : Set Radial} (hA : MeasurableSet A)
    (hRead : ∀ n,Known ν (observed (fun r=>r.past (epsSeq n))) A) :
    ν A=0∨ν A=1 := by
  obtain ⟨e,F,X,B,hSDE,hLaw⟩ := hLaw
  letI : MeasurableSpace e.space := e.sigma
  letI := hSDE.1
  have hBm (t : ℝ≥0) : Measurable (B t) := (hSDE.2.2.1.2.1 t).mono (F.le t) le_rfl
  have hRead' (n : ℕ) : ∃ C : Set e.space,MeasurableSet[bmPast B (epsSeq n)] C ∧
      ∀ᵐ ω∂e.law,ω∈X⁻¹' A↔ω∈C := by
    obtain ⟨C,hC,hCe⟩ := hRead n
    obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.1 hC
    obtain ⟨_,G,hG,hGe⟩ := hStrong e F X B hSDE (epsSeq n)
    let Y (ω : e.space) (s : ℝ≥0) := B (min (epsSeq n) s) ω
    have hYm : Measurable[bmPast B (epsSeq n)] Y :=
      measurable_pi_of (g := Y) fun s => measurable_bmPast_coord (min_le_left _ _)
    refine ⟨(G∘Y)⁻¹' S,(hG.comp hYm) hS,?_⟩
    filter_upwards [ae_of_ae_map hLaw.1 (hLaw.2.symm ▸ hCe),hGe] with ω h₁ h₂
    change X ω∈A↔G (Y ω)∈S
    rw [h₂]
    exact h₁
  have h := brownian_completed_germ_zero_one hSDE.2.2.1.1 hBm hRead'
  rwa [←Measure.map_apply hSDE.2.1 hA,hLaw.2] at h

end IGBlueprint.Lib.N24_3
