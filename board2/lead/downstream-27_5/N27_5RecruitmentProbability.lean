import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Analysis.SpecificLimits.Basic

/-! Repeated independent ordinary helpers realize a positive conditional
covering probability. A single deterministic sequence of area-typical
seeds can hit the positive-probability seed sets of all countably many
measurable receiver tests. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N27_5RecruitmentProbability

/-- The infinite independent sequence hits every given measurable
positive-probability event at least once almost surely. -/
theorem ae_exists_hit {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]
    {E : Set A} (hE : MeasurableSet E) (hpos : 0<ν E) :
    ∀ᵐ a∂Measure.infinitePi (fun _ : ℕ=>ν),∃ n,a n∈E := by
  let μ := Measure.infinitePi (fun _ : ℕ=>ν)
  let B : Set (ℕ→A) := {a | ¬∃ n,a n∈E}
  have hle (n : ℕ) : μ B≤(ν Eᶜ)^n := by
    calc
      μ B≤μ (Set.pi (↑(Finset.range n):Set ℕ) (fun _=>Eᶜ)) := by
        apply measure_mono
        intro a ha i hi
        exact fun hiE=>ha ⟨i,hiE⟩
      _=(ν Eᶜ)^n := by
        rw [Measure.infinitePi_pi _ (fun _ _=>hE.compl)]
        simp
  have hlt : ν Eᶜ<1 := by
    rw [prob_compl_eq_one_sub hE]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  have h0 : μ B=0 := le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
      (Eventually.of_forall hle)) bot_le
  exact ae_iff.2 h0

/-- A countable family of measurable positive-area tests, depending on
an arbitrary original sample, admits one deterministic seed sequence
which hits every positive section for almost every original sample.
A single choice serves all tests, including random observed subarcs. -/
theorem exists_fixed_seed_list {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure A} [IsProbabilityMeasure ν]
    (E : ℕ→Set (Ω×A)) (hE : ∀ i,MeasurableSet (E i)) :
    ∃ a : ℕ→A,∀ᵐ ω∂P,∀ i,0<ν {x | (ω,x)∈E i}→∃ n,(ω,a n)∈E i := by
  let Q := Measure.infinitePi (fun _ : ℕ=>ν)
  let G (i : ℕ) (ω : Ω) (a : ℕ→A) := 0<ν {x | (ω,x)∈E i}→∃ n,(ω,a n)∈E i
  have hG (i : ℕ) : MeasurableSet {p : Ω×(ℕ→A) | G i p.1 p.2} := by
    have hm : Measurable (fun ω : Ω=>ν {x | (ω,x)∈E i}) :=
      Kernel.measurable_kernel_prodMk_left (κ:=Kernel.const Ω ν) (hE i)
    have hp : MeasurableSet {p : Ω×(ℕ→A) | 0<ν {x | (p.1,x)∈E i}} :=
      measurableSet_lt measurable_const (hm.comp measurable_fst)
    have hs : MeasurableSet {p : Ω×(ℕ→A) | ∃ n,(p.1,p.2 n)∈E i} := by
      rw [show {p : Ω×(ℕ→A) | ∃ n,(p.1,p.2 n)∈E i} =
        ⋃ n : ℕ,{p | (p.1,p.2 n)∈E i} by ext; simp]
      exact MeasurableSet.iUnion fun n=>
        (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)) (hE i)
    exact hp.compl.union hs
  have hAll (i : ℕ) : ∀ᵐ ω∂P,∀ᵐ a∂Q,G i ω a := by
    apply ae_of_all
    intro ω
    by_cases hp : 0<ν {x | (ω,x)∈E i}
    · have hm : MeasurableSet {x | (ω,x)∈E i} := measurable_prodMk_left (hE i)
      exact (ae_exists_hit hm hp).mono (fun a ha _=>ha)
    · exact ae_of_all _ fun a h=>False.elim (hp h)
  have hSwap (i : ℕ) : ∀ᵐ a∂Q,∀ᵐ ω∂P,G i ω a :=
    (Measure.ae_ae_comm (hG i)).1 (hAll i)
  have hSeq : ∀ᵐ a∂Q,∀ i,∀ᵐ ω∂P,G i ω a := ae_all_iff.2 hSwap
  obtain ⟨a,ha⟩ := hSeq.exists
  exact ⟨a,ae_all_iff.2 ha⟩

/-- Positive integrated nonnegative covering probability is equivalent
to a positive-measure set of seeds with positive covering probability. -/
theorem positive_integrated_iff {A : Type*} [MeasurableSpace A] {ν : Measure A}
    {f : A→ℝ≥0∞} (hf : Measurable f) :
    0<(∫⁻ a,f a∂ν)↔0<ν {a | 0<f a} := by
  rw [pos_iff_ne_zero,pos_iff_ne_zero,lintegral_eq_zero_iff hf,ae_iff]
  congr 2
  ext a
  simp [pos_iff_ne_zero]

end IGBlueprint.Lib.N27_5RecruitmentProbability

#print axioms IGBlueprint.Lib.N27_5RecruitmentProbability.ae_exists_hit
#print axioms IGBlueprint.Lib.N27_5RecruitmentProbability.exists_fixed_seed_list
#print axioms IGBlueprint.Lib.N27_5RecruitmentProbability.positive_integrated_iff
