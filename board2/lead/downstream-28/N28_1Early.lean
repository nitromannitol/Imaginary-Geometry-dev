import IGBlueprint.RadialMarkov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic

/-! Stationary finite first-success stops yield a deterministic sequence
of starting times whose successful stops tend almost surely to minus
infinity. This converts the actual repeated-trial construction to the
simultaneous early-loop conclusion of 28.1. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N28_1Early

/-- A finite delay law invariant under deterministic starting time
provides one sequence of successful record stops tending to minus
infinity on a single event. -/
theorem early_success_stops {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] (past : Ω→ℝ→H) (Good : Ω→ℝ→Prop)
    (Z : ℝ→Ω→ℝ) (hstop : ∀ T,RecordStop P past (Z T))
    (hgood : ∀ T,∀ᵐ ω∂P,Good ω (Z T ω))
    (hdelay : ∀ T,(P.map (fun ω=>Z T ω-T))=P.map (Z 0)) :
    ∃ S : ℕ→Ω→ℝ,(∀ n,RecordStop P past (S n)) ∧
      ∀ᵐ ω∂P,(∀ n,Good ω (S n ω)) ∧ Tendsto (fun n=>S n ω) atTop atBot := by
  let μ := P.map (Z 0)
  let E (n : ℕ) : Set ℝ := Ici (n:ℝ)
  have hAnti : Antitone E := fun n m hnm=>Ici_subset_Ici.2 (by exact_mod_cast hnm)
  have hEmpty : (⋂ n,E n)=∅ := by
    ext x
    simp only [mem_iInter,E,mem_Ici,mem_empty_iff_false,iff_false]
    intro h
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact hn.not_ge (h n)
  have ht : Tendsto (fun n=>μ (E n)) atTop (𝓝 0) := by
    have hlim := tendsto_measure_iInter_atTop (μ:=μ) (fun n=>(show MeasurableSet (E n) from measurableSet_Ici).nullMeasurableSet)
        hAnti ⟨0,measure_ne_top _ _⟩
    rw [hEmpty,measure_empty] at hlim
    exact hlim
  have hex (n : ℕ) : ∃ m : ℕ,μ (E m)<((2:ℝ≥0∞)⁻¹)^n := by
    obtain ⟨m,hm⟩ := eventually_atTop.1 (ht.eventually (Iio_mem_nhds (ENNReal.pow_pos (ENNReal.inv_pos.2 (by norm_num : (2:ℝ≥0∞)≠⊤)) n)))
    exact ⟨m,hm m le_rfl⟩
  choose K hK using hex
  let T (n : ℕ) := -(n:ℝ)-(K n:ℝ)
  let S (n : ℕ) := Z (T n)
  let bad (n : ℕ) : Set Ω := {ω | -(n:ℝ)≤S n ω}
  have hbad (n : ℕ) : P (bad n)=μ (E (K n)) := by
    have he : bad n=(fun ω=>Z (T n) ω-T n) ⁻¹' E (K n) := by
      ext ω
      simp only [bad,S,T,E,mem_setOf_eq,mem_preimage,mem_Ici]
      constructor <;> intro h <;> linarith
    rw [he,←Measure.map_apply_of_aemeasurable ((hstop (T n)).1.sub_const _) measurableSet_Ici,hdelay]
  have hs : (∑' n,P (bad n))≠∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum fun n=>(hbad n).trans_le (hK n).le)
    rw [ENNReal.tsum_geometric_two]
    norm_num
  refine ⟨S,fun n=>hstop (T n),?_⟩
  filter_upwards [ae_all_iff.2 (fun n=>hgood (T n)),ae_eventually_notMem hs] with ω hG hω
  refine ⟨hG,tendsto_atBot.2 fun b=>?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (-b)
  filter_upwards [hω,eventually_ge_atTop N] with n hn hnn
  have hn' : S n ω< -(n:ℝ) := lt_of_not_ge hn
  have hnn' : (N:ℝ)≤n := by exact_mod_cast hnn
  linarith

end IGBlueprint.Lib.N28_1Early

#print axioms IGBlueprint.Lib.N28_1Early.early_success_stops
