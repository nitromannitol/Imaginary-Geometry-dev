import IGBlueprint.Lib.N24_3RightGermStop
import IGBlueprint.Lib.N22_1ExitClock

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N22_1 N20_0 N21_3
open QuantumZipper.GermZeroOne

/-- The deterministic countable limsup of later reads is known from
each of the later retained histories, under any continuous ray law.
This does not use the original source event or its null sets. -/
theorem absolute_limsup_later_known {P : Measure PlaneRay}
    (hc : ∀ᵐ e∂P,e∈planeCont) (s : ℝ)
    {D : ℕ→Set PlaneRay} (hD : ∀ n,MeasurableSet (D n)) (k : ℕ) :
    Known P (observed (fun e=>e.absolute (s+epsSeq k)))
      (⋂ j : ℕ,⋃ n≥j,(strictAbsoluteRead (s+epsSeq n))⁻¹' D n) := by
  let C : Set PlaneRay := ⋂ j : ℕ,⋃ n≥max j k,(strictAbsoluteRead (s+epsSeq n))⁻¹' D n
  have hC : MeasurableSet C := MeasurableSet.iInter fun j=>
    MeasurableSet.biUnion (Set.to_countable _) fun n _=>(measurable_strictAbsoluteRead _) (hD n)
  refine ⟨(fun e=>e.absolute (s+epsSeq k))⁻¹' C,MeasurableSpace.measurableSet_comap.2 ⟨_,hC,rfl⟩,?_⟩
  filter_upwards [hc] with e he
  simp only [C,mem_iInter,mem_iUnion,mem_preimage]
  constructor
  · intro h j
    obtain ⟨n,hn,hDn⟩ := h (max j k)
    have hle : s+(epsSeq n:ℝ)≤ s+epsSeq k :=
      add_le_add_right (by exact_mod_cast epsSeq_antitone ((le_max_right j k).trans hn)) s
    refine ⟨n,hn,?_⟩
    rw [strictAbsoluteRead_eq he hle]
    simpa [strictAbsoluteRead,planeContinuous,he] using hDn
  · intro h j
    obtain ⟨n,hn,hDn⟩ := h j
    have hle : s+(epsSeq n:ℝ)≤ s+epsSeq k :=
      add_le_add_right (by exact_mod_cast epsSeq_antitone ((le_max_right j k).trans hn)) s
    refine ⟨n,(le_max_left j k).trans hn,?_⟩
    rw [strictAbsoluteRead_eq he hle] at hDn
    simpa [strictAbsoluteRead,planeContinuous,he] using hDn

/-- Combine the countable fixed-index dominated experiments. On
survival, the anchor integer is itself a Borel read of the supplied
absolute prefix. On an already exited sample all later reads equal
the same frozen prefix, so the common limsup can be used directly. -/
theorem absolute_right_germ_anchor_sum {P : Measure PlaneRay} {ν : ℤ→Measure PlaneRay}
    (hAc : P≪Measure.sum ν) (s : ℝ) (V : Window)
    (hCont : ∀ i,∀ᵐ e∂ν i,e∈planeCont)
    (hStop : ∀ i,∀ᵐ e∂ν i,e.stoppedAt V)
    (hIndex : ∀ i,∀ᵐ e∂ν i,s<e.exitTime V→e.index s=i)
    (hRC : ∀ i,∀ A : Set PlaneRay,
      (∀ n,Known (ν i) (observed (fun e=>e.absolute (s+epsSeq n))) A)→
      Known (ν i) (observed (fun e=>e.absolute s)) A)
    {A : Set PlaneRay}
    (hKnown : ∀ n,Known P (observed (fun e=>e.absolute (s+epsSeq n))) A) :
    Known P (observed (fun e=>e.absolute s)) A := by
  have hD (n : ℕ) : ∃ D : Set PlaneRay,MeasurableSet D ∧
      ∀ᵐ e∂P,e∈A↔e.absolute (s+epsSeq n)∈D := by
    obtain ⟨C,hC,hCe⟩ := hKnown n
    obtain ⟨D,hD,rfl⟩ := MeasurableSpace.measurableSet_comap.1 hC
    exact ⟨D,hD,hCe⟩
  choose D hDm hDe using hD
  let C : Set PlaneRay := ⋂ j : ℕ,⋃ n≥j,(strictAbsoluteRead (s+epsSeq n))⁻¹' D n
  have hPc : ∀ᵐ e∂P,e∈planeCont := hAc.ae_le (Measure.ae_sum_iff.2 hCont)
  have hCA : ∀ᵐ e∂P,e∈A↔e∈C := by
    filter_upwards [ae_all_iff.2 hDe,hPc] with e he hc
    simp only [C,mem_iInter,mem_iUnion,mem_preimage,strictAbsoluteRead,planeContinuous,if_pos hc,←he]
    exact ⟨fun h n=>⟨n,le_rfl,h⟩,fun h=>by obtain ⟨n,_,hn⟩ := h 0;exact hn⟩
  have hR (i : ℤ) : ∃ E : Set PlaneRay,MeasurableSet E ∧
      ∀ᵐ e∂ν i,e∈C↔e.absolute s∈E := by
    obtain ⟨E,hE,hEe⟩ := hRC i C (absolute_limsup_later_known (hCont i) s hDm)
    obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.1 hE
    exact ⟨S,hS,hEe⟩
  choose E hEm hEe using hR
  let I (e : PlaneRay) := (planeContinuous e).index s
  have hI : Measurable I := by
    simp_rw [I,turnIndex_eq]
    exact measurable_turnIndex.comp (measurable_planeEval measurable_planeContinuous planeContinuous_cont measurable_const).1
  let E₀ : Set PlaneRay := ⋂ j : ℕ,⋃ n≥j,D n
  have hE₀ : MeasurableSet E₀ := MeasurableSet.iInter fun j=>MeasurableSet.biUnion (Set.to_countable _) fun n _=>hDm n
  let S : Set PlaneRay := (hitPast V∩E₀)∪((hitPast V)ᶜ∩⋃ i : ℤ, I⁻¹' {i}∩E i)
  have hS : MeasurableSet S := (measurableSet_hitPast V |>.inter hE₀).union
    ((measurableSet_hitPast V).compl.inter (MeasurableSet.iUnion fun i=>
      (hI (measurableSet_singleton i)).inter (hEm i)))
  have hRead (i : ℤ) : ∀ᵐ e∂ν i,e∈C↔e.absolute s∈S := by
    filter_upwards [hCont i,hStop i,hIndex i,hEe i] with e hc hs hi he
    have hcs : e.absolute s∈planeCont := ⟨⟨hc.1.1.comp (continuous_const.min continuous_id),
      hc.1.2.comp (continuous_const.min continuous_id)⟩,hc.2.comp (continuous_const.min continuous_id)⟩
    have hHit := hitPast_absolute_iff hc hs.1 hs.2.1 (s:=s)
    by_cases h : e.exitTime V≤ s
    · have heq (n : ℕ) : strictAbsoluteRead (s+epsSeq n) e=e.absolute s := by
        have hns : e.exitTime V≤ s+epsSeq n := h.trans (le_add_of_nonneg_right (epsSeq n).coe_nonneg)
        rw [strictAbsoluteRead,planeContinuous,if_pos hc,←hs.2.2]
        unfold PlaneRay.exitRay
        simp only [absolute_absolute,min_eq_left hns,min_eq_left h]
      simp [C,S,E₀,heq,hHit,h]
    · have hIdx : I (e.absolute s)=i := by
        change (planeContinuous (e.absolute s)).index s=i
        rw [planeContinuous,if_pos hcs]
        have hidx : (e.absolute s).index s=e.index s := by simp [PlaneRay.index,PlaneRay.absolute]
        exact hidx.trans (hi (lt_of_not_ge h))
      simpa [S,hHit,h,hIdx] using he
  refine ⟨(fun e=>e.absolute s)⁻¹' S,MeasurableSpace.measurableSet_comap.2 ⟨_,hS,rfl⟩,?_⟩
  filter_upwards [hCA,hAc.ae_le (Measure.ae_sum_iff.2 hRead)] with e h1 h2
  exact h1.trans h2

end IGBlueprint.Lib.N24_3
