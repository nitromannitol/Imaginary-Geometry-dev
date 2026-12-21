import IGBlueprint.Lib.N28_1StopKnown

/-! Sequential experiments after antipodal restarts. Every successful
return is readable at its closing stop, and all earlier failed caps
have already been observed. Countable selection preserves the record
stopping property. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N28_1TrialStop

open IGBlueprint IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N28_1StopKnown

theorem recordStop_add_const {P : Measure PlaneRay} {τ : PlaneRay→ℝ}
    (hτ : RecordStop P PlaneRay.past τ) {d : ℝ} (hd : 0≤d) :
    RecordStop P PlaneRay.past (fun a=>τ a+d) := by
  refine ⟨hτ.1.add_const d,fun t=>?_⟩
  obtain ⟨B,hB,hEq⟩ := hτ.2 (t-d)
  refine ⟨B,observed_past_mono (sub_le_self t hd) B hB,?_⟩
  filter_upwards [hEq] with a ha
  change τ a+d≤t ↔ a∈B
  rw [←ha]
  exact le_sub_iff_add_le.symm

/-- A geometric upper bound on every finite failure intersection
implies that one of the actual trials succeeds almost surely. -/
theorem ae_exists_success {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Good : ℕ→Ω→Prop) {r : ℝ≥0∞} (hr : r<1)
    (hstep : ∀ n,P {ω | ∀ i<n+1,¬Good i ω}≤r*P {ω | ∀ i<n,¬Good i ω}) :
    ∀ᵐ ω∂P,∃ i,Good i ω := by
  let E := {ω | ¬∃ i,Good i ω}
  have hfinite (n : ℕ) : P {ω | ∀ i<n,¬Good i ω}≤r^n := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact (measure_mono (subset_univ _)).trans (by simp)
    | succ n ih =>
      have h := (hstep n).trans (mul_le_mul_left_of_nonneg_left ih bot_le)
      simpa [pow_succ,mul_comm] using h
  have hbound (n : ℕ) : P E≤r^n :=
    (measure_mono (show E⊆{ω | ∀ i<n,¬Good i ω} from fun ω (hω : ¬∃ i,Good i ω) i _ h=>hω ⟨i,h⟩)).trans (hfinite n)
  have hlim : Tendsto (fun n : ℕ=>r^n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr
  have hz : P E≤0 := ge_of_tendsto' hlim hbound
  exact (measure_eq_zero_iff_ae_notMem.1 (le_antisymm hz bot_le)).mono fun ω h=>not_not.1 h

/-- The first successful closing is a finite record stop, with no
conditioning on future survival. All earlier failure horizons have
already been reached when a later successful return is observed. -/
theorem first_success_stop {P : Measure PlaneRay}
    (Good : ℕ→PlaneRay→Prop) (S C : ℕ→PlaneRay→ℝ)
    (hSuccess : ∀ n t,Known P (observed (fun a : PlaneRay=>a.past t))
      {a | S n a≤t ∧ Good n a})
    (hFail : ∀ n t,Known P (observed (fun a : PlaneRay=>a.past t))
      {a | C n a≤t ∧ ¬Good n a})
    (horder : ∀ᵐ a∂P,∀ i j,i<j→C i a≤S j a)
    (hex : ∀ᵐ a∂P,∃ i,Good i a) :
    ∃ Z : PlaneRay→ℝ,RecordStop P PlaneRay.past Z ∧
      ∀ᵐ a∂P,∃ n,Good n a ∧ Z a=S n a ∧ (∀ i<n,¬Good i a) := by
  let Z (a : PlaneRay) := if h : ∃ n,Good n a then S (Nat.find h) a else 0
  have hspec : ∀ᵐ a∂P,∃ n,Good n a ∧ Z a=S n a ∧ (∀ i<n,¬Good i a) := by
    filter_upwards [hex] with a ha
    exact ⟨Nat.find ha,Nat.find_spec ha,by dsimp only [Z];rw [dif_pos ha],fun i hi=>Nat.find_min ha hi⟩
  have hknown (t : ℝ) : Known P (observed (fun a : PlaneRay=>a.past t)) {a | Z a≤t} := by
    let G := observed (fun a : PlaneRay=>a.past t)
    choose A hA hAe using fun n=>hSuccess n t
    choose B hB hBe using fun n=>hFail n t
    let V (n : ℕ) := A n ∩ ⋂ i : Fin n,B i
    have hVm (n : ℕ) : MeasurableSet[G] (V n) :=
      (hA n).inter (MeasurableSet.iInter fun i=>hB i)
    refine ⟨⋃ n,V n,MeasurableSet.iUnion hVm,?_⟩
    filter_upwards [hspec,horder,ae_all_iff.2 hAe,ae_all_iff.2 hBe] with a ⟨n,hn,hZ,hprev⟩ hord hAe hBe
    simp only [mem_setOf_eq,mem_iUnion,V,mem_inter_iff,mem_iInter]
    constructor
    · intro hZt
      have hnT : S n a≤t := hZ ▸ hZt
      refine ⟨n,(hAe n).1 ⟨hnT,hn⟩,fun i=>(hBe i).1 ⟨(hord i n i.isLt).trans hnT,hprev i i.isLt⟩⟩
    · rintro ⟨j,hAj,hBj⟩
      have hj := (hAe j).2 hAj
      have he : n=j := by
        rcases lt_trichotomy n j with h|h|h
        · exact (((hBe n).2 (hBj ⟨n,h⟩)).2 hn).elim
        · exact h
        · exact (hprev j h hj.2).elim
      rw [hZ,he]
      exact hj.1
  have hnull (t : ℝ) : NullMeasurableSet {a | Z a≤t} P :=
    nullMeasurableSet_of_known (measurable_past t) (hknown t)
  have hm := measurable_of_Iic (δ:=NullMeasurableSpace PlaneRay P) (f:=Z) hnull
  exact ⟨Z,⟨(show NullMeasurable Z P from fun B hB=>hm hB).aemeasurable,hknown⟩,hspec⟩

end IGBlueprint.Lib.N28_1TrialStop

#print axioms IGBlueprint.Lib.N28_1TrialStop.recordStop_add_const
#print axioms IGBlueprint.Lib.N28_1TrialStop.ae_exists_success
#print axioms IGBlueprint.Lib.N28_1TrialStop.first_success_stop
