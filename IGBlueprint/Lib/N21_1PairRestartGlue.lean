import IGBlueprint.Lib.N21_1PairRandom
import InteractingSLE.Spec.Sec2.RestartMarkov

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N21_1Pair

open QuantumZipper.StrongMarkov InteractingSLE.Sec2.Restart

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ}

/-- Restart the filtered Brownian motion without changing measure. -/
theorem filteredBrownian_restart [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    IsFilteredBrownianReal (restartFiltration F τ hτ) (smShift B τ) P := by
  simpa only [cond_univ] using isFilteredBrownianReal_restart_cond hB hBc hτ
    (A := univ) MeasurableSet.univ (by rw [measure_univ]; exact one_ne_zero)

/-- The completed initial null-set property passes to the restarted
filtration, as the original initial observation is contained in the stopped
observation. -/
theorem null_restart {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    (A : Set Ω) (hA : MeasurableSet A) (hA0 : P A = 0) :
    MeasurableSet[restartFiltration F τ hτ 0] A := by
  rw [restartFiltration_zero hτ]
  refine ⟨le_iSup (fun i => F i) 0 _ (hnull A hA hA0), fun i => ?_⟩
  exact (((F.mono bot_le) _ (hnull A hA hA0))).inter (hτ i)

/-- A continuous adapted restarted process can be pasted at the original
stopping time while preserving measurability at every original clock time.
The upper dyadic approximation of the stop ensures that each approximating
readout uses only the part of the restarted trajectory already observable at
that deterministic time. -/
theorem measurable_paste_restart {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    {X Y : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable[F t] (X t))
    (hYm : ∀ t, Measurable[restartFiltration F τ hτ t] (Y t))
    (hYc : ∀ ω, Continuous (Y · ω)) (t : ℝ≥0) :
    Measurable[F t] (fun ω => if τ ω ≤ t then Y (t-τ ω) ω else X t ω) := by
  classical
  let Z (n : ℕ) (ω : Ω) := if τ ω ≤ t then Y (t - dyadicTime τ n ω) ω else X t ω
  have hτt : MeasurableSet[F t] {ω | τ ω ≤ t} := by
    simpa only [WithTop.coe_le_coe] using hτ t
  have hZm (n : ℕ) : Measurable[F t] (Z n) := by
    intro U hU
    let A := {ω | ¬ τ ω ≤ t} ∩ (X t) ⁻¹' U
    let C := {ω | τ ω ≤ t} ∩ {ω | ¬dyadicTime τ n ω ≤ t} ∩ (Y 0) ⁻¹' U
    let r (k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2^n
    let D (k : ℕ) := {ω | dyadicTime τ n ω = r k ∧ r k ≤ t} ∩ (Y (t-r k)) ⁻¹' U
    have hA : MeasurableSet[F t] A := hτt.compl.inter (hXm t hU)
    have hτn := isStoppingTime_dyadicTime hτ n
    have hτnt : MeasurableSet[F t] {ω | dyadicTime τ n ω ≤ t} := by
      simpa only [WithTop.coe_le_coe] using hτn t
    have hY0 := hYm 0 hU
    rw [restartFiltration_zero hτ] at hY0
    have hC₀ : MeasurableSet[F t] ((Y 0) ⁻¹' U ∩ {ω | τ ω ≤ t}) := by
      simpa only [WithTop.coe_le_coe] using hY0.2 t
    have hC : MeasurableSet[F t] C := by
      have heq : C = ((Y 0) ⁻¹' U ∩ {ω | τ ω ≤ t}) ∩ {ω | ¬dyadicTime τ n ω ≤ t} := by
        ext ω; simp [C, and_left_comm, and_assoc, and_comm]
      rw [heq]
      exact hC₀.inter hτnt.compl
    have hD (k : ℕ) : MeasurableSet[F t] (D k) := by
      by_cases hk : r k ≤ t
      · let v := t-r k
        have hYv := hYm v hU
        rw [restartFiltration_apply] at hYv
        have hYvt : MeasurableSet[F t] ((Y v) ⁻¹' U ∩ {ω | τ ω+v ≤ t}) := by
          simpa only [WithTop.coe_le_coe] using hYv.2 t
        have hτeq : MeasurableSet[F t] {ω | dyadicTime τ n ω = r k} := by
          have h := hτn.measurableSet_eq (r k)
          exact (F.mono hk) _ (by simpa only [WithTop.coe_inj] using h)
        have heq : D k = {ω | dyadicTime τ n ω = r k} ∩ ((Y v) ⁻¹' U ∩ {ω | τ ω+v ≤ t}) := by
          ext ω
          change (dyadicTime τ n ω = r k ∧ r k ≤ t) ∧ Y (t-r k) ω ∈ U ↔
            dyadicTime τ n ω = r k ∧ (Y v ω ∈ U ∧ τ ω+v ≤ t)
          constructor
          · rintro ⟨⟨he,-⟩,hy⟩
            have hle := (QuantumZipper.ItoLite.le_dyadicCeil n (τ ω)).trans_eq he
            have hsum : τ ω + (t-r k) ≤ r k + (t-r k) := by gcongr
            exact ⟨he,hy,hsum.trans_eq (add_tsub_cancel_of_le hk)⟩
          · rintro ⟨he,hy,-⟩
            exact ⟨⟨he,hk⟩,hy⟩
        rw [heq]
        exact hτeq.inter hYvt
      · have heq : D k = ∅ := by ext ω; simp [D,hk]
        rw [heq]; exact @MeasurableSet.empty Ω (F t)
    have heq : Z n ⁻¹' U = A ∪ C ∪ ⋃ k, D k := by
      ext ω
      by_cases hτω : τ ω ≤ t
      · by_cases hτω' : dyadicTime τ n ω ≤ t
        · obtain ⟨k,hk⟩ : ∃ k : ℕ, dyadicTime τ n ω = r k :=
            ⟨⌈τ ω * 2^n⌉₊, rfl⟩
          constructor
          · intro h
            right
            exact mem_iUnion.2 ⟨k,⟨⟨hk,hk ▸ hτω'⟩, by simpa [Z,hτω,hk] using h⟩⟩
          · intro h
            rcases h with (h | h) | h
            · exact (h.1 hτω).elim
            · exact (h.1.2 hτω').elim
            · obtain ⟨k,hk'⟩ := mem_iUnion.1 h
              simpa [Z,hτω,hk'.1.1] using hk'.2
        · have hh : t-dyadicTime τ n ω = 0 := tsub_eq_zero_of_le (le_of_not_ge hτω')
          constructor
          · intro h
            exact Or.inl (Or.inr ⟨⟨hτω,hτω'⟩,by simpa [Z,hτω,hh] using h⟩)
          · intro h
            rcases h with (h | h) | h
            · exact (h.1 hτω).elim
            · simpa [Z,hτω,hh] using h.2
            · obtain ⟨k,hk⟩ := mem_iUnion.1 h
              exact (hτω' (hk.1.1.symm ▸ hk.1.2)).elim
      · constructor
        · intro h
          exact Or.inl (Or.inl ⟨hτω,by simpa [Z,hτω] using h⟩)
        · intro h
          rcases h with (h | h) | h
          · simpa [Z,hτω] using h.2
          · exact (hτω h.1.1).elim
          · obtain ⟨k,hk⟩ := mem_iUnion.1 h
            have hh : τ ω ≤ dyadicTime τ n ω := QuantumZipper.ItoLite.le_dyadicCeil n (τ ω)
            rw [hk.1.1] at hh
            exact (hτω (hh.trans hk.1.2)).elim
    rw [heq]
    exact (hA.union hC).union (MeasurableSet.iUnion hD)
  let L (ω : Ω) := limUnder atTop (fun n => Z n ω)
  have hLm : Measurable[F t] L := by
    letI : MeasurableSpace Ω := F t
    exact (StronglyMeasurable.limUnder (l := atTop) (fun n => (hZm n).stronglyMeasurable)).measurable
  have hE : L = fun ω => if τ ω ≤ t then Y (t-τ ω) ω else X t ω := by
    funext ω
    have hlim : Tendsto (fun n => Z n ω) atTop (𝓝 (if τ ω ≤ t then Y (t-τ ω) ω else X t ω)) := by
      by_cases hω : τ ω ≤ t
      · have hc : Continuous (fun u : ℝ≥0 => t-u) := continuous_real_toNNReal.comp
          (continuous_const.sub NNReal.continuous_coe)
        have hcomp := ((hYc ω).continuousAt (x := t-τ ω)).tendsto.comp
          (hc.continuousAt.tendsto.comp (QuantumZipper.ItoLite.tendsto_dyadicCeil (τ ω)))
        change Tendsto (fun n => Y (t - QuantumZipper.ItoLite.dyadicCeil n (τ ω)) ω) atTop (𝓝 (Y (t-τ ω) ω)) at hcomp
        simpa only [Z,hω,if_true,dyadicTime] using hcomp
      · simpa only [Z,hω,if_false] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => X t ω) atTop (𝓝 (X t ω)))
    exact hlim.limUnder_eq
  rw [← hE]
  exact hLm

/-- Continuity across the stopping time follows from matching the common
initial state, including when the stop occurs at zero. -/
theorem continuous_paste_restart {τ : Ω → ℝ≥0} {X Y : ℝ≥0 → Ω → ℝ}
    (hXc : ∀ ω, Continuous (X · ω)) (hYc : ∀ ω, Continuous (Y · ω))
    (h0 : ∀ ω, Y 0 ω = X (τ ω) ω) (ω : Ω) :
    Continuous (fun t => if τ ω ≤ t then Y (t-τ ω) ω else X t ω) := by
  have hc : Continuous (fun t : ℝ≥0 => t-τ ω) := continuous_real_toNNReal.comp
    (NNReal.continuous_coe.sub continuous_const)
  refine Continuous.if_le ((hYc ω).comp hc) (hXc ω) continuous_const continuous_id ?_
  intro t ht
  change τ ω = t at ht
  simp [← ht,h0]

end IGBlueprint.Lib.N21_1Pair
