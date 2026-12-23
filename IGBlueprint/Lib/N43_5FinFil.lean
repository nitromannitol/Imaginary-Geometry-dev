import IGBlueprint.Lib.N43_5FinBlk

/-!
# Node 43.5: `FillStep`

A test is cut into small pieces. The mean on the pieces near the first removed set is close to the mean given the first record, the
mean on the pieces near the second removed set is close to the mean given the second record (`near_sum`), and the mean on the other
pieces is read from the two records (`off_known`). So the mean on every test is a limit of functions of the two records.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint
open InteractingSLE.WangWu (pouTest)

theorem meas_filter {Ω κ : Type} [MeasurableSpace Ω] (I : Finset κ) (p : Ω → κ → Prop)
    (hp : ∀ k, MeasurableSet {h | p h k}) (Q : Finset κ) : MeasurableSet {h | I.filter (p h) = Q} := by
  by_cases hQ : Q ⊆ I
  · have e : {h | I.filter (p h) = Q} = ⋂ k ∈ I, {h | p h k ↔ k ∈ Q} := by
      ext h
      simp only [mem_iInter]
      constructor
      · intro (hh : I.filter (p h) = Q) k hk
        show p h k ↔ k ∈ Q
        rw [← hh, Finset.mem_filter]
        exact ⟨fun h1 => ⟨hk, h1⟩, fun h1 => h1.2⟩
      · intro hh
        show I.filter (p h) = Q
        ext k
        rw [Finset.mem_filter]
        exact ⟨fun h1 => (hh k h1.1).1 h1.2, fun h1 => ⟨hQ h1, (hh k (hQ h1)).2 h1⟩⟩
    rw [e]
    refine Finset.measurableSet_biInter _ fun k _ => ?_
    by_cases hk : k ∈ Q
    · convert hp k using 1
      ext h
      exact ⟨fun h1 => h1.2 hk, fun h1 => ⟨fun _ => hk, fun _ => h1⟩⟩
    · convert (hp k).compl using 1
      ext h
      exact ⟨fun h1 h2 => hk (h1.1 h2), fun h1 => ⟨fun h2 => absurd h2 h1, fun h2 => absurd h2 hk⟩⟩
  · convert MeasurableSet.empty using 1
    refine eq_empty_iff_forall_notMem.2 fun h hh => hQ ?_
    rw [← (hh : I.filter (p h) = Q)]
    exact Finset.filter_subset _ _

/-- An event which is decided by a function with countably many values. -/
theorem meas_cases {Ω κ : Type} [MeasurableSpace Ω] [Countable κ] {A : Ω → κ} (hA : ∀ Q, MeasurableSet {h | A h = Q})
    {p : κ → Ω → Prop} (hp : ∀ Q, MeasurableSet {h | p Q h}) : MeasurableSet {h | p (A h) h} := by
  have e : {h | p (A h) h} = ⋃ Q, {h | A h = Q} ∩ {h | p Q h} := by
    ext h
    simp only [mem_iUnion]
    exact ⟨fun h1 => ⟨A h, rfl, h1⟩, fun ⟨Q, h1, h2⟩ => by
      have h1 : A h = Q := h1
      show p (A h) h
      rw [h1]; exact h2⟩
  rw [e]
  exact MeasurableSet.iUnion fun Q => (hA Q).inter (hp Q)

variable {P : Measure HField} {Y Y' : Type} [MeasurableSpace Y] [MeasurableSpace Y'] {F : HField → Y} {S : Y → Set ℂ}
  {T : HField → HField} {F' : HField → Y'} {S' : Y' → Set ℂ} {M : HField → HField}

/-- **The pieces near a removed set.** -/
theorem near_sum (k : Kern P F S T) (k' : Kern P F' S' M) {m : ℂ → ℝ} (hfd : GFF P id m) (hle : readSigma P F ≤ readSigma P F')
    (φ : HTest) (n : ℕ) {A : HField → Finset (ℤ × ℤ)} (hAs : ∀ h, A h ⊆ ind φ n)
    (hA : ∀ Q, MeasurableSet[readSigma P F] {h | A h = Q}) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) {D : Set HField}
    (hD : MeasurableSet[readSigma P F] D)
    (hv : ∀ᵐ h ∂P, h ∈ D → greenCov (H \ S (F h)) (par φ n (A h)) (par φ n (A h)) ≤ c ^ 2) :
    P.real {h | h ∈ D ∧ ε ≤ |M h (par φ n (A h)) - T h (par φ n (A h))|} ≤ c / ε := by
  have hP : IsProbabilityMeasure P := hfd.1
  have hG := N30_2Ker.readSigma_le (P := P) F
  have hAm : ∀ Q, MeasurableSet {h | A h = Q} := fun Q => hG _ (hA Q)
  let B : Finset (ℤ × ℤ) → Set HField := fun Q => D ∩ {h | A h = Q}
  have hBm : ∀ Q, MeasurableSet (B Q) := fun Q => (hG _ hD).inter (hAm Q)
  let E : Finset (ℤ × ℤ) → Set HField := fun Q => {h | ε ≤ |M h (par φ n Q) - T h (par φ n Q)|} ∩ B Q
  have h1 : {h | h ∈ D ∧ ε ≤ |M h (par φ n (A h)) - T h (par φ n (A h))|} ⊆ ⋃ Q ∈ (ind φ n).powerset, E Q := by
    rintro h ⟨h1, h2⟩
    simp only [mem_iUnion]
    exact ⟨A h, Finset.mem_powerset.2 (hAs h), h2, h1, rfl⟩
  have h2 : ∀ Q, P.real (E Q) ≤ c / ε * P.real (B Q) := fun Q => by
    have h3 := near_mean k k' hfd hle (par φ n Q) (A := B Q) (@MeasurableSet.inter _ (readSigma P F) _ _ hD (hA Q)) hc (by
      filter_upwards [hv] with h hh hhB
      have e : A h = Q := hhB.2
      have := hh hhB.1
      rwa [e] at this)
    have i1 : Integrable (fun h => |M h (par φ n Q) - T h (par φ n Q)|) (P.restrict (B Q)) :=
      ((k'.integrable_apply hfd _).sub (k.integrable_apply hfd _)).abs.integrableOn
    have h4 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) i1 ε
    rw [measureReal_restrict_apply' (hBm Q)] at h4
    have h5 : ε * P.real (E Q) ≤ c * P.real (B Q) := h4.trans h3
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith
  have h3 : ∑ Q ∈ (ind φ n).powerset, P.real (B Q) ≤ 1 := by
    rw [← measureReal_biUnion_finset (fun Q _ Q' _ hne => disjoint_left.2 fun h hh hh' => hne (hh.2.symm.trans hh'.2)) fun Q _ => hBm Q]
    exact measureReal_le_one
  calc P.real {h | h ∈ D ∧ ε ≤ |M h (par φ n (A h)) - T h (par φ n (A h))|} ≤ P.real (⋃ Q ∈ (ind φ n).powerset, E Q) :=
        measureReal_mono h1 (measure_ne_top _ _)
    _ ≤ ∑ Q ∈ (ind φ n).powerset, P.real (E Q) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ Q ∈ (ind φ n).powerset, c / ε * P.real (B Q) := Finset.sum_le_sum fun Q _ => h2 Q
    _ ≤ c / ε := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (by positivity) h3

/-- Events which almost surely hold from some index on have a high probability. -/
theorem exists_high {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {D : ℕ → Set Ω} (hD : ∀ n, MeasurableSet (D n))
    (h : ∀ᵐ x ∂P, ∀ᶠ n in atTop, x ∈ D n) {ε : ℝ} (hε : 0 < ε) : ∃ n, P.real (D n)ᶜ ≤ ε := by
  set U : ℕ → Set Ω := fun m => ⋃ n ≥ m, (D n)ᶜ
  have h1 : Tendsto (fun m => P (U m)) atTop (𝓝 (P (⋂ m, U m))) := by
    refine tendsto_measure_iInter_atTop (fun m => (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => (hD n).compl).nullMeasurableSet)
      (fun m m' hm => iUnion_mono fun n => iUnion_subset fun hn => subset_iUnion_of_subset (hm.trans hn) subset_rfl) ⟨0, measure_ne_top _ _⟩
  have h2 : P (⋂ m, U m) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with x hx hcon
    obtain ⟨m, hm⟩ := eventually_atTop.1 hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (mem_iInter.1 hcon m)
    obtain ⟨hn, hn'⟩ := mem_iUnion.1 hn
    exact hn' (hm n hn)
  rw [h2] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨n, ENNReal.toReal_le_of_le_ofReal hε.le ((measure_mono ?_).trans hn.le)⟩
  exact subset_iUnion₂_of_subset n le_rfl subset_rfl

end IGBlueprint.Lib.N43_5Fin
