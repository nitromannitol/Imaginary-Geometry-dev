import IGBlueprint.Lib.N76_4Overlap

/-! Node 76.4: the overlapping shore intervals for a quantum wedge, the premises of
`Wedge.overlap` being read from the disk readings of 76.3. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
open IGBlueprint.Lib.N76_4Turn IGBlueprint.Lib.N76_4

namespace IGBlueprint.Lib.N76_4Poisson

theorem overlap_wedge (γ W : ℝ) (hdisk : DiskReadings γ W) (P : Measure BeadSequence)
    (q : ℝ → ℝ × ℝ → ℝ) (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q) {T : ℝ}
    (hT : 0 < T) :
    ∀ᵐ D ∂P, ∃ n, (D n).1 ∈ Ioo 0 T ∧
      max (totals γ (part (Ioo 0 (D n).1) D)).1 (totals γ (part (Ioo 0 (D n).1) D)).2 <
        min ((totals γ (part (Ioo 0 (D n).1) D)).1 + (fieldLength γ .left (D n).2.field).toReal)
          ((totals γ (part (Ioo 0 (D n).1) D)).2 + (fieldLength γ .right (D n).2.field).toReal) := by
  obtain ⟨N, hN, hc⟩ := poisson_of_wedge γ W P hP
  obtain ⟨hsig, hread⟩ := hdisk.2.2.2 N hN
  haveI := hsig
  obtain ⟨hprob, -, -, htimes, -⟩ := hP
  have hw : Wedge γ P N q := ⟨hprob, hsig, hc, hq⟩
  set Z : Set (Fld quantumStrip) :=
    fieldLength γ .left ⁻¹' Ioi 0 ∩ fieldLength γ .right ⁻¹' Ioi 0 with hZ
  have hZm : MeasurableSet Z :=
    (measurable_fieldLength γ .left measurableSet_Ioi).inter
      (measurable_fieldLength γ .right measurableSet_Ioi)
  have hNZ : N Zᶜ = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hread] with k hk
    exact fun h => h ⟨(hk.2.2.2.2.2 .left).2.2.2.1, (hk.2.2.2.2.2 .right).2.2.2.1⟩
  set A : Set (ℝ × Fld quantumStrip) := Ioi 0 ×ˢ Zᶜ with hA
  have hAm : MeasurableSet A := measurableSet_Ioi.prod hZm.compl
  have hIA : ((volume.restrict (Ioi (0 : ℝ))).prod N) A = 0 := by
    rw [hA, Measure.prod_prod, hNZ, mul_zero]
  have hnone : ∀ᵐ D ∂P, beadMeasure D A = 0 := by
    have h := hc Unit (fun _ => A) (fun _ => hAm) (fun i k hik => (hik rfl).elim)
      (fun _ => by rw [hIA]; exact ENNReal.zero_lt_top)
    have hm : Measurable fun D => beadMeasure D A :=
      (Measure.measurable_coe hAm).comp measurable_beadMeasure
    have h1 : P.map (fun D => beadMeasure D A) = countLaw 0 := by
      have e : P.map (fun D => beadMeasure D A) =
          (P.map fun D (_ : Unit) => beadMeasure D A).map (fun f => f ()) :=
        (Measure.map_map (measurable_pi_apply ()) (measurable_pi_iff.2 fun _ => hm)).symm
      rw [e, h, hIA]
      exact (measurePreserving_eval (fun _ : Unit => countLaw 0) ()).map_eq
    have h2 : countLaw 0 {x : ℝ≥0∞ | x ≠ 0} = 0 := by
      have hs : MeasurableSet {x : ℝ≥0∞ | x ≠ 0} := (measurableSet_singleton 0).compl
      unfold countLaw
      rw [ENNReal.toNNReal_zero, Measure.map_apply measurable_from_top hs, poissonMeasure,
        Measure.sum_apply _ (measurable_from_top hs), ENNReal.tsum_eq_zero]
      intro n
      cases n <;> simp
    rw [← h1, Measure.map_apply hm (show MeasurableSet {x : ℝ≥0∞ | x ≠ 0} from
      (measurableSet_singleton 0).compl)] at h2
    exact h2
  have hpos : ∀ᵐ D ∂P, ∀ n s, 0 < fieldLength γ s (D n).2.field := by
    filter_upwards [hnone, htimes] with D h0 ht n s
    have hmem : ((D n).1, (D n).2.field) ∉ A := by
      intro hn
      rw [beadMeasure_apply D hAm, ENNReal.tsum_eq_zero] at h0
      have h := h0 n
      rw [indicator_of_mem hn] at h
      exact one_ne_zero h
    have hz : (D n).2.field ∈ Z := by
      by_contra h
      exact hmem ⟨ht.2 n, h⟩
    cases s
    exacts [hz.1, hz.2]
  exact hw.overlap (disk_turn γ W hdisk N hN) htimes hpos hT

end IGBlueprint.Lib.N76_4Poisson
