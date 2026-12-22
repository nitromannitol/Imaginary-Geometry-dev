import IGBlueprint.Lib.N4_1PartsDefs
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N6_1Input
import IGBlueprint.Lib.N4_1AdaptDrive

/-!
# Node 4.1, the law of the image: a positive stop strictly before the end

`exists_inner_stop`: on an evolution of the word of `A` there is a positive stop which is almost
surely before the first time the path is on the edge of the inner cap or dies.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N6_1
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.MartChar

/-- The launching point is not on the edge of the inner cap. -/
theorem origin_notMem_edge {N : Nest} (hN : N.valid) : pt 0 ∉ N.inner.edge.trace := by
  have hc := hN.1.2.2.1.1
  have hs := hN.1.2.2.2.1
  have hf := hN.1.2.2.2.2.1
  rintro ⟨u, hu, hu0⟩
  rcases eq_or_lt_of_le hu.1 with h0 | h0
  · have : N.inner.edge.start = pt 0 := by rw [← hu0, ← h0]; rfl
    rw [hs] at this
    have h := OnePoint.coe_injective this
    have := Complex.ofReal_eq_zero.1 h
    have := hN.1.1
    linarith
  rcases eq_or_lt_of_le hu.2 with h1 | h1
  · have : N.inner.edge.finish = pt 0 := by rw [← hu0, h1]; rfl
    rw [hf] at this
    have h := OnePoint.coe_injective this
    have := Complex.ofReal_eq_zero.1 h
    have := hN.1.2.1
    linarith
  · obtain ⟨z, hz, hz0⟩ := hc.2.1 ⟨u, ⟨h0, h1⟩, hu0⟩
    have h := OnePoint.coe_injective hz0
    rw [h] at hz
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)

theorem edge_subset {N : Nest} (hN : N.valid) :
    N.inner.edge.trace ⊆ closure (onSphere N.outer.inside) := by
  refine Subset.trans ?_ (closure_inner_subset hN)
  refine Subset.trans ?_ frontier_subset_closure
  rw [frontier_of_valid hN.1]
  exact subset_union_left

/-- The image of the edge stays at a positive distance from `0`. -/
theorem exists_edge_dist {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, pt z ∈ A.embed '' N.inner.edge.trace → d ≤ ‖z‖ := by
  have hE : IsClosed (A.embed '' N.inner.edge.trace) := isClosed_E hN hA
  have h0 : pt 0 ∉ A.embed '' N.inner.edge.trace := by
    rintro ⟨p, hp, hpe⟩
    have h1 : pt 0 ∈ closure (onSphere N.outer.inside) := by
      refine frontier_subset_closure ?_
      rw [frontier_of_valid hN.2.2.1]
      exact Or.inr ⟨0, ⟨hN.2.2.1.1.le, hN.2.2.1.2.1.le⟩, by simp [realPt]⟩
    have := hA.2.2.2.1 (edge_subset hN hp) h1 (hpe.trans hA.2.1.symm)
    exact origin_notMem_edge hN (this ▸ hp)
  have hopen : IsOpen {z : ℂ | pt z ∉ A.embed '' N.inner.edge.trace} :=
    hE.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  refine ⟨d, hd, fun z hz => ?_⟩
  by_contra hlt
  exact hball (mem_ball_zero_iff.2 (not_le.1 hlt)) hz

/-- **A positive stop before the end.** -/
theorem exists_inner_stop {q : ℝ} {N : Nest} {A : Launch} (hq : 0 < q) (hN : N.valid)
    (hA : A.valid N) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} (hX : Good q A.word P F X β)
    (hσ : ∀ᵐ ω ∂P, StopAt N A (X ω) (σ ω)) :
    ∃ T : Ω → ℝ≥0, Stops P F T ∧ (∀ ω, 0 < T ω) ∧ ∀ᵐ ω ∂P, T ω < σ ω := by
  have := hX.evol.1
  set 𝓗 := usualAugmentation F P with h𝓗
  have hord : A.word.ordered := hA.1.1
  have hthr := hA.1.2
  have hE : IsIntegratedSLEEvolution q A.word.xL A.word.xR A.word.ρL A.word.ρR P F
      (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left A.word i t)
      (fun i t ω => (X ω).toDrive.right A.word i t) β (fun ω => (X ω).life) := hX.evol.2
  obtain ⟨G, hGm, hG0, hGg⟩ := LocalExt.exists_goodEvent hE hq
  have hG𝓗 : MeasurableSet[𝓗 0] G := by
    have := Ito.measurableSet_usualAugmentation_of_null (𝓕 := F) hGm.compl hG0 0
    simpa using this.compl
  obtain ⟨d, hd, hdist⟩ := exists_edge_dist hN hA
  set r := min (LocalExt.seedRadius A.word.xL A.word.xR) (d / 2) with hr
  have hr0 : 0 < r := lt_min (LocalExt.seedRadius_pos _ _) (by linarith)
  have hrad : LocalExt.IsSeedRadius A.word.xL A.word.xR r :=
    isSeedRadius_mono (LocalExt.isSeedRadius_seedRadius _ _) hr0 (min_le_left _ _)
  have hrd : 5 * r / 8 < d := by have : r ≤ d / 2 := min_le_right _ _; linarith
  set T : Ω → ℝ≥0 := fun ω => (LocalExt.localStop r G (fun ω => (X ω).life)
    (fun t ω => (X ω).W t) ω).untop LocalExt.localStop_ne_top with hTdef
  have hT : ∀ ω, (T ω : WithTop ℝ≥0) =
      LocalExt.localStop r G (fun ω => (X ω).life) (fun t ω => (X ω).W t) ω := fun ω =>
    WithTop.coe_untop _ _
  have hle := Ito.le_usualAugmentation F P
  refine ⟨T, ?_, fun ω => ?_, ?_⟩
  · show IsStoppingTime 𝓗 fun ω => (T ω : WithTop ℝ≥0)
    simp only [hT]
    exact LocalExt.isStoppingTime_localStop (Ito.adaptedBefore_mono hle hE.2.1)
      (fun i => Ito.adaptedBefore_mono hle (hE.2.2.1 i))
      (fun i => Ito.adaptedBefore_mono hle (hE.2.2.2.1 i)) hG𝓗 hGg r
  · have := LocalExt.localStop_pos hGg hthr hr0 ω
    rw [← hT] at this
    exact_mod_cast this
  · filter_upwards [hσ, hX.reg, ae_iff.2 hG0] with ω hs hreg hω
    have hω' : ω ∈ G := hω
    have hTl : (T ω : ℝ≥0∞) < (X ω).life := by
      have := LocalExt.localStop_lt hGg hord hrad hthr hω'
      rw [← hT] at this
      exact this
    have hTs : (T ω : WithTop ℝ≥0) ≤ LocalExt.localStopPath r (X ω).life (X ω).W := by
      rw [hT, LocalExt.localStop_of_mem hω']
    have hW0 : (X ω).W 0 = 0 := (hGg ω hω').1.1
    by_contra hlt
    have hle' : σ ω ≤ T ω := not_lt.1 hlt
    have hσl : (σ ω : ℝ≥0∞) < (X ω).life := lt_of_le_of_lt (by exact_mod_cast hle') hTl
    rcases hs.last with h | h
    · have hK := LocalExt.fwdHull_subset_closedBall_of_le_localStopPath hreg.1.1.continuousOn hW0 hr0
        ((WithTop.coe_le_coe.2 hle').trans hTs) hσl
      exact eta_ne_of_far hreg.2 hreg.1.1 hW0 hσl (by positivity) hK
        (hreg.2.2.1 _ hσl.le) (hrd.trans_le (hdist _ h)) rfl
    · exact absurd h hσl.ne

end IGBlueprint.Lib.N4_1Image
