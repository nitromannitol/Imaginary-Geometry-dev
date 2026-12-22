import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N15_1Gaps
import IGBlueprint.Lib.N17_2Step

/-! # Arcs of a simple curve

A simple curve is fixed by its trace and its two ends, and a raw path running monotonically along
a simple curve is the segment of the curve between its two ends (`between_of_mono`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- Two simple curves with the same trace and the same ends are equal. -/
theorem curve_ext {X Y : Curve} (hX : X.Simple) (hY : Y.Simple) (ht : X.trace = Y.trace)
    (h0 : X.run 0 = Y.run 0) (h1 : X.run 1 = Y.run 1) : X = Y := by
  have hx := N1_2.ofRaw_rep (N4_3Rep.hasRep X)
  have hy := N1_2.ofRaw_rep (N4_3Rep.hasRep Y)
  rw [← hx, ← hy]
  refine N7_1C.ofRaw_eq_of_range (N7_1C.injective_rep hX) (N7_1C.injective_rep hY) ?_ ?_ ?_
  · rw [← N7_1C.trace_eq_range, ← N7_1C.trace_eq_range, ht]
  · rw [N7_1C.rep_zero, N7_1C.rep_zero, h0]
  · rw [N7_1C.rep_one, N7_1C.rep_one, h1]

/-- The first visit of the point at time `t` of a simple curve is `t`. -/
theorem firstTime_run {Y : Curve} (hY : Y.Simple) (t : I) : Y.firstTime {Y.run t} = t := by
  have hm : Y.run t ∈ Y.trace := mem_image_of_mem _ t.2
  obtain ⟨h1, h2⟩ := N17_2Step.firstTime_spec hm
  exact hY h1 t.2 h2

/-- **A raw path which runs along a simple curve in increasing order is the segment of the curve
between its two ends.** -/
theorem between_of_mono {Y : Curve} (hY : Y.Simple) (g : RawCurve) (hg : ∀ s, g s ∈ Y.trace)
    (hm : ∀ s t : I, s < t → t < 1 → Y.firstTime {g s} ≤ Y.firstTime {g t}) :
    Y.precedes (g 0) (g 1) ∧ (Y.between (g 0) (g 1)).trace = range g := by
  have hex : ∀ s, ∃ v : I, Y.rep v = g s := fun s => by
    have := hg s
    rw [N7_1C.trace_eq_range] at this
    exact this
  choose f hf using hex
  have hfr : ∀ s, Y.run (f s) = g s := fun s => by rw [N17_2Chart.run_coe]; exact hf s
  have hft : ∀ s, Y.firstTime {g s} = f s := fun s => by rw [← hfr s]; exact firstTime_run hY (f s)
  have hqe : Topology.IsClosedEmbedding Y.rep :=
    Y.rep.continuous.isClosedEmbedding (N7_1C.injective_rep hY)
  have hfc : Continuous f := by
    rw [hqe.isEmbedding.continuous_iff]
    have e : Y.rep ∘ f = g := funext hf
    rw [e]
    exact g.continuous
  have hlt : ∀ s t : I, s < t → t < 1 → f s ≤ f t := fun s t h1 h2 => by
    have := hm s t h1 h2
    rw [hft, hft] at this
    exact this
  have hle1 : ∀ s : I, f s ≤ f 1 := by
    intro s
    rcases eq_or_lt_of_le (unitInterval.le_one' (t := s)) with h | h
    · rw [h]
    have hne : (𝓝[<] (1 : I)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rw [closure_Iio' ⟨0, zero_lt_one⟩]
      exact self_mem_Iic
    refine ge_of_tendsto (hfc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with t ht hst
    exact hlt s t hst ht
  have hge0 : ∀ s : I, f 0 ≤ f s := by
    intro s
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := s)) with h | h
    · rw [← h]
    rcases eq_or_lt_of_le (unitInterval.le_one' (t := s)) with h' | h'
    · rw [h']; exact hle1 0
    · exact hlt 0 s h h'
  have himg : f '' univ = Icc (f 0) (f 1) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, -, rfl⟩
      exact ⟨hge0 s, hle1 s⟩
    · have := intermediate_value_Icc (zero_le_one' I) hfc.continuousOn
      exact this.trans (image_mono (subset_univ _))
  refine ⟨⟨hg 0, hg 1, by rw [hft, hft]; exact hle1 0⟩, ?_⟩
  unfold Curve.between
  rw [hft, hft, N15_1.trace_part _ (f 0).2.1 (hle1 0) (f 1).2.2]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have huI : u ∈ I := ⟨(f 0).2.1.trans hu.1, hu.2.trans (f 1).2.2⟩
    have : (⟨u, huI⟩ : I) ∈ f '' univ := by rw [himg]; exact ⟨hu.1, hu.2⟩
    obtain ⟨s, -, hs⟩ := this
    refine ⟨s, ?_⟩
    rw [← hfr s, hs]
  · rintro ⟨s, rfl⟩
    exact ⟨f s, ⟨hge0 s, hle1 s⟩, hfr s⟩

/-- The chord of a proper curve is its completed trace. -/
theorem chordOf_eq {γ : ℝ≥0 → ℂ} (hγ : InteractingSLE.Supp9B.IsProperCurve γ) :
    N15_1.chordOf hγ = completedTrace γ ⊤ := by
  unfold N15_1.chordOf completedTrace
  refine (N17_2Chart.ofFun_eq (p := N15_1.chordRaw hγ) fun u => ?_).symm
  show N15_1.chordF γ u = _
  unfold N15_1.chordF
  by_cases h : (u : ℝ) < 1
  · rw [if_pos h, if_pos h]; simp
  · rw [if_neg h, if_neg h, if_pos rfl]

end IGBlueprint.Lib.ExtWangWuLevel
