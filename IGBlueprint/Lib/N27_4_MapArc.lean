import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Window

/-!
# Node 27.4: images of arcs

The start, the simplicity and the trace of the image of a curve under a map that is continuous on a
compact set containing it, a rational time in a gap between two curves, and the continuity of a clock
read on a simple curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)

theorem start_map_eq {c : Curve} {g : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hc : c.trace ⊆ K) (hg : ContinuousOn g K) :
    (c.map g).start = g c.start := by
  rw [N17_2Chart.map_eq hK hc hg, N4_3Rep.start_ofRaw]
  show g (c.rep 0) = g (c.run ((0 : unitInterval) : ℝ))
  rw [N17_2Chart.run_coe]

theorem map_simple_trace {c : Curve} {g : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hc : c.trace ⊆ K) (hg : ContinuousOn g K)
    (hi : InjOn g K) (hs : c.Simple) :
    (c.map g).Simple ∧ (c.map g).trace = g '' c.trace := by
  have hr : ∀ u, c.rep u ∈ K := fun u => hc (N17_2Chart.rep_mem_trace c u)
  have he := N17_2Chart.map_eq hK hc hg
  constructor
  · rw [he]
    refine N4_5B.simple_ofRaw fun u v huv => ?_
    have h1 : c.rep u = c.rep v := hi (hr u) (hr v) huv
    have h2 : c.run (u : ℝ) = c.run (v : ℝ) := by
      rw [N17_2Chart.run_coe, N17_2Chart.run_coe]
      exact h1
    exact Subtype.ext (hs u.2 v.2 h2)
  · rw [he, N4_1.trace_ofRaw, N4_1.trace_eq_range]
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨c.rep u, ⟨u, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩

theorem rational_gap {a b A B : Curve} {τ : ℝ → ℝ} {F : Sph → Sph}
    (hm : StrictMonoOn τ (Icc 0 1)) (hc : ContinuousOn τ (Icc 0 1))
    (ht : MapsTo τ (Icc 0 1) (Ioo 0 1))
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, F (a.run u) = A.run (τ u))
    (hb : MapsTo F b.trace B.trace)
    (hn : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, u < v →
      ∃ t ∈ Ioo u v, A.run t ∉ B.trace) :
    ∀ q₁ q₂ : ℚ, 0 < (q₁ : ℝ) → (q₁ : ℝ) < (q₂ : ℝ) → (q₂ : ℝ) < 1 →
      ∃ q : ℚ, (q₁ : ℝ) < (q : ℝ) ∧ (q : ℝ) < (q₂ : ℝ) ∧ a.run q ∉ b.trace := by
  intro q₁ q₂ h1 h12 h2
  have m1 : (q₁ : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨h1.le, (h12.trans h2).le⟩
  have m2 : (q₂ : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨(h1.trans h12).le, h2.le⟩
  obtain ⟨t, htt, hnt⟩ := hn _ (ht m1) _ (ht m2) (hm m1 m2 h12)
  obtain ⟨u, hu, hut⟩ := intermediate_value_Icc h12.le (hc.mono (Icc_subset_Icc m1.1 m2.2))
    ⟨htt.1.le, htt.2.le⟩
  have hu1 : (q₁ : ℝ) < u := lt_of_le_of_ne hu.1 fun h => htt.1.ne (by rw [h]; exact hut)
  have hu2 : u < (q₂ : ℝ) := lt_of_le_of_ne hu.2 fun h => htt.2.ne (by rw [← h]; exact hut.symm)
  have hau : a.run u ∉ b.trace := fun h => hnt (by
    have h3 := hb h
    rw [ha u ⟨m1.1.trans hu.1, hu.2.trans m2.2⟩, hut] at h3
    exact h3)
  have hbcl : IsClosed b.trace :=
    (isCompact_Icc.image (N17_2Window.continuous_run b)).isClosed
  have hopen : IsOpen {v : ℝ | a.run v ∉ b.trace} :=
    hbcl.isOpen_compl.preimage (N17_2Window.continuous_run a)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen.inter isOpen_Ioo) u
    ⟨hau, (⟨hu1, hu2⟩ : u ∈ Ioo (q₁ : ℝ) (q₂ : ℝ))⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show u < u + ε by linarith)
  have hq : (q : ℝ) ∈ Metric.ball u ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have h3 := hball hq
  exact ⟨q, h3.2.1, h3.2.2, h3.1⟩

/-- A clock read on a simple curve is continuous when the points it reads move continuously. -/
theorem continuousOn_clock {A : Curve} (hA : A.Simple) {τ : ℝ → ℝ} {D : Set ℝ}
    (hm : MapsTo τ D (Icc 0 1)) {Y : ℝ → Sph} (hY : ContinuousOn Y D)
    (h : ∀ u ∈ D, Y u = A.run (τ u)) : ContinuousOn τ D := by
  let g : Icc (0 : ℝ) 1 → Sph := fun t => A.run t
  have hg : Topology.IsClosedEmbedding g :=
    ((N17_2Window.continuous_run A).comp continuous_subtype_val).isClosedEmbedding
      fun t t' ht => Subtype.ext (hA t.2 t'.2 ht)
  rw [continuousOn_iff_continuous_domRestrict] at hY ⊢
  let σ : D → Icc (0 : ℝ) 1 := fun u => ⟨τ u, hm u.2⟩
  have hσ : Continuous σ := hg.isInducing.continuous_iff.2 (hY.congr fun u => h u u.2)
  exact continuous_subtype_val.comp hσ

end IGBlueprint.Lib.N27_4
