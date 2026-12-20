import IGBlueprint.Lib.N4_5H
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.N17_2Chart

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

/-- The closure of a physical ray adds only `pt 0` and `pole`. -/
theorem closure_physicalRay (s : Side) :
    closure s.physicalRay ⊆ insert pole (realPt '' {x | 0 ≤ s.sign * x}) := by
  have hC : IsClosed {x : ℝ | 0 ≤ s.sign * x} :=
    isClosed_le continuous_const (continuous_const.mul continuous_id)
  have hcl : IsClosed (insert pole (realPt '' {x : ℝ | 0 ≤ s.sign * x})) := by
    refine (OnePoint.isClosed_iff_of_mem (mem_insert pole _)).2 ?_
    have e : ((↑) : ℂ → Sph) ⁻¹' insert pole (realPt '' {x : ℝ | 0 ≤ s.sign * x}) =
        ((↑) : ℝ → ℂ) '' {x : ℝ | 0 ≤ s.sign * x} := by
      ext z
      simp only [mem_preimage, mem_insert_iff, mem_image, realPt]
      constructor
      · rintro (h | ⟨x, hx, he⟩)
        · exact absurd h (OnePoint.coe_ne_infty z)
        · exact ⟨x, hx, OnePoint.coe_injective he⟩
      · rintro ⟨x, hx, rfl⟩
        exact Or.inr ⟨x, hx, rfl⟩
    rw [e]
    exact Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ hC
  refine closure_minimal ?_ hcl
  rintro _ ⟨x, hx, rfl⟩
  exact Or.inr ⟨x, show 0 ≤ s.sign * x from le_of_lt hx, rfl⟩

theorem zero_mem_closure_ray (s : Side) : realPt 0 ∈ closure s.physicalRay := by
  have h0 : (0 : ℝ) ∈ closure s.ray := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨s.sign * (ε / 2), ?_, ?_⟩
    · show 0 < s.sign * (s.sign * (ε / 2))
      rw [← mul_assoc, N4_5G.sign_sq, one_mul]
      linarith
    · rw [Real.dist_eq, zero_sub, abs_neg, abs_mul]
      have : |s.sign| = 1 := by cases s <;> simp [Side.sign]
      rw [this, one_mul, abs_of_pos (by linarith)]
      linarith
  exact mem_closure_image (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt h0

theorem pole_mem_closure_ray (s : Side) : pole ∈ closure s.physicalRay := by
  have h := OnePoint.tendsto_coe_infty (X := ℂ)
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h
  have hn : Tendsto (fun n : ℕ => ((s.sign * n : ℝ) : ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have e : (fun n : ℕ => ‖((s.sign * n : ℝ) : ℂ)‖) = fun n : ℕ => (n : ℝ) := by
      funext n
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have : |s.sign| = 1 := by cases s <;> simp [Side.sign]
      rw [this, one_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    rw [e]
    exact tendsto_natCast_atTop_atTop
  refine mem_closure_of_tendsto (h.comp hn) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  refine ⟨s.sign * n, ?_, rfl⟩
  show 0 < s.sign * (s.sign * n)
  rw [← mul_assoc, N4_5G.sign_sq, one_mul]
  exact_mod_cast hn

/-- A point of the closure of the side's ray that lies on a chord missing that open ray is `pt 0`
or `pole`. -/
theorem trace_closure_ray {c : Curve} {s : Side} (hav : Disjoint c.realTrace s.ray) {q : Sph}
    (hq : q ∈ closure s.physicalRay) (hqc : q ∈ c.trace) : q = pt 0 ∨ q = pole := by
  rcases closure_physicalRay s hq with h | ⟨x, hx, rfl⟩
  · exact Or.inr h
  · rcases (show 0 ≤ s.sign * x from hx).lt_or_eq with hlt | heq
    · exact (Set.disjoint_left.1 hav (show x ∈ c.realTrace from hqc) hlt).elim
    · left
      have : x = 0 := by
        rcases mul_eq_zero.1 heq.symm with h | h
        · exact absurd h (N4_5G.sign_ne s)
        · exact h
      rw [this]
      rfl

/-- **A pocket on a side the chord misses runs over the whole chord.** -/
theorem first_last {c : Curve} (hs : c.Simple) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole)
    {p : Pocket} (hp : p.ofChord c) (hav : Disjoint c.realTrace p.side.ray) :
    p.first = 0 ∧ p.last = 1 := by
  obtain ⟨hf0, hfl, hl1, -, hsc, hbase, -⟩ := hp
  have hcont := hsc.1.1.2
  have hsub : p.side.physicalRay ⊆ closure half := by
    rintro _ ⟨x, -, rfl⟩
    exact N9_8.realPt_mem_closure_half x
  have hcl : closure p.base ⊆ closure p.side.physicalRay := closure_mono hbase
  have himg : ∀ q ∈ closure p.side.physicalRay, q ∈ closure half →
      p.chart q ∈ closure p.side.physicalRay := fun q hq hqh =>
    hcl (((hcont q hqh).mono hsub).mem_closure_image hq)
  have hz : (pt 0 : Sph) ∈ closure half := N9_8.realPt_mem_closure_half 0
  have hA : c.run p.first ∈ closure p.side.physicalRay := by
    rw [← hsc.1.2.1]
    exact himg _ (zero_mem_closure_ray _) hz
  have hB : c.run p.last ∈ closure p.side.physicalRay := by
    rw [← hsc.1.2.2]
    exact himg _ (pole_mem_closure_ray _) N17_2Chart.pole_mem
  have hu0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have hu1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have huf : p.first ∈ unitInterval := ⟨hf0, by linarith⟩
  have hul : p.last ∈ unitInterval := ⟨by linarith, hl1⟩
  constructor
  · rcases trace_closure_ray hav hA (N9_8.run_mem_trace c _) with h | h
    · exact hs huf hu0 (h.trans h0.symm)
    · have := hs huf hu1 (h.trans h1.symm)
      linarith
  · rcases trace_closure_ray hav hB (N9_8.run_mem_trace c _) with h | h
    · have := hs hul hu0 (h.trans h0.symm)
      linarith
    · exact hs hul hu1 (h.trans h1.symm)

end IGBlueprint.Lib.N14_1
