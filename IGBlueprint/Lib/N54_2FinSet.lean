import IGBlueprint.Lib.N54_2FinLin
import IGBlueprint.Lib.N29_9FinAsm

/-!
# Node 54.2: contacts of two coded rays are a Borel condition

`MB n`: the pairs of codes for which the second line has a point on the translate of the first line by `n` turns, seen at
rational times. `mem_MB`: this is the condition for fine rays.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N54_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N22_1Fin (rayDecode RayPath)

/-- The logarithm of the tip as a Borel function. -/
def Mt (t : ℝ) : PlaneRay → ℂ := Classical.choose (N29_2.exists_measurable_tipLog_at t)

theorem measurable_Mt (t : ℝ) : Measurable (Mt t) := (Classical.choose_spec (N29_2.exists_measurable_tipLog_at t)).1

theorem Mt_eq (t : ℝ) {e : PlaneRay} (h : Fine e) : Mt t e = e.tipLog t :=
  (Classical.choose_spec (N29_2.exists_measurable_tipLog_at t)).2 e h.gen (h.ne t)

/-- A contact with the translate by `n` turns, seen at rational times. -/
def MB (n : ℤ) : Set (RayPath × RayPath) := {z | ∃ N : ℕ, ∀ k : ℕ, ∃ s u : ℚ, |(s : ℝ)| ≤ N ∧ |(u : ℝ)| ≤ N ∧
  ‖Mt u (rayDecode z.2) - deck n (Mt s (rayDecode z.1))‖ < 1 / (k + 1 : ℝ)}

theorem measurable_MB (n : ℤ) : MeasurableSet (MB n) := by
  have e : MB n = ⋃ N : ℕ, ⋂ k : ℕ, ⋃ s : ℚ, ⋃ u : ℚ, {z | |(s : ℝ)| ≤ N ∧ |(u : ℝ)| ≤ N ∧
      ‖Mt u (rayDecode z.2) - deck n (Mt s (rayDecode z.1))‖ < 1 / (k + 1 : ℝ)} := by ext z; simp [MB]
  rw [e]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun u => ?_
  have h1 : Measurable fun z : RayPath × RayPath => Mt u (rayDecode z.2) :=
    (measurable_Mt u).comp (N22_1Fin.measurable_rayDecode.comp measurable_snd)
  have h2 : Measurable fun z : RayPath × RayPath => deck n (Mt s (rayDecode z.1)) := by
    have hd : Continuous (deck n) := by unfold deck; fun_prop
    exact hd.measurable.comp ((measurable_Mt s).comp (N22_1Fin.measurable_rayDecode.comp measurable_fst))
  have h3 : MeasurableSet {z : RayPath × RayPath |
      ‖Mt u (rayDecode z.2) - deck n (Mt s (rayDecode z.1))‖ < 1 / (k + 1 : ℝ)} :=
    measurableSet_lt (h1.sub h2).norm measurable_const
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter h3)

/-- **The condition for fine rays.** -/
theorem mem_MB {n : ℤ} {z : RayPath × RayPath} (h1 : Fine (rayDecode z.1)) (h2 : Fine (rayDecode z.2)) :
    z ∈ MB n ↔ Meet (rayDecode z.2).tipLog (deck n ∘ (rayDecode z.1).tipLog) := by
  have hd : Continuous (deck n) := by unfold deck; fun_prop
  set G : ℝ × ℝ → ℝ := fun q => ‖(rayDecode z.2).tipLog q.2 - deck n ((rayDecode z.1).tipLog q.1)‖ with hG
  have hGc : Continuous G := ((h2.cont.comp continuous_snd).sub (hd.comp (h1.cont.comp continuous_fst))).norm
  constructor
  · rintro ⟨N, hN⟩
    have hK : IsCompact (Icc (-(N : ℝ)) N ×ˢ Icc (-(N : ℝ)) N) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn ⟨(0, 0), by simp⟩ hGc.continuousOn
    refine ⟨q.2, q.1, ?_⟩
    have h0 : G q = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨s, u, hs, hu, h⟩ := hN k
      rw [Mt_eq _ h1, Mt_eq _ h2] at h
      have h3 : G q ≤ G (s, u) := hmin ⟨abs_le.1 hs, abs_le.1 hu⟩
      have h4 : G (s, u) < 1 / (k + 1 : ℝ) := h
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  · rintro ⟨u, s, h⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (|s| + |u| + 1)
    refine ⟨N, fun k => ?_⟩
    have h0 : G (s, u) < 1 / (k + 1 : ℝ) := by
      have : G (s, u) = 0 := by
        rw [hG]
        have h' : (rayDecode z.2).tipLog u = deck n ((rayDecode z.1).tipLog s) := h
        simp [h']
      rw [this]; positivity
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (isOpen_lt hGc continuous_const) (s, u) h0
    obtain ⟨s', a1, a2⟩ := exists_rat_btwn (show s < s + min δ 1 by linarith [lt_min hδ one_pos])
    obtain ⟨u', b1, b2⟩ := exists_rat_btwn (show u < u + min δ 1 by linarith [lt_min hδ one_pos])
    have m1 := min_le_left δ 1
    have m2 := min_le_right δ 1
    refine ⟨s', u', ?_, ?_, ?_⟩
    · have := abs_add_le s (s' - s); rw [add_sub_cancel, abs_of_pos (sub_pos.2 a1)] at this
      linarith [abs_nonneg u]
    · have := abs_add_le u (u' - u); rw [add_sub_cancel, abs_of_pos (sub_pos.2 b1)] at this
      linarith [abs_nonneg s]
    · rw [Mt_eq _ h1, Mt_eq _ h2]
      have h5 : ((s' : ℝ), (u' : ℝ)) ∈ Metric.ball (s, u) δ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨by rw [abs_of_pos (sub_pos.2 a1)]; linarith, by rw [abs_of_pos (sub_pos.2 b1)]; linarith⟩
      exact hb h5

end IGBlueprint.Lib.N54_2Fin
