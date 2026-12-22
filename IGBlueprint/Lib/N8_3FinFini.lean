import IGBlueprint.Lib.N8_3FinSurv

/-!
# Node 8.3: the paths that die, and change of reader

`short`: a path of finite lifetime stays in a ball with probability close to one, and then a second
path with the same part up to the exit from a larger ball is the first one rescaled.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3Fin

open IGBlueprint IGBlueprint.Lib.PathMeasurable

/-- Finite lifetime, and a trace leaving the ball of radius `N`. -/
def Wide (N : ℝ) : Set Stage :=
  {a | a.life = ⊤}ᶜ ∩ ⋃ q : ℚ, {a | N < ‖a.η (q : ℝ).toNNReal‖}

theorem measurableSet_wide (N : ℝ) : MeasurableSet (Wide N) :=
  (measurable_life (measurableSet_singleton _)).compl.inter (MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const (measurable_eta_at _).norm)

theorem not_wide {N : ℝ} {a : Stage} (hc : Cont a) (hl : a.life ≠ ⊤) (h : a ∉ Wide N) (r : ℝ≥0) :
    ‖a.η r‖ ≤ N := by
  refine le_of_rat hc.1.norm (fun q _ => ?_) r le_rfl
  by_contra hlt
  exact h ⟨hl, mem_iUnion.2 ⟨q, not_le.1 hlt⟩⟩

theorem exists_wide {μ : Measure Stage} [IsFiniteMeasure μ]
    (h : ∀ᵐ a ∂μ, Continuous a.η ∧ a.generated) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, μ (Wide N) ≤ ε := by
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => Wide (n : ℝ))
    (fun n => (measurableSet_wide _).nullMeasurableSet)
    (fun n m hnm a ha => ⟨ha.1, by
      obtain ⟨q, hq⟩ := mem_iUnion.1 ha.2
      exact mem_iUnion.2 ⟨q, (Nat.cast_le (α := ℝ).2 hnm).trans_lt hq⟩⟩) ⟨0, measure_ne_top _ _⟩
  have h0 : μ (⋂ n : ℕ, Wide (n : ℝ)) = 0 := by
    refine measure_mono_null (show _ ⊆ {a : Stage | ¬ (Continuous a.η ∧ a.generated)} from
      fun a ha hc => ?_) (ae_iff.1 h)
    have hl : a.life ≠ ⊤ := (mem_iInter.1 ha 0).1
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := a.life.toNNReal)).exists_bound_of_continuousOn
      hc.1.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_ge C
    obtain ⟨q, hq⟩ := mem_iUnion.1 (mem_iInter.1 ha n).2
    refine absurd hq (not_lt.2 (le_trans ?_ hn))
    rcases le_total (q : ℝ).toNNReal a.life.toNNReal with h1 | h1
    · exact hC _ ⟨bot_le, h1⟩
    · rw [hc.2.2.2.1 _ (by rw [← ENNReal.coe_toNNReal hl]; exact ENNReal.coe_le_coe.2 h1)]
      exact hC _ ⟨bot_le, le_rfl⟩
  rw [h0] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (ge_mem_nhds hε)).exists
  exact ⟨n, hn⟩

/-- A path of finite lifetime in a ball, rescaled, stays in a ball. -/
theorem dilated_miss {a : Stage} (hg : a.generated) (hl : a.life ≠ ⊤) {N d ρ : ℝ} (hd : 0 < d)
    (hN : ∀ r, ‖a.η r‖ ≤ N) (h : d * N < ρ) :
    a.path.map (dilation d) ∈ N6_3Fin.Miss (farSet ρ) := by
  refine Set.disjoint_left.2 fun p hp hpU => ?_
  rw [N7_1C.trace_map _ (N61_1.continuous_dilation hd.ne'), N9_2Path.trace_path hg] at hp
  obtain ⟨_, ⟨u, -, rfl⟩, rfl⟩ := hp
  have key : ∀ r, dilation d (pt (a.η r)) ∉ farSet ρ := fun r hr => by
    have h1 : ρ ≤ ‖(d : ℂ) * a.η r‖ := pt_mem_farSet.1 hr
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le] at h1
    have h2 := mul_le_mul_of_nonneg_left (hN r) hd.le
    linarith
  unfold Stage.fromTime Stage.endPoint at hpU
  split_ifs at hpU with h1
  · exact key _ hpU
  · exact key _ hpU

/-- The life, the trace and the driver are the same. -/
def Same (a b : Stage) : Prop := a.life = b.life ∧ a.η = b.η ∧ a.W = b.W

theorem same_of_path {w w' : Word} {a b : Stage} (ha : N7_3Fin.Facts w a) (hb : N7_3Fin.Facts w' b)
    (h : a.path = b.path) : Same a b := by
  have h1 := N8_1Fin.scaled_of_path ha hb (d := 1) one_pos (by
    rw [NNReal.coe_one, dilation_one, N1_1.map_id, h])
  refine ⟨?_, funext fun t => ?_, funext fun t => ?_⟩
  · simpa using h1.life.symm
  · simpa using (h1.eta t).symm
  · simpa using (h1.W t).symm

theorem ok_congr {t : ℝ≥0} {R L : ℝ} {a a' b b' : Stage} (ha : Same a a') (hb : Same b b')
    (ca : Cont a) (cb : Cont b) (h : (a', b') ∈ Ok t R L) : (a, b) ∈ Ok t R L := by
  obtain ⟨⟨W, V, l⟩, η⟩ := a
  obtain ⟨⟨W', V', l'⟩, η'⟩ := a'
  obtain ⟨⟨Y, Z, m⟩, θ⟩ := b
  obtain ⟨⟨Y', Z', m'⟩, θ'⟩ := b'
  obtain ⟨h1, h2, h3⟩ := ha
  obtain ⟨h4, h5, h6⟩ := hb
  simp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  rcases h with h | ⟨⟨⟨⟨⟨_, _⟩, h3⟩, h4⟩, h5⟩, h6⟩
  · exact .inl h
  · exact .inr ⟨⟨⟨⟨⟨ca, cb⟩, h3⟩, mem_iInter.2 fun q => mem_iInter.1 h4 q⟩,
      mem_iInter.2 fun q => mem_iInter.1 h5 q⟩, h6⟩

end IGBlueprint.Lib.N8_3Fin
