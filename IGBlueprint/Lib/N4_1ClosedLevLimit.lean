import IGBlueprint.Lib.N4_1StopFacts

/-! The actual announcing cap stops converge to the finite first edge
hit or finite terminal lifetime. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint N4_1Hit CurveBorel PathMeasurable
attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel

theorem closed_lev_tendsto {Ω : Type} {u : ℝ≥0 → Ω → Sph} {ω : Ω} {a : Stage}
    (ha : a.generated) (hu : ∀ t, u t ω = pt (a.η t))
    {E : Set Sph} (hE : IsClosed E) {T : ℝ≥0}
    (hT : (T:ℝ≥0∞) ≤ a.life)
    (hbefore : ∀ t<T, pt (a.η t) ∉ E)
    (hterminal : (T:ℝ≥0∞)=a.life ∨ pt (a.η T) ∈ E)
    {R : ℕ → Ω → ℝ≥0∞} (hRl : ∀ n, R n ω < a.life) (hRn : ∀ n, R n ω ≤ n)
    (hRt : Tendsto (fun n => R n ω) atTop (𝓝 a.life)) :
    Tendsto (fun n => (lev u E R n ω:ℝ≥0∞)) atTop (𝓝 (T:ℝ≥0∞)) := by
  have hgen := N4_3Start.eta_continuous ha
  have hc : Continuous (u · ω) := by simp_rw [hu]; exact OnePoint.continuous_coe.comp hgen
  rcases eq_or_lt_of_le hT with he | hl
  · have hlev (n : ℕ) : (lev u E R n ω:ℝ≥0∞) = R n ω := by
      unfold lev
      have hn : R n ω ≠ ⊤ := ne_top_of_lt (hRl n)
      rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
      refine min_eq_right ?_
      by_cases hex : ∃ j∈Icc (0:ℝ≥0) n, u j ω ∈ E
      · have hhit := hit_mem (γ := fun t => u t ω) hc hE hex
        have hm : pt (a.η (hittingBtwn u E 0 (n:ℝ≥0) ω)) ∈ E := by
          rw [← hu,hittingBtwn,if_pos hex]
          exact hhit.2
        have hle : T ≤ hittingBtwn u E 0 (n:ℝ≥0) ω :=
          le_of_not_gt fun h => hbefore _ h hm
        exact (hRl n).le.trans (by rw [← he]; exact ENNReal.coe_le_coe.2 hle)
      · rw [hittingBtwn,if_neg hex]
        exact hRn n
    rw [he]
    exact hRt.congr fun n => (hlev n).symm
  · have hTE : pt (a.η T) ∈ E := hterminal.resolve_left hl.ne
    have hev1 : ∀ᶠ n in atTop, (T:ℝ≥0∞) < R n ω := hRt.eventually (lt_mem_nhds hl)
    have hev2 : ∀ᶠ n : ℕ in atTop, T ≤ (n:ℝ≥0) := by
      filter_upwards [eventually_ge_atTop ⌈(T:ℝ)⌉₊] with n hn
      have h : (T:ℝ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      exact_mod_cast h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev1,hev2] with n h1 h2
    have hex : ∃ j ∈ Icc (0:ℝ≥0) n, u j ω ∈ E := ⟨T,⟨bot_le,h2⟩,by rwa [hu]⟩
    have hhit : hittingBtwn u E 0 (n:ℝ≥0) ω = T := by
      rw [hittingBtwn,if_pos hex]
      refine le_antisymm (csInf_le ⟨0,fun _ _ => bot_le⟩ ⟨⟨bot_le,h2⟩,by rwa [mem_setOf_eq,hu]⟩) ?_
      refine le_csInf ⟨T,⟨bot_le,h2⟩,by rwa [mem_setOf_eq,hu]⟩ ?_
      rintro t ⟨-,ht⟩
      rw [mem_setOf_eq,hu] at ht
      exact le_of_not_gt fun h => hbefore t h ht
    unfold lev
    rw [hhit,min_eq_left h1.le,ENNReal.toNNReal_coe]

end IGBlueprint.Lib.N4_1
