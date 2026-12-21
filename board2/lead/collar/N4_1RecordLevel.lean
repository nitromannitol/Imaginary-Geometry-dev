import IGBlueprint.Lib.N4_1StopFacts

/-! The finite positive capacity of the actual closed record,
either the first visit of its edge or the killed lifetime, is
the limit of the announcing stops. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint IGBlueprint.Lib.N4_1Cut CurveBorel PathMeasurable N4_1Hit
attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel

theorem closed_record_level {Ω : Type} {u : ℝ≥0 → Ω → Sph} {ω : Ω} {a : Stage} (ha : a.generated)
    (hpos : 0<a.life) (hu : ∀ t, u t ω = pt (a.η t)) {E : Set Sph} (hE : IsClosed E) (hE0 : pt (a.η 0)∉E)
    (hexit : a.life = ⊤ → ∃ t : ℝ≥0, pt (a.η t) ∈ E)
    {R : ℕ → Ω → ℝ≥0∞} (hRl : ∀ n, R n ω < a.life) (hRn : ∀ n, R n ω ≤ n)
    (hRt : Tendsto (fun n => R n ω) atTop (𝓝 a.life)) :
    ∃ T : ℝ≥0, 0<T ∧ (T:ℝ≥0∞)≤a.life ∧
      (∀ r<T, pt (a.η r)∉E) ∧
      ((T:ℝ≥0∞)=a.life ∨ pt (a.η T)∈E) ∧
      Tendsto (fun n => lev u E R n ω) atTop (𝓝 T) ∧
      (stopSt (stopF a.η T) T).path.through E=a.path.through E := by
  have hηc := N4_3Start.eta_continuous ha
  have hγ : Continuous fun t => pt (a.η t) := OnePoint.continuous_coe.comp hηc
  set Z := {t : ℝ≥0 | pt (a.η t) ∈ E} with hZ
  have hZc : IsClosed Z := hE.preimage hγ
  by_cases hA : ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ pt (a.η t) ∈ E
  · -- the path meets `E` before its lifetime: the stops are eventually the first visit
    obtain ⟨t, htl, htE⟩ := hA
    set σ := sInf Z with hσ
    have hσZ : σ ∈ Z := hZc.csInf_mem ⟨t, htE⟩ ⟨0, fun x _ => bot_le⟩
    have hσmin : ∀ r ∈ Z, σ ≤ r := fun r hr => csInf_le ⟨0, fun x _ => bot_le⟩ hr
    have hσl : (σ : ℝ≥0∞) < a.life :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hσmin t htE)) htl
    have hev1 : ∀ᶠ n in atTop, (σ : ℝ≥0∞) < R n ω := hRt.eventually (lt_mem_nhds hσl)
    have hev2 : ∀ᶠ n : ℕ in atTop, σ ≤ (n : ℝ≥0) := by
      filter_upwards [eventually_ge_atTop ⌈(σ : ℝ)⌉₊] with n hn
      have : (σ : ℝ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      exact_mod_cast this
    have hlev : ∀ᶠ n in atTop, lev u E R n ω = σ := by
      filter_upwards [hev1, hev2] with n h1 h2
      have hex : ∃ j ∈ Icc (0 : ℝ≥0) n, u j ω ∈ E := ⟨σ, ⟨bot_le, h2⟩, by rw [hu]; exact hσZ⟩
      have hhit : hittingBtwn u E 0 (n : ℝ≥0) ω = σ := by
        rw [hittingBtwn, if_pos hex]
        refine le_antisymm (csInf_le ⟨0, fun x _ => bot_le⟩ ⟨⟨bot_le, h2⟩, by rw [Set.mem_setOf_eq, hu]; exact hσZ⟩) ?_
        refine le_csInf ⟨σ, ⟨bot_le, h2⟩, by rw [Set.mem_setOf_eq, hu]; exact hσZ⟩ ?_
        rintro r ⟨-, hr⟩
        rw [Set.mem_setOf_eq, hu] at hr
        exact hσmin r hr
      unfold lev
      rw [hhit, min_eq_left h1.le, ENNReal.toNNReal_coe]
    have hσpos : 0<σ := pos_iff_ne_zero.2 (fun h => hE0 (h ▸ hσZ))
    have hbefore (r : ℝ≥0) (hr : r<σ) : pt (a.η r)∉E :=
      fun hrE => absurd (hσmin r hrE) (not_le.2 hr)
    refine ⟨σ,hσpos,hσl.le,hbefore,Or.inr hσZ,tendsto_const_nhds.congr' (hlev.mono fun n hn => hn.symm),?_⟩
    exact through_stopSt ha hσZ hbefore le_rfl
  · -- the path dies first: the stops are the announcing times
    push_neg at hA
    have hl : a.life ≠ ⊤ := by
      intro hl
      obtain ⟨t, htE⟩ := hexit hl
      exact hA t (by rw [hl]; exact ENNReal.coe_lt_top) htE
    have hlev : ∀ n, lev u E R n ω = (R n ω).toNNReal := by
      intro n
      unfold lev
      congr 1
      refine min_eq_right ?_
      by_cases hex : ∃ j ∈ Icc (0 : ℝ≥0) n, u j ω ∈ E
      · have hm := hit_mem (γ := fun t => u t ω) (by simp only [hu]; exact hγ) hE hex
        have hmem : pt (a.η (hittingBtwn u E 0 (n : ℝ≥0) ω)) ∈ E := by
          rw [← hu, hittingBtwn, if_pos hex]
          exact hm.2
        have : a.life ≤ ((hittingBtwn u E 0 (n : ℝ≥0) ω : ℝ≥0) : ℝ≥0∞) := by
          by_contra hc
          exact hA _ (not_le.1 hc) hmem
        exact (hRl n).le.trans this
      · rw [hittingBtwn, if_neg hex]
        exact hRn n
    have hT : Tendsto (fun n => lev u E R n ω) atTop (𝓝 a.life.toNNReal) := by
      simp only [hlev]
      exact (ENNReal.tendsto_toNNReal hl).comp hRt
    have hTpos : 0<a.life.toNNReal := ENNReal.toNNReal_pos hpos.ne' hl
    have hcoe : (a.life.toNNReal:ℝ≥0∞)=a.life := ENNReal.coe_toNNReal hl
    refine ⟨a.life.toNNReal,hTpos,hcoe.le,?_,Or.inl hcoe,hT,?_⟩
    · intro r hr
      apply hA r
      rw [← hcoe]
      exact ENNReal.coe_lt_coe.2 hr
    · rw [path_stopSt_life ha hl]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.closed_record_level
