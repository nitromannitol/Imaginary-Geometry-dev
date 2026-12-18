import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N6_1Curve
import IGBlueprint.Lib.N4_1Meas

/-! # Node 4.1, stop facts: stopped stages

Deterministic facts about a stage stopped at a level `ℓ`: its trace is frozen after `ℓ` and its
lifetime is `ℓ` (`stopSt`).
* `good_stopSt`: it is a good stage, so its path is the measurable path.
* `tendsto_path_stopSt`: its path depends continuously on `ℓ`.
* `through_stopSt`: it has the stopped path of the stage when `ℓ` is past the first visit.
* `path_stopSt_life`: stopped at its lifetime, a generated stage keeps its path.
* `mem_of_local`: before the first visit of `E`, a continuous trace stays in a closed set `F` that
  is locally relatively open off `E`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Cut

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.PathMeasurable

attribute [local instance] sphMetric sph_secondCountable

/-- The trace `f` frozen after `ℓ`. -/
def stopF (f : ℝ≥0 → ℂ) (ℓ : ℝ≥0) : ℝ≥0 → ℂ := fun t => f (min ℓ t)

/-- The stage with trace `f` and lifetime `ℓ` (the driver plays no role in the path). -/
def stopSt (f : ℝ≥0 → ℂ) (ℓ : ℝ≥0) : Stage := ⟨⟨fun _ => 0, fun _ _ _ => 0, (ℓ : ℝ≥0∞)⟩, f⟩

theorem continuous_stopF {f : ℝ≥0 → ℂ} (hf : Continuous f) (ℓ : ℝ≥0) :
    Continuous (stopF f ℓ) :=
  hf.comp (continuous_const.min continuous_id)

theorem stopF_of_le (f : ℝ≥0 → ℂ) {ℓ t : ℝ≥0} (h : ℓ ≤ t) : stopF f ℓ t = f ℓ := by
  unfold stopF; rw [min_eq_left h]

theorem endPoint_stopSt (f : ℝ≥0 → ℂ) (ℓ : ℝ≥0) :
    (stopSt (stopF f ℓ) ℓ).endPoint = pt (f ℓ) := by
  unfold Stage.endPoint
  have hl : (stopSt (stopF f ℓ) ℓ).life = (ℓ : ℝ≥0∞) := rfl
  rw [if_neg (by rw [hl]; exact ENNReal.coe_ne_top)]
  show pt (stopF f ℓ (ℓ : ℝ≥0∞).toNNReal) = _
  rw [ENNReal.toNNReal_coe, stopF_of_le f le_rfl]

theorem good_stopSt {f : ℝ≥0 → ℂ} (hf : Continuous f) (ℓ : ℝ≥0) :
    stopSt (stopF f ℓ) ℓ ∈ good := by
  have hη : Continuous (stopSt (stopF f ℓ) ℓ).η := continuous_stopF hf ℓ
  refine ⟨hη, fun m => ⟨⌈(ℓ : ℝ)⌉₊, fun q hq => ?_⟩⟩
  rw [endPt_eq hη, endPoint_stopSt]
  have hle : ℓ ≤ (q : ℝ).toNNReal := by
    rw [Real.le_toNNReal_iff_coe_le (le_trans (Nat.cast_nonneg _) hq)]
    exact (Nat.le_ceil _).trans hq
  show dist (pt (stopF f ℓ (q : ℝ).toNNReal)) (pt (f ℓ)) ≤ _
  rw [stopF_of_le f hle, dist_self]
  positivity

/-- Two stages with the same trace and lifetime have the same path. -/
theorem path_congr {a b : Stage} (hη : a.η = b.η) (hl : a.life = b.life) : a.path = b.path := by
  unfold Stage.path Stage.fromTime Stage.endPoint
  rw [hη, hl]

theorem fromTime_stopSt (f : ℝ≥0 → ℂ) (ℓ : ℝ≥0) (u : ℝ) :
    (stopSt (stopF f ℓ) ℓ).fromTime u =
      if u < 1 then pt (f (min ℓ (u / (1 - u)).toNNReal)) else pt (f ℓ) := by
  unfold Stage.fromTime
  split_ifs
  · rfl
  · exact endPoint_stopSt f ℓ

/-- The path of the stage stopped at `ℓ`, as a raw curve. -/
theorem path_stopSt {f : ℝ≥0 → ℂ} (hf : Continuous f) (ℓ : ℝ≥0) :
    (stopSt (stopF f ℓ) ℓ).path = Curve.ofRaw (raw (stopSt (stopF f ℓ) ℓ)) :=
  path_eq_raw (good_stopSt hf ℓ)

/-- **The stopped path depends continuously on the level.** -/
theorem tendsto_path_stopSt {f : ℝ≥0 → ℂ} (hf : Continuous f) {ℓ : ℕ → ℝ≥0} {L : ℝ≥0}
    (hℓ : Tendsto ℓ atTop (𝓝 L)) :
    Tendsto (fun n => (stopSt (stopF f (ℓ n)) (ℓ n)).path) atTop
      (𝓝 (stopSt (stopF f L) L).path) := by
  simp only [path_stopSt hf]
  refine continuous_ofRaw.continuousAt.tendsto.comp ?_
  rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε hε
  -- uniform continuity of `pt ∘ f` on `[0, L + 1]`
  have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := L + 1)).uniformContinuousOn_of_continuous
    (OnePoint.continuous_coe.comp hf).continuousOn
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  have hev : ∀ᶠ n in atTop, dist (ℓ n) L < min δ 1 :=
    (Metric.tendsto_nhds.1 hℓ) _ (lt_min hδ one_pos)
  filter_upwards [hev] with n hn
  intro u
  have hLn : ℓ n ≤ L + 1 := by
    have h1 : dist (ℓ n) L < 1 := hn.trans_le (min_le_right _ _)
    rw [NNReal.dist_eq] at h1
    have : (ℓ n : ℝ) ≤ L + 1 := by linarith [abs_lt.1 h1]
    exact_mod_cast this
  have key : ∀ x : ℝ≥0, dist (pt (f (min L x))) (pt (f (min (ℓ n) x))) < ε := by
    intro x
    refine hδε _ ⟨bot_le, (min_le_left _ _).trans le_self_add⟩ _
      ⟨bot_le, (min_le_left _ _).trans hLn⟩ ?_
    rw [NNReal.dist_eq]
    have h2 : |((min L x : ℝ≥0) : ℝ) - (min (ℓ n) x : ℝ≥0)| ≤ |(L : ℝ) - ℓ n| := by
      push_cast
      exact abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
    refine h2.trans_lt ?_
    rw [abs_sub_comm, ← NNReal.dist_eq]
    exact hn.trans_le (min_le_left _ _)
  show dist (raw (stopSt (stopF f L) L) u) (raw (stopSt (stopF f (ℓ n)) (ℓ n)) u) < ε
  rw [raw_apply, raw_apply, if_pos (good_stopSt hf L), if_pos (good_stopSt hf (ℓ n)),
    fromTime_stopSt, fromTime_stopSt]
  split_ifs with hu
  · exact key _
  · have := key (max L (ℓ n))
    rwa [min_eq_left (le_max_left _ _), min_eq_left (le_max_right _ _)] at this

/-- **Past the first visit of `U`, the stopped stage has the stopped path of the stage.** -/
theorem through_stopSt {a : Stage} (ha : a.generated) {U : Set Sph} {s ℓ : ℝ≥0}
    (hsU : pt (a.η s) ∈ U) (hbefore : ∀ r < s, pt (a.η r) ∉ U) (hsℓ : s ≤ ℓ) :
    (stopSt (stopF a.η ℓ) ℓ).path.through U = a.path.through U := by
  refine (N6_1.path_through_eq (good_of_generated ha)
    (good_stopSt (N4_3Start.eta_continuous ha) ℓ) hsU hbefore fun r hr => ?_).symm
  show a.η (min ℓ r) = a.η r
  rw [min_eq_right (hr.trans hsℓ)]

/-- **Stopped at its lifetime, a generated stage keeps its path.** -/
theorem path_stopSt_life {a : Stage} (ha : a.generated) (hl : a.life ≠ ⊤) :
    (stopSt (stopF a.η a.life.toNNReal) a.life.toNNReal).path = a.path := by
  refine path_congr (funext fun t => ?_) (ENNReal.coe_toNNReal hl)
  show a.η (min a.life.toNNReal t) = a.η t
  rcases le_total t a.life.toNNReal with ht | ht
  · rw [min_eq_right ht]
  · rw [min_eq_left ht, ha.2.2.1 t (by rw [← ENNReal.coe_toNNReal hl]; exact_mod_cast ht)]

/-- **Before the first visit of `E`, a continuous trace stays in `F`.** -/
theorem mem_of_local {F E : Set Sph} (hFc : IsClosed F)
    (hloc : ∀ p ∈ F, p ∉ E → ∃ V : Set Sph, IsOpen V ∧ p ∈ V ∧ V ∩ closure half ⊆ F)
    {γ : ℝ≥0 → Sph} (hγ : Continuous γ) (h0 : γ 0 ∈ F) (hh : ∀ t, γ t ∈ closure half)
    {s : ℝ≥0} (hs : ∀ r < s, γ r ∉ E) : ∀ r ≤ s, γ r ∈ F := by
  set W := ⋃₀ {V : Set Sph | IsOpen V ∧ V ∩ closure half ⊆ F} with hW
  have hWo : IsOpen W := isOpen_sUnion fun V hV => hV.1
  have hWF : W ∩ closure half ⊆ F := by
    rintro y ⟨⟨V, hV, hyV⟩, hyh⟩
    exact hV.2 ⟨hyV, hyh⟩
  set S := γ '' Ico 0 s with hS
  have hSpre : IsPreconnected S := isPreconnected_Ico.image _ hγ.continuousOn
  have hSWF : S ⊆ W ∪ Fᶜ := by
    rintro _ ⟨r, hr, rfl⟩
    by_cases hrF : γ r ∈ F
    · obtain ⟨V, hVo, hrV, hVF⟩ := hloc _ hrF (hs r hr.2)
      exact Or.inl ⟨V, ⟨hVo, hVF⟩, hrV⟩
    · exact Or.inr hrF
  have hdisj : S ∩ (W ∩ Fᶜ) = ∅ := by
    ext y
    refine ⟨fun ⟨hyS, hyW, hyF⟩ => hyF (hWF ⟨hyW, ?_⟩), fun h => h.elim⟩
    obtain ⟨r, -, rfl⟩ := hyS
    exact hh r
  intro r hr
  rcases eq_or_lt_of_le (bot_le : (0:ℝ≥0) ≤ s) with hs0 | hspos
  · rw [← hs0] at hr
    rw [le_antisymm hr (bot_le : (0:ℝ≥0) ≤ r)]
    exact h0
  have hSF : S ⊆ F := by
    rcases (isPreconnected_iff_subset_of_disjoint.1 hSpre) W Fᶜ hWo hFc.isOpen_compl
      hSWF hdisj with hSW | hSF'
    · rintro _ ⟨r', hr', rfl⟩
      exact hWF ⟨hSW ⟨r', hr', rfl⟩, hh r'⟩
    · exact absurd h0 (hSF' ⟨0, ⟨le_rfl, hspos⟩, rfl⟩)
  rcases eq_or_lt_of_le hr with hrs | hrs
  · have hcl : s ∈ closure (Ico (0 : ℝ≥0) s) := by
      rw [closure_Ico (show (0 : ℝ≥0) ≠ s from hspos.ne)]
      exact ⟨bot_le, le_rfl⟩
    have := image_closure_subset_closure_image hγ ⟨s, hcl, rfl⟩
    rw [hrs]
    exact (hFc.closure_subset_iff.2 hSF) this
  · exact hSF ⟨r, ⟨bot_le, hrs⟩, rfl⟩

end IGBlueprint.Lib.N4_1Cut
