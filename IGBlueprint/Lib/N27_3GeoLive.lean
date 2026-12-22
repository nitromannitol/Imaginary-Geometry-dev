import IGBlueprint.Lib.N27_3GeoDefs
import IGBlueprint.Lib.N27_3GeoStage
import IGBlueprint.Lib.N27_3_CrossData
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N5_2P

/-!
# Node 27.3, geometry G1: the two flow lines in the capacity time of their stages

The line of a generic field is the completed trace of the translated stage trace, and the
passage on it is a reparametrisation of that trace.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib InteractingSLE N42_1GeomCarrier

/-- A generated stage has the completed trace of its trace as path, for every lifetime. -/
theorem path_eq_completedTrace_gen {a : Stage} (hg : a.generated) :
    a.path = completedTrace a.η a.life := by
  show Curve.ofFun a.fromTime = Curve.ofFun (N5_2.ctFun a.η a.life)
  congr 1
  funext u
  by_cases hu : u < 1
  · simp only [Stage.fromTime, N5_2.ctFun, if_pos hu]
    congr 1
    rcases le_total ((u / (1 - u)).toNNReal : ℝ≥0∞) a.life with h | h
    · rw [min_eq_right h, ENNReal.toNNReal_coe]
    · rw [min_eq_left h]
      exact hg.2.2.1 _ h
  · simp only [Stage.fromTime, Stage.endPoint, N5_2.ctFun, if_neg hu]

/-- Translating a completed trace translates its parametrisation. -/
theorem map_translate_completedTrace_gen {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : N5_2.Regular η ζ)
    (x : ℝ) :
    (completedTrace η ζ).map (translate x) = completedTrace (fun t => η t + (x : ℂ)) ζ := by
  rw [N5_2.completedTrace_eq,
    N5_2.map_ofFun (N5_2.continuousOn_ctFun hr) (N5_2.continuous_translate _)]
  show Curve.ofFun _ = Curve.ofFun (N5_2.ctFun (fun t => η t + (x : ℂ)) ζ)
  congr 1
  funext u
  by_cases hu : u < 1
  · simp only [Function.comp_apply, N5_2.ctFun, if_pos hu, translate, atInfinity, pt,
      OnePoint.map_some]
  · rcases eq_or_ne ζ ⊤ with h | h
    · simp only [Function.comp_apply, N5_2.ctFun, if_neg hu, if_pos h, translate, atInfinity,
        pole, OnePoint.map_infty]
    · simp only [Function.comp_apply, N5_2.ctFun, if_neg hu, if_neg h, translate, atInfinity,
        pt, OnePoint.map_some]

/-- The trace of a certified stage is regular up to its lifetime. -/
theorem regular_of_good {k : ℝ} {w : Word} {a : Stage} (h : Good k (w, a)) :
    N5_2.Regular a.η a.life :=
  have hgen := (good_spec h).1.2.1
  ⟨(N4_3Start.eta_continuous hgen).continuousOn, hgen.2.2.2⟩

/-- The line from `x` of almost every field is the translated completed trace of the stage, and
its passage is a reparametrisation of that trace. -/
theorem ae_first_live {k : ℝ} (hk : flowing k) (g : GatePair) (hg : g.valid k) :
    ∀ᵐ h ∂g.steps.law,
      Good k (recWord k g, recStage k g h) ∧
      (recStage k g h).η 0 = 0 ∧
      ∃ A : LiveParam (g.first k h),
        A.η = (fun t => (recStage k g h).η t + (g.x : ℂ)) ∧
        A.life = (recStage k g h).life ∧ (g.first k h).pos 0 = (g.x : ℂ) := by
  filter_upwards [ae_recStage_good hk g hg, N27_4.ae_steps_line_simple hk hg.1 hg.2.2.1]
    with h h1 h2
  obtain ⟨hgood, hpath⟩ := h1
  have hreg := regular_of_good hgood
  have hgen := (good_spec hgood).1.2.1
  have hinj := (good_spec hgood).2.2.2.2.1
  set a := recStage k g h with ha
  have hline : g.steps.line k g.x g.α h =
      completedTrace (fun t => a.η t + (g.x : ℂ)) a.life := by
    have e : g.steps.line k g.x g.α h = a.path.map (translate g.x) := by
      rw [hpath]; rfl
    rw [e, path_eq_completedTrace_gen hgen, map_translate_completedTrace_gen hreg]
  obtain ⟨hsimp, h0, htr, hfin⟩ := h2
  rw [hline] at hsimp h0 htr hfin
  have hreg' : N5_2.Regular (fun t => a.η t + (g.x : ℂ)) a.life := by
    refine ⟨hreg.1.add continuousOn_const, fun h => ?_⟩
    have h1 := ((N5_2.continuous_translate g.x).tendsto pole).comp (hreg.2 h)
    have h2 : translate g.x pole = pole := by
      simp [translate, atInfinity, pole]
    rw [h2] at h1
    refine h1.congr fun t => ?_
    simp only [Function.comp_apply, translate, atInfinity, pt, OnePoint.map_some]
  have hη0 : a.η 0 = 0 := by
    have hs : (completedTrace (fun t => a.η t + (g.x : ℂ)) a.life).start =
        pt (a.η 0 + (g.x : ℂ)) := by
      rw [N5_2.completedTrace_eq, N4_3Rep.start_ofFun (N5_2.continuousOn_ctFun hreg')]
      simp [N5_2.ctFun]
    have h1 := OnePoint.coe_injective (hs.symm.trans h0)
    exact add_right_cancel (h1.trans (zero_add _).symm)
  refine ⟨hgood, hη0, ?_⟩
  have hnc : ∀ s s' : ℝ≥0, s < s' → (s' : ℝ≥0∞) < a.life →
      ¬ ∀ r ∈ Icc s s', a.η r + (g.x : ℂ) = a.η s + (g.x : ℂ) := by
    intro s s' hss hs' hc
    have h1 := add_right_cancel (hc s' (right_mem_Icc.2 hss.le))
    have h2 := hinj (show (s' : ℝ≥0∞) ≤ a.life from hs'.le)
      (show (s : ℝ≥0∞) ≤ a.life from (ENNReal.coe_le_coe.2 hss.le).trans hs'.le) h1
    exact hss.ne' h2
  unfold GatePair.first
  rw [hline]
  exact exists_liveParam hreg' hsimp h0 hfin htr (by simp [hη0]) hnc

end IGBlueprint.Lib.N27_3
