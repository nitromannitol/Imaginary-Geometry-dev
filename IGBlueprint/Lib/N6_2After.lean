import IGBlueprint.Lib.N6_2Contact
import IGBlueprint.Lib.N2_8Four

/-!
# Node 6.2: no return to `0` at or after the lifetime

At a finite lifetime `ζ > 0` the trace is frozen at `η ζ`. The trace is injective on `[0, ζ]`
(node 2.8 machinery: `N2_8.ae_inj_of_runs` for `κ < 4`, `N2_8Four.injAtFour` at `κ = 4`),
so `η ζ ≠ η 0 = 0`.

The event is made measurable on stages through rational times (`After`): a continuous trace that
is constant and nonzero at rational times after the lifetime is constant and nonzero at all times
after the lifetime.

* `ae_after_of_runs`: on every run the stage lies in `After` almost surely.
* `ae_after`: the input `hafter` of `N6_2Contact.n6_2_of_two`.
* `n6_2_of_run`: node 6.2 from the remaining input `hrun` alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_2After

open IGBlueprint

/-- Stages with a continuous trace that is constant, and nonzero at positive times, at the
rational times after the lifetime. -/
def After : Set Stage :=
  {a | Continuous a.η} ∩
    (⋂ q : ℚ, ⋂ r : ℚ, {a | a.life ≤ (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) →
      a.life ≤ (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) →
        a.η (q : ℝ).toNNReal = a.η (r : ℝ).toNNReal}) ∩
    (⋂ q : ℚ, {a | a.life ≤ (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) → 0 < q →
      a.η (q : ℝ).toNNReal ≠ 0})

theorem measurableSet_after : MeasurableSet After := by
  have hl := PathMeasurable.measurable_life
  have hle : ∀ c : ℝ≥0∞, Measurable fun a : Stage => a.life ≤ c := fun c =>
    measurableSet_setOf.1 (measurableSet_le hl measurable_const)
  have hz : ∀ t : ℝ≥0, Measurable fun a : Stage => a.η t = 0 := fun t =>
    measurableSet_setOf.1 (PathMeasurable.measurable_eta_at t (measurableSet_singleton 0))
  have heq : ∀ t u : ℝ≥0, Measurable fun a : Stage => a.η t = a.η u := fun t u =>
    measurableSet_setOf.1 (measurableSet_eq_fun (PathMeasurable.measurable_eta_at t)
      (PathMeasurable.measurable_eta_at u))
  refine (PathMeasurable.measurableSet_cont.inter
    (MeasurableSet.iInter fun q => MeasurableSet.iInter fun r => ?_)).inter
    (MeasurableSet.iInter fun q => ?_)
  · exact measurableSet_setOf.2 ((hle _).imp ((hle _).imp (heq _ _)))
  · exact measurableSet_setOf.2 ((hle _).imp
      ((measurable_const : Measurable fun _ : Stage => (0 : ℚ) < q).imp (hz _).not))

variable {k : ℝ} {w : Word}

/-- On every run, the stage lies in `After` almost surely. -/
theorem ae_after_of_runs (hk : ordinary k) (hw : w.ready) {e : Experiment}
    {X : e.space → Stage} (hR : Runs k w e.law X) : ∀ᵐ ω ∂e.law, X ω ∈ After := by
  have hinj : ∀ᵐ ω ∂e.law, InjOn (X ω).η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (X ω).life} := by
    rcases lt_or_eq_of_le hk.2 with hlt | heq
    · exact N2_8.ae_inj_of_runs hk.1 hlt hw.1 hR
    · subst heq
      exact N2_8Four.injAtFour w e X hR
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  filter_upwards [hinj, hae, hE.2.2.2.2] with ω hi hfg hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, -⟩ := hp
  have hlife0 : (X ω).life ≠ 0 := fun hz => hw.2 (h0 hz)
  have hfr : ∀ t : ℝ≥0, (X ω).life ≤ (t : ℝ≥0∞) → (X ω).η t = (X ω).η (X ω).life.toNNReal :=
    hfg.2.2.2.1
  have hη0 : (X ω).η 0 = 0 := hfg.2.1.1
  refine ⟨⟨N2_5.continuous_eta_of_generated hfg.2, ?_⟩, ?_⟩
  · simp only [mem_iInter, mem_setOf_eq]
    intro q r hq hr
    rw [hfr _ hq, hfr _ hr]
  · simp only [mem_iInter, mem_setOf_eq]
    intro q hq _ hz
    rw [hfr _ hq] at hz
    have hfin : (X ω).life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hq
    have hmem : (X ω).life.toNNReal ∈ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (X ω).life} :=
      ENNReal.coe_toNNReal_le_self
    have hmem0 : (0 : ℝ≥0) ∈ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (X ω).life} := by
      show ((0 : ℝ≥0) : ℝ≥0∞) ≤ (X ω).life
      simp
    have h1 := hi hmem hmem0 (hz.trans hη0.symm)
    exact hlife0 (((ENNReal.toNNReal_eq_zero_iff _).1 h1).resolve_right hfin)

/-- `v ≤ r` for a real `r > v` gives `v ≤ r.toNNReal`. -/
theorem le_toNNReal_of_lt {v : ℝ≥0} {r : ℝ} (h : (v : ℝ) ≤ r) : v ≤ r.toNNReal := by
  have h1 := Real.toNNReal_le_toNNReal h
  rwa [Real.toNNReal_coe] at h1

/-- **No return to `0` at or after the lifetime** (the input `hafter` of node 6.2). -/
theorem ae_after (hk : ordinary k) (hw : w.ready) :
    ∀ᵐ a ∂stageLaw k w, ∀ v : ℝ≥0, a.life ≤ (v : ℝ≥0∞) → 0 < v → a.η v ≠ 0 := by
  filter_upwards [N6_2Parts.ae_stageLaw_of (N6_2Parts.stageLaw_exists hk hw) measurableSet_after
    fun e X hR => ae_after_of_runs hk hw hR] with a ha
  obtain ⟨⟨hc, hconst⟩, hnz⟩ := ha
  have hc' : Continuous a.η := hc
  simp only [mem_iInter, mem_setOf_eq] at hconst hnz
  intro v hv _
  obtain ⟨r, hvr, -⟩ := exists_rat_btwn (lt_add_one (v : ℝ))
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt v.coe_nonneg hvr
  have hrl : a.life ≤ (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) :=
    hv.trans (ENNReal.coe_le_coe.2 (le_toNNReal_of_lt hvr.le))
  -- rationals decreasing to `v`
  have hpos : ∀ n : ℕ, (v : ℝ) < v + 1 / ((n : ℝ) + 1) := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose q hq using fun n : ℕ => exists_rat_btwn (hpos n)
  have hlim : Tendsto (fun n : ℕ => (v : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (v : ℝ)) := by
    have h := (tendsto_const_nhds (x := (v : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at h
  have htq : Tendsto (fun n => ((q n : ℚ) : ℝ)) atTop (𝓝 (v : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => (hq n).1.le) (fun n => (hq n).2.le)
  have htq' : Tendsto (fun n => ((q n : ℚ) : ℝ).toNNReal) atTop (𝓝 ((v : ℝ).toNNReal)) :=
    (continuous_real_toNNReal.tendsto _).comp htq
  rw [Real.toNNReal_coe] at htq'
  have hηt : Tendsto (fun n => a.η ((q n : ℚ) : ℝ).toNNReal) atTop (𝓝 (a.η v)) :=
    (hc'.tendsto v).comp htq'
  have hconstn : ∀ n, a.η ((q n : ℚ) : ℝ).toNNReal = a.η (r : ℝ).toNNReal := fun n =>
    hconst (q n) r (hv.trans (ENNReal.coe_le_coe.2 (le_toNNReal_of_lt (hq n).1.le))) hrl
  have heqv : a.η v = a.η (r : ℝ).toNNReal :=
    tendsto_nhds_unique hηt ((tendsto_congr hconstn).2 tendsto_const_nhds)
  rw [heqv]
  exact hnz r hrl (by exact_mod_cast hr0)

/-- **Node 6.2 from the contact input alone.** -/
theorem n6_2_of_run (k : ℝ) (w : Word) (s : Side) (hk : ordinary k) (hw : w.ready)
    (h : w.cum s 0 < avoid k)
    (hrun : ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
      ∀ᵐ ω ∂e.law, ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧
        (X ω).V s 0 t = (X ω).W t) :
    ∀ᵐ c ∂chordal k w, ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), c.run t ∈ s.physicalRay :=
  N6_2Contact.n6_2_of_two k w s hk hw h (ae_after hk hw) hrun

end IGBlueprint.Lib.N6_2After
