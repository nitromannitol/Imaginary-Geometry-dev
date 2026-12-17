import IGBlueprint.Lib.N24_5F
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N17_2Chart
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Node 24.5: a measurable version of the path of a ray

`PlaneRay.path` is the class of `u ↦ pathF e u` (`0` before time `0`, `η (log (u/(1-u)))` on
`(0,1)`, `∞` after). On the measurable set `RegSet` of rays with continuous `U, η` that tend to
`0` at `-∞` and to `∞` at `+∞` (read on rational times), `pathF e` is continuous and the path is
`ofRaw (rawP e)` with `rawP` measurable into `C(I, Sph)`. Hence `pathM = ofRaw ∘ rawP` is a
measurable map to `Curve` equal to `path` on `RegSet` (`path_eq_pathM`), and every generated
transient ray is in `RegSet` (`mem_regSet`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N24_5

open IGBlueprint IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable

theorem sph_borel' : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] sph_borel'

/-- The function whose class is `e.path` (the body of `PlaneRay.path`). -/
def pathF (e : PlaneRay) (t : ℝ) : Sph :=
  if t ≤ 0 then pt 0 else if t < 1 then pt (e.η (Real.log (t/(1-t)))) else pole

theorem path_eq_ofFun (e : PlaneRay) : e.path = Curve.ofFun (pathF e) := rfl

/-! ### Regular rays -/

/-- Rays with continuous `U, η`, `η → 0` at `-∞` and `‖η‖ → ∞` at `+∞`, on rational times. -/
def RegSet : Set PlaneRay :=
  {a | Continuous a.U ∧ Continuous a.η} ∩
    ({a | ∀ k : ℕ, ∃ N : ℕ, ∀ q : ℚ, (q : ℝ) ≤ -(N : ℝ) → ‖a.η q‖ ≤ 1 / ((k : ℝ) + 1)} ∩
      {a | ∀ k : ℕ, ∃ N : ℕ, ∀ q : ℚ, (N : ℝ) ≤ q → (k : ℝ) ≤ ‖a.η q‖})

theorem measurableSet_regSet : MeasurableSet RegSet := by
  have h1 : Measurable fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      measurable_obs)))
  have e1 : {a : PlaneRay | Continuous a.U ∧ Continuous a.η} =
      (fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η)) ⁻¹' {true} := by
    ext a; simp
  have hn : ∀ q : ℚ, Measurable fun a : PlaneRay => ‖a.η q‖ := fun q =>
    (measurable_rayη q).norm
  refine (e1 ▸ h1 (measurableSet_singleton true)).inter (MeasurableSet.inter ?_ ?_)
  · simp only [setOf_forall, setOf_exists]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun q =>
      MeasurableSet.iInter fun _ => measurableSet_le (hn q) measurable_const
  · simp only [setOf_forall, setOf_exists]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun q =>
      MeasurableSet.iInter fun _ => measurableSet_le measurable_const (hn q)

/-- A closed condition on rational points of an open set holds on the whole set. -/
theorem closed_of_rat {f : ℝ → ℝ} (hf : Continuous f) {I : Set ℝ} (hI : IsOpen I) {K : Set ℝ}
    (hK : IsClosed K) (h : ∀ q : ℚ, (q : ℝ) ∈ I → f q ∈ K) : ∀ s ∈ I, f s ∈ K := by
  intro s hs
  have hsub := Rat.denseRange_cast.open_subset_closure_inter hI hs
  have hcl : closure (I ∩ range ((↑) : ℚ → ℝ)) ⊆ f ⁻¹' K := by
    refine (hK.preimage hf).closure_subset_iff.2 ?_
    rintro _ ⟨hI', q, rfl⟩
    exact h q hI'
  exact hcl hsub

theorem tendsto_atBot_of_regSet {a : PlaneRay} (ha : a ∈ RegSet) :
    Tendsto a.η atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := ha.2.1 k
  rw [eventually_atBot]
  refine ⟨-(N : ℝ) - 1, fun s hs => ?_⟩
  have hc : Continuous fun s => ‖a.η s‖ := ha.1.2.norm
  have h := closed_of_rat hc isOpen_Iio isClosed_Iic (I := Iio (-(N : ℝ)))
    (K := Iic (1 / ((k : ℝ) + 1))) (fun q hq => hN q (le_of_lt hq)) s (by
      show s < -(N : ℝ); linarith)
  rw [dist_zero_right]
  exact lt_of_le_of_lt h hk

theorem tendsto_atTop_of_regSet {a : PlaneRay} (ha : a ∈ RegSet) :
    Tendsto a.η atTop (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded, tendsto_atTop]
  intro b
  obtain ⟨k, hk⟩ := exists_nat_ge b
  obtain ⟨N, hN⟩ := ha.2.2 k
  have hc : Continuous fun s => ‖a.η s‖ := ha.1.2.norm
  filter_upwards [eventually_gt_atTop (N : ℝ)] with s hs
  have h := closed_of_rat hc isOpen_Ioi isClosed_Ici (I := Ioi (N : ℝ)) (K := Ici (k : ℝ))
    (fun q hq => hN q (le_of_lt hq)) s hs
  exact hk.trans h

/-! ### Continuity of the path function -/

theorem tendsto_pt_cobounded' : Tendsto pt (Bornology.cobounded ℂ) (𝓝 pole) := by
  have h := OnePoint.tendsto_coe_infty (X := ℂ)
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h
  exact h

theorem log_div_eq' {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    Real.log (s/(1-s)) = Real.log s + -Real.log (1-s) := by
  rw [Real.log_div h0.ne' (by linarith)]
  ring

theorem continuous_pathF {a : PlaneRay} (ha : a ∈ RegSet) : Continuous (pathF a) := by
  have hη : Continuous a.η := ha.1.2
  have hbot := tendsto_atBot_of_regSet ha
  have htop := tendsto_atTop_of_regSet ha
  have hzero : pathF a 0 = pt 0 := by unfold pathF; simp
  have hone : pathF a 1 = pole := by
    unfold pathF; simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, lt_irrefl, ↓reduceIte]
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with h | rfl | h
  · have heq : (fun _ => pt 0) =ᶠ[𝓝 t] pathF a := by
      filter_upwards [gt_mem_nhds h] with s hs
      unfold pathF
      simp only [hs.le, ↓reduceIte]
    exact continuousAt_const.congr heq
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · refine (continuousWithinAt_const (b := pt 0)).congr (fun s hs => ?_) hzero
      unfold pathF
      simp only [show s ≤ 0 from hs, ↓reduceIte]
    · rw [← continuousWithinAt_Ioi_iff_Ici]
      show Tendsto (pathF a) (𝓝[>] 0) (𝓝 (pathF a 0))
      rw [hzero]
      have hlog : Tendsto (fun s : ℝ => Real.log (s/(1-s))) (𝓝[>] 0) atBot := by
        have h2 : Tendsto (fun s : ℝ => -Real.log (1-s)) (𝓝[>] 0) (𝓝 (-Real.log (1-0))) :=
          ((((continuous_const.sub continuous_id).continuousAt (x := (0 : ℝ))).tendsto).log
            (by norm_num)).neg.mono_left nhdsWithin_le_nhds
        have h3 := Real.tendsto_log_nhdsGT_zero.atBot_add h2
        refine h3.congr' ?_
        filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
          with s hs hs1
        exact (log_div_eq' hs hs1.2).symm
      have h4 : Tendsto (fun s : ℝ => pt (a.η (Real.log (s/(1-s))))) (𝓝[>] 0) (𝓝 (pt 0)) :=
        (OnePoint.continuous_coe.tendsto 0).comp (hbot.comp hlog)
      refine h4.congr' ?_
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
        with s hs hs1
      unfold pathF
      simp only [not_le.2 (show (0 : ℝ) < s from hs), hs1.2, ↓reduceIte]
  rcases lt_trichotomy t 1 with h1 | rfl | h1
  · have heq : (fun s => pt (a.η (Real.log (s/(1-s))))) =ᶠ[𝓝 t] pathF a := by
      filter_upwards [lt_mem_nhds h, gt_mem_nhds h1] with s hs0 hs1
      unfold pathF
      simp only [not_le.2 hs0, hs1, ↓reduceIte]
    refine ContinuousAt.congr ?_ heq
    have hq : ContinuousAt (fun s : ℝ => s/(1-s)) t :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by linarith)
    have hl : ContinuousAt (fun s : ℝ => Real.log (s/(1-s))) t :=
      hq.log (div_pos h (by linarith)).ne'
    exact OnePoint.continuous_coe.continuousAt.comp (hη.continuousAt.comp hl)
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · rw [← continuousWithinAt_Iio_iff_Iic]
      show Tendsto (pathF a) (𝓝[<] 1) (𝓝 (pathF a 1))
      rw [hone]
      have hlog : Tendsto (fun s : ℝ => Real.log (s/(1-s))) (𝓝[<] 1) atTop := by
        have h1 : Tendsto (fun s : ℝ => Real.log s) (𝓝[<] 1) (𝓝 (Real.log 1)) :=
          ((Real.continuousAt_log one_ne_zero).tendsto).mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have : Tendsto (fun s : ℝ => 1 - s) (𝓝 1) (𝓝 (1 - 1)) :=
              (continuous_const.sub continuous_id).tendsto 1
            rw [sub_self] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with s hs
            exact sub_pos.2 (show s < 1 from hs)
        have h3 : Tendsto (fun s : ℝ => -Real.log (1-s)) (𝓝[<] 1) atTop :=
          tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h2)
        refine (h1.add_atTop h3).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
        exact (log_div_eq' hs.1 hs.2).symm
      have h4 : Tendsto (fun s : ℝ => pt (a.η (Real.log (s/(1-s))))) (𝓝[<] 1) (𝓝 pole) :=
        tendsto_pt_cobounded'.comp (htop.comp hlog)
      refine h4.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
      unfold pathF
      simp only [not_le.2 hs.1, hs.2, ↓reduceIte]
    · refine (continuousWithinAt_const (b := pole)).congr (fun s hs => ?_) hone
      unfold pathF
      simp only [show ¬ (s ≤ 0) by linarith [show (1 : ℝ) ≤ s from hs],
        not_lt.2 (show (1 : ℝ) ≤ s from hs), ↓reduceIte]
  · have heq : (fun _ => pole) =ᶠ[𝓝 t] pathF a := by
      filter_upwards [lt_mem_nhds h1] with s hs
      unfold pathF
      simp only [show ¬ (s ≤ 0) by linarith, not_lt.2 hs.le, ↓reduceIte]
    exact continuousAt_const.congr heq

/-! ### The measurable path -/

/-- The raw path of a regular ray, and the constant `∞` otherwise. -/
def rawP (a : PlaneRay) : RawCurve :=
  if h : a ∈ RegSet then ⟨fun u => pathF a u, (continuous_pathF h).comp continuous_subtype_val⟩
  else ⟨fun _ => pole, continuous_const⟩

theorem rawP_apply (a : PlaneRay) (u : unitInterval) :
    rawP a u = if a ∈ RegSet then pathF a u else pole := by
  unfold rawP
  split_ifs <;> rfl

theorem measurable_pathF_at (u : ℝ) : Measurable fun a : PlaneRay => pathF a u := by
  unfold pathF
  split_ifs
  · exact measurable_const
  · exact OnePoint.continuous_coe.measurable.comp (measurable_rayη _)
  · exact measurable_const

theorem measurable_rawP : Measurable rawP := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  have e : (fun a => rawP a u) = fun a => if a ∈ RegSet then pathF a u else pole :=
    funext fun a => rawP_apply a u
  rw [e]
  exact Measurable.ite measurableSet_regSet (measurable_pathF_at u) measurable_const

/-- **A measurable version of the path.** -/
def pathM (a : PlaneRay) : Curve := Curve.ofRaw (rawP a)

theorem measurable_pathM : Measurable pathM :=
  continuous_ofRaw.measurable.comp measurable_rawP

theorem path_eq_pathM {a : PlaneRay} (ha : a ∈ RegSet) : a.path = pathM a := by
  rw [path_eq_ofFun]
  refine N17_2Chart.ofFun_eq fun u => ?_
  rw [rawP_apply, if_pos ha]

/-- Generated transient rays are regular. -/
theorem mem_regSet {a : PlaneRay} (hg : a.generated)
    (ht : Tendsto a.η atTop (Bornology.cobounded ℂ)) : a ∈ RegSet := by
  have hU : Continuous a.U := by
    rw [continuous_iff_continuousAt]
    intro x
    exact ((hg (x+1)).2.1).continuousAt (Iic_mem_nhds (by linarith))
  have hη : Continuous a.η := by
    rw [continuous_iff_continuousAt]
    intro x
    exact ((hg (x+1)).2.2.1).continuousAt (Iic_mem_nhds (by linarith))
  have hbot : Tendsto a.η atBot (𝓝 0) := (hg 0).1
  refine ⟨⟨hU, hη⟩, fun k => ?_, fun k => ?_⟩
  · have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨T, hT⟩ := eventually_atBot.1 ((Metric.tendsto_nhds.1 hbot) _ hk)
    obtain ⟨N, hN⟩ := exists_nat_ge (-T)
    refine ⟨N, fun q hq => ?_⟩
    have := hT q (by linarith)
    rw [dist_zero_right] at this
    exact this.le
  · rw [← tendsto_norm_atTop_iff_cobounded, tendsto_atTop_atTop] at ht
    obtain ⟨T, hT⟩ := ht k
    obtain ⟨N, hN⟩ := exists_nat_ge T
    exact ⟨N, fun q hq => hT q (hN.trans hq)⟩

end IGBlueprint.Lib.N24_5
