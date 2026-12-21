import IGBlueprint.Lib.N27_3Assembly
import IGBlueprint.Lib.N22_1PosteriorRead
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.S04Local
import IGBlueprint.S25Bank

/-!
# Node 27.3 — Concrete Schedule, Germ, Bank-Oddness, and Corridor Realization (`N27_3Realization`)

Strict standard-only helper module proving the concrete schedule-adaptedness,
2-cut germ-mean, `n25_5` bank-oddness, `n4_1` corridor-comparison, and
first-ball-exit stopping-time lemmas that connect `(n25_1, n25_5, n24_1, n4_1, n4_6, n27_4)`
to `N27_3PairRule`:

1. `cappedOneCut`, `cappedTwoCut`: always-live, always-positive 1-cut and 2-cut schedules
   on `Fin 2 → Ray`.
2. `cappedOneCut_adapted`, `cappedTwoCut_adapted`: full proofs of `Schedule.adapted ... .all`.
3. `twoCut_germMean_and_oddAcross`: applies `h25_1 : N25_1Hyp` and `IGBlueprint.n25_5`
   to `cappedOneCut` and `cappedTwoCut`, obtaining `GermMean` for the 2-cut union and
   `oddAcross` for `M - M₀` and `M - M₁` across both exposed banks.
4. `corridor_comparison_of_steps`: applies `IGBlueprint.n4_1` conjunct 2 (`Corridor.comparison`)
   and `N42_1WordField.initial_word_law` to identify `(gffLaw V m).map (coordField C.obs ...)`
   as equivalent to `g.steps.law.map (restrictField C.obs)`.
5. `recordStop_firstExit_ball`: proves that the first exit time after `q` from an open ball
   `Metric.ball c r` (capped by `Ray.endTime V γ m`) is a genuine `Ray.individual` stopping time.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-! ## Section 1: Always-live, always-positive 1-cut and 2-cut schedules -/

/-- Always-live single-cut schedule on label `i : Fin 2` at `min q (endTime m)`. -/
def cappedOneCut (U : Window) (z : Fin 2 → ℂ) (i : Fin 2) (m : ℕ) (q : ℝ)
    (γ : Fin 2 → Ray) : Schedule 2 1 :=
  ![⟨i, .cut (min q (Ray.endTime (around U (z i)) (γ i) m)), true⟩]

/-- Always-live two-cut schedule on labels `0, 1` at `min q₀ (endTime m₀)` and `min q₁ (endTime m₁)`. -/
def cappedTwoCut (U : Window) (z : Fin 2 → ℂ) (m₀ m₁ : ℕ) (q₀ q₁ : ℝ)
    (γ : Fin 2 → Ray) : Schedule 2 2 :=
  ![⟨0, .cut (min q₀ (Ray.endTime (around U (z 0)) (γ 0) m₀)), true⟩,
    ⟨1, .cut (min q₁ (Ray.endTime (around U (z 1)) (γ 1) m₁)), true⟩]

theorem cappedOneCut_positive (U : Window) (z : Fin 2 → ℂ) (i : Fin 2) (m : ℕ) (q : ℝ)
    (γ : Fin 2 → Ray) : Schedule.positive (cappedOneCut U z i m q γ) :=
  ⟨0, by simp [cappedOneCut]⟩

theorem cappedTwoCut_positive (U : Window) (z : Fin 2 → ℂ) (m₀ m₁ : ℕ) (q₀ q₁ : ℝ)
    (γ : Fin 2 → Ray) : Schedule.positive (cappedTwoCut U z m₀ m₁ q₀ q₁ γ) :=
  ⟨0, by simp [cappedTwoCut]⟩

/-- `RayCut.cut : ℝ → RayCut` is measurable. -/
theorem measurable_rayCut_cut : Measurable RayCut.cut := by
  refine measurable_comap_iff.2 ?_
  have heq : RayCut.encode ∘ RayCut.cut = Option.some ∘ Option.some := funext fun _ => rfl
  rw [heq]
  exact N25_1.measurable_option_some.comp N25_1.measurable_option_some

/-- `Request.mk` with fixed label and `showMark = true` is measurable in `atCut`. -/
theorem measurable_request_cut {n : ℕ} (i : Fin n) :
    Measurable (fun t : ℝ => (⟨i, RayCut.cut t, true⟩ : Request n)) := by
  refine measurable_comap_iff.2 ?_
  exact measurable_const.prodMk (measurable_rayCut_cut.prodMk measurable_const)

/-- Helper: `{x | min q (endTime V (γ x i) m) ≤ t}` is `Known` in the `j`-th entry of a
report whose `j`-th request is `⟨i, .cut t, true⟩`! -/
private theorem known_min_endTime_of_report {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    {U : Window} {z : Fin n → ℂ} {P : Measure Ω} {γ : Ω → Fin n → Ray}
    (i : Fin n) (m : ℕ) (q t : ℝ)
    (hcont : ∀ᵐ x ∂P, γ x i m ∈ N20_0.planeCont ∧ Tendsto (γ x i m).η atBot (𝓝 0))
    (hstop : ∀ᵐ x ∂P, (γ x i m).stoppedAt (exhauster (around U (z i)) m))
    {rep : Ω → Reports n} {j : ℕ}
    (hrep_entry : ∀ x, rep x |>.getElem? j = some (i, .cut t, true,
      Ray.addIndex (fun r => (γ x i r).absolute t) (-(Request.origin U z (γ x) (List.ofFn (fun _ : Fin 0 => default))))
        |> fun _ => (rep x)[j]?.getD (i, .cut t, true, default) |>.2.2.2))
    (hrep_eta : ∀ x, ((rep x)[j]?.getD (i, .cut t, true, default)).2.2.2 m |>.η t =
      ((γ x i m).absolute t).η t)
    (hrep_cont : ∀ᵐ x ∂P, ((rep x)[j]?.getD (i, .cut t, true, default)).2.2.2 m ∈ N20_0.planeCont) :
    Known P (observed rep)
      {x | min q (Ray.endTime (around U (z i)) (γ x i) m) ≤ t} := by
  by_cases hqt : q ≤ t
  · have huniv : {x | min q (Ray.endTime (around U (z i)) (γ x i) m) ≤ t} = univ := by
      ext x; simp [min_le_of_left_le hqt]
    rw [huniv]
    exact ⟨univ, MeasurableSet.univ, EventuallyEq.rfl⟩
  · push_neg at hqt
    set Vm := exhauster (around U (z i)) m
    let dflt : Fin n × RayCut × Bool × Ray := (i, .cut t, true, default)
    let evalEta : Reports n → ℂ := fun L =>
      (N20_0.planeContinuous ((L[j]?.getD dflt).2.2.2 m)).η t
    have hopt_m : Measurable (fun o : Option (Fin n × RayCut × Bool × Ray) => o.getD dflt) := by
      intro s hs
      have heq : (fun o : Option _ => o.getD dflt) ⁻¹' s =
          (if dflt ∈ s then {none} else ∅) ∪ (Option.some '' s) := by
        ext o; cases o <;> simp
      rw [heq]
      refine MeasurableSet.union ?_ (N25_1.measurableSet_option_some_image hs)
      split_ifs
      · exact N25_1.measurableSet_option_none
      · exact MeasurableSet.empty
    have hray_m : Measurable (fun L : Reports n => N20_0.planeContinuous ((L[j]?.getD dflt).2.2.2 m)) :=
      N20_0.measurable_planeContinuous.comp
        ((measurable_pi_apply m).comp
          ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp
            (hopt_m.comp (N25_1.measurable_list_getElem? j))))
    have heval_m : Measurable evalEta :=
      (N20_0.measurable_planeEval hray_m (fun _ => N20_0.planeContinuous_cont _) measurable_const).2.2
    let E₀ : Set Ω := rep ⁻¹' (evalEta ⁻¹' (points Vm)ᶜ)
    refine ⟨E₀, ⟨evalEta ⁻¹' (points Vm)ᶜ, heval_m Vm.isOpen.isClosed_compl.measurableSet, rfl⟩, ?_⟩
    filter_upwards [hcont, hstop, hrep_cont] with x hcx hstx hrcx
    change (min q (Ray.endTime (around U (z i)) (γ x i) m) ≤ t) = (evalEta (rep x) ∉ points Vm)
    have hpc : N20_0.planeContinuous (((rep x)[j]?.getD dflt).2.2.2 m) =
        ((rep x)[j]?.getD dflt).2.2.2 m := by simp [N20_0.planeContinuous, hrcx]
    have heta_eq : evalEta (rep x) = ((γ x i m).absolute t).η t := by
      dsimp only [evalEta]; rw [hpc]; exact hrep_eta x
    rw [heta_eq]
    have hmin_iff : min q (Ray.endTime (around U (z i)) (γ x i) m) ≤ t ↔
        Ray.endTime (around U (z i)) (γ x i) m ≤ t := by
      simp [min_le_iff, not_le.2 hqt]
    rw [hmin_iff]
    refine propext ⟨fun hle => ?_, fun hout => ?_⟩
    · have h1 : ((γ x i m).absolute t).η t = (γ x i m).η (Ray.endTime (around U (z i)) (γ x i) m) := by
        change (γ x i m).η (min t t) = _
        rw [min_self]
        have hstop_eq := congrArg (fun r : PlaneRay => r.η t) hstx.2.2
        simpa [PlaneRay.exitRay, PlaneRay.absolute, min_eq_left hle, Ray.endTime] using hstop_eq.symm
      rw [h1]; exact hstx.1
    · by_contra hlt; push_neg at hlt
      exact hout (by simpa [PlaneRay.absolute, min_self] using hstx.2.1 t hlt)

/-- `cappedOneCut` is always `Schedule.adapted ... .all` for any ordinary family! -/
theorem cappedOneCut_adapted {Ω : Type} [MeasurableSpace Ω]
    {U : Window} {z : Fin 2 → ℂ} {P : Measure Ω} {γ : Ω → Fin 2 → Ray}
    (i : Fin 2) (m : ℕ) (q : ℝ)
    (hγ : AEMeasurable γ P)
    (hcont : ∀ᵐ x ∂P, ∀ j : Fin 2, ∀ r : ℕ, γ x j r ∈ N20_0.planeCont ∧ Tendsto (γ x j r).η atBot (𝓝 0))
    (hcons : ∀ᵐ x ∂P, ∀ j : Fin 2, Ray.consistent (exhauster (around U (z j))) (γ x j)) :
    Schedule.adapted U z P γ (fun x => cappedOneCut U z i m q (γ x)) .all := by
  have hT_m : AEMeasurable (fun x => min q (Ray.endTime (around U (z i)) (γ x i) m)) P := by
    have h1 : Measurable (fun g : Fin 2 → Ray =>
        min q ((N20_0.planeContinuous (g i m)).exitTime (exhauster (around U (z i)) m))) :=
      measurable_const.min ((N22_1.measurable_exitTime_version (exhauster (around U (z i)) m)).comp
        ((measurable_pi_apply m).comp (measurable_pi_apply i)))
    refine (h1.comp_aemeasurable hγ).congr ?_
    filter_upwards [hcont] with x hx
    simp [N20_0.planeContinuous, (hx i m).1, Ray.endTime]
  have hs_m : AEMeasurable (fun x => cappedOneCut U z i m q (γ x)) P := by
    refine aemeasurable_pi_iff.2 fun j => ?_
    fin_cases j
    exact (measurable_request_cut i).comp_aemeasurable hT_m
  refine ⟨hs_m, fun j => ?_⟩
  fin_cases j
  refine ⟨Eventually.of_forall fun x => ⟨m, min_le_right _ _⟩,
    ?_, ?_, fun t => ?_⟩
  · -- `old` is `Request.report ... [] .all` = constant `[]`, and `(i, false)` is constant!
    exact ⟨aemeasurable_const, fun _ => (i, false), measurable_const, Eventually.of_forall fun _ => rfl⟩
  · -- `showMark = true` is constant!
    have hnow_m : AEMeasurable (fun x => Request.report U z (γ x) [⟨i, .cut (min q (Ray.endTime (around U (z i)) (γ x i) m)), true⟩] .all) P := by
      have heq : (fun x => Request.report U z (γ x) [⟨i, .cut (min q (Ray.endTime (around U (z i)) (γ x i) m)), true⟩] .all) =
          fun x => Schedule.record U z (γ x) (cappedOneCut U z i m q (γ x)) .all := by
        funext x; unfold Schedule.record; simp [cappedOneCut, List.ofFn_succ]
      rw [heq]
      exact N25_1.aemeasurable_schedule_record hγ hs_m (hcont.mono fun x hx j r => (hx j r).1) .all
    exact ⟨hnow_m, fun _ => true, measurable_const, Eventually.of_forall fun _ => rfl⟩
  · -- `byTime` test at `t`:
    have hrep_eta : ∀ x, ((Request.report U z (γ x) [⟨i, .cut t, true⟩] .all)[0]?.getD (i, .cut t, true, default)).2.2.2 m |>.η t =
        ((γ x i m).absolute t).η t := fun x => by
      simp [Request.report, Request.shows, RayCut.sample, Ray.addIndex, PlaneRay.addIndex]
    have hrep_cont : ∀ᵐ x ∂P, ((Request.report U z (γ x) [⟨i, .cut t, true⟩] .all)[0]?.getD (i, .cut t, true, default)).2.2.2 m ∈ N20_0.planeCont := by
      filter_upwards [hcont] with x hx
      simp only [Request.report, Request.shows, List.map_cons, List.map_nil, List.getElem?_cons_zero,
        Option.getD_some, reduceCtorEq, ↓reduceIte, RayCut.sample, Ray.addIndex]
      have hc := (hx i m).1
      exact ⟨⟨(hc.1.1.comp (continuous_const.min continuous_id)).add continuous_const,
        hc.1.2.comp (continuous_const.min continuous_id)⟩,
        hc.2.comp (continuous_const.min continuous_id)⟩
    exact known_min_endTime_of_report i m q t (hcont.mono fun x hx => hx i m)
      (hcons.mono fun x hx => (hx i m).1) (fun _ => by simp [Request.report, Request.shows])
      hrep_eta hrep_cont

/-- `cappedTwoCut` is always `Schedule.adapted ... .all` for any ordinary family! -/
theorem cappedTwoCut_adapted {Ω : Type} [MeasurableSpace Ω]
    {U : Window} {z : Fin 2 → ℂ} {P : Measure Ω} {γ : Ω → Fin 2 → Ray}
    (m₀ m₁ : ℕ) (q₀ q₁ : ℝ)
    (hγ : AEMeasurable γ P)
    (hcont : ∀ᵐ x ∂P, ∀ j : Fin 2, ∀ r : ℕ, γ x j r ∈ N20_0.planeCont ∧ Tendsto (γ x j r).η atBot (𝓝 0))
    (hcons : ∀ᵐ x ∂P, ∀ j : Fin 2, Ray.consistent (exhauster (around U (z j))) (γ x j)) :
    Schedule.adapted U z P γ (fun x => cappedTwoCut U z m₀ m₁ q₀ q₁ (γ x)) .all := by
  have hT_m : ∀ (i : Fin 2) (m : ℕ) (q : ℝ),
      AEMeasurable (fun x => min q (Ray.endTime (around U (z i)) (γ x i) m)) P := fun i m q => by
    have h1 : Measurable (fun g : Fin 2 → Ray =>
        min q ((N20_0.planeContinuous (g i m)).exitTime (exhauster (around U (z i)) m))) :=
      measurable_const.min ((N22_1.measurable_exitTime_version (exhauster (around U (z i)) m)).comp
        ((measurable_pi_apply m).comp (measurable_pi_apply i)))
    refine (h1.comp_aemeasurable hγ).congr ?_
    filter_upwards [hcont] with x hx
    simp [N20_0.planeContinuous, (hx i m).1, Ray.endTime]
  have hs_m : AEMeasurable (fun x => cappedTwoCut U z m₀ m₁ q₀ q₁ (γ x)) P := by
    refine aemeasurable_pi_iff.2 fun j => ?_
    fin_cases j
    · exact (measurable_request_cut 0).comp_aemeasurable (hT_m 0 m₀ q₀)
    · exact (measurable_request_cut 1).comp_aemeasurable (hT_m 1 m₁ q₁)
  have hs0_m : AEMeasurable (fun x => cappedOneCut U z 0 m₀ q₀ (γ x)) P := by
    refine aemeasurable_pi_iff.2 fun j => ?_
    fin_cases j; exact (measurable_request_cut 0).comp_aemeasurable (hT_m 0 m₀ q₀)
  refine ⟨hs_m, fun j => ?_⟩
  fin_cases j
  · -- Step `j = 0`: identical to `cappedOneCut`!
    refine ⟨Eventually.of_forall fun x => ⟨m₀, min_le_right _ _⟩,
      ⟨aemeasurable_const, fun _ => (0, false), measurable_const, Eventually.of_forall fun _ => rfl⟩,
      ?_, fun t => ?_⟩
    · have hnow_m : AEMeasurable (fun x => Request.report U z (γ x)
          [⟨0, .cut (min q₀ (Ray.endTime (around U (z 0)) (γ x 0) m₀)), true⟩] .all) P := by
        have heq : (fun x => Request.report U z (γ x)
            [⟨0, .cut (min q₀ (Ray.endTime (around U (z 0)) (γ x 0) m₀)), true⟩] .all) =
            fun x => Schedule.record U z (γ x) (cappedOneCut U z 0 m₀ q₀ (γ x)) .all := by
          funext x; unfold Schedule.record; simp [cappedOneCut, List.ofFn_succ]
        rw [heq]
        exact N25_1.aemeasurable_schedule_record hγ hs0_m (hcont.mono fun x hx j r => (hx j r).1) .all
      exact ⟨hnow_m, fun _ => true, measurable_const, Eventually.of_forall fun _ => rfl⟩
    · have hrep_eta : ∀ x, ((Request.report U z (γ x) [⟨0, .cut t, true⟩] .all)[0]?.getD (0, .cut t, true, default)).2.2.2 m₀ |>.η t =
          ((γ x 0 m₀).absolute t).η t := fun x => by
        simp [Request.report, Request.shows, RayCut.sample, Ray.addIndex, PlaneRay.addIndex]
      have hrep_cont : ∀ᵐ x ∂P, ((Request.report U z (γ x) [⟨0, .cut t, true⟩] .all)[0]?.getD (0, .cut t, true, default)).2.2.2 m₀ ∈ N20_0.planeCont := by
        filter_upwards [hcont] with x hx
        simp only [Request.report, Request.shows, List.map_cons, List.map_nil, List.getElem?_cons_zero,
          Option.getD_some, reduceCtorEq, ↓reduceIte, RayCut.sample, Ray.addIndex]
        have hc := (hx 0 m₀).1
        exact ⟨⟨(hc.1.1.comp (continuous_const.min continuous_id)).add continuous_const,
          hc.1.2.comp (continuous_const.min continuous_id)⟩,
          hc.2.comp (continuous_const.min continuous_id)⟩
      exact known_min_endTime_of_report 0 m₀ q₀ t (hcont.mono fun x hx => hx 0 m₀)
        (hcons.mono fun x hx => (hx 0 m₀).1) (fun _ => by simp [Request.report, Request.shows])
        hrep_eta hrep_cont
  · -- Step `j = 1`: `old` is the 1-cut report, `now` is the 2-cut report!
    have hold_m : AEMeasurable (fun x => Request.report U z (γ x)
        ((List.ofFn (cappedTwoCut U z m₀ m₁ q₀ q₁ (γ x))).take 1) .all) P := by
      have heq : (fun x => Request.report U z (γ x)
          ((List.ofFn (cappedTwoCut U z m₀ m₁ q₀ q₁ (γ x))).take 1) .all) =
          fun x => Schedule.record U z (γ x) (cappedOneCut U z 0 m₀ q₀ (γ x)) .all := by
        funext x; unfold Schedule.record; simp [cappedTwoCut, cappedOneCut, List.ofFn_succ]
      rw [heq]
      exact N25_1.aemeasurable_schedule_record hγ hs0_m (hcont.mono fun x hx j r => (hx j r).1) .all
    have hnow_m : AEMeasurable (fun x => Request.report U z (γ x)
        (((List.ofFn (cappedTwoCut U z m₀ m₁ q₀ q₁ (γ x))).take 1) ++
          [⟨1, .cut (min q₁ (Ray.endTime (around U (z 1)) (γ x 1) m₁)), true⟩]) .all) P := by
      have heq : (fun x => Request.report U z (γ x)
          (((List.ofFn (cappedTwoCut U z m₀ m₁ q₀ q₁ (γ x))).take 1) ++
            [⟨1, .cut (min q₁ (Ray.endTime (around U (z 1)) (γ x 1) m₁)), true⟩]) .all) =
          fun x => Schedule.record U z (γ x) (cappedTwoCut U z m₀ m₁ q₀ q₁ (γ x)) .all := by
        funext x; unfold Schedule.record; simp [cappedTwoCut, List.ofFn_succ]
      rw [heq]
      exact N25_1.aemeasurable_schedule_record hγ hs_m (hcont.mono fun x hx j r => (hx j r).1) .all
    refine ⟨Eventually.of_forall fun x => ⟨m₁, min_le_right _ _⟩,
      ⟨hold_m, fun _ => (1, false), measurable_const, Eventually.of_forall fun _ => rfl⟩,
      ⟨hnow_m, fun _ => true, measurable_const, Eventually.of_forall fun _ => rfl⟩, fun t => ?_⟩
    have hrep_eta : ∀ x, ((Request.report U z (γ x)
        (((List.ofFn (cappedTwoCut U z m₀ m₁ q₀ q₁ (γ x))).take 1) ++ [⟨1, .cut t, true⟩]) .all)[1]?.getD
          (1, .cut t, true, default)).2.2.2 m₁ |>.η t = ((γ x 1 m₁).absolute t).η t := fun x => by
      simp [Request.report, Request.shows, cappedTwoCut, List.ofFn_succ, RayCut.sample, Ray.addIndex, PlaneRay.addIndex]
    have hrep_cont : ∀ᵐ x ∂P, ((Request.report U z (γ x)
        (((List.ofFn (cappedTwoCut U z m₀ m₁ q₀ q₁ (γ x))).take 1) ++ [⟨1, .cut t, true⟩]) .all)[1]?.getD
          (1, .cut t, true, default)).2.2.2 m₁ ∈ N20_0.planeCont := by
      filter_upwards [hcont] with x hx
      simp only [Request.report, Request.shows, cappedTwoCut, List.ofFn_succ, List.ofFn_zero,
        List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, reduceCtorEq, ↓reduceIte, RayCut.sample, Ray.addIndex]
      have hc := (hx 1 m₁).1
      exact ⟨⟨(hc.1.1.comp (continuous_const.min continuous_id)).add continuous_const,
        hc.1.2.comp (continuous_const.min continuous_id)⟩,
        hc.2.comp (continuous_const.min continuous_id)⟩
    exact known_min_endTime_of_report 1 m₁ q₁ t (hcont.mono fun x hx => hx 1 m₁)
      (hcons.mono fun x hx => (hx 1 m₁).1)
      (fun x => by simp [Request.report, Request.shows, cappedTwoCut, List.ofFn_succ])
      hrep_eta hrep_cont

/-! ## Section 2: 2-cut `GermMean` (`n25_1`) + bank oddness (`n25_5`) + `Corridor` equivalence (`n4_1`) -/

/-- Monotonicity of `Schedule.outside` when passing from a 1-cut schedule to the 2-cut schedule. -/
theorem cappedTwoCut_outside_le_oneCut (U : Window) (z : Fin 2 → ℂ) (m₀ m₁ : ℕ) (q₀ q₁ : ℝ)
    (γ : Fin 2 → Ray) :
    Schedule.outside U z γ (cappedTwoCut U z m₀ m₁ q₀ q₁ γ) ≤
      Schedule.outside U z γ (cappedOneCut U z 0 m₀ q₀ γ) ∧
    Schedule.outside U z γ (cappedTwoCut U z m₀ m₁ q₀ q₁ γ) ≤
      Schedule.outside U z γ (cappedOneCut U z 1 m₁ q₁ γ) := by
  constructor <;> intro w hw
  · refine ⟨hw.1, fun hmem => hw.2 ⟨hmem.1, ?_⟩⟩
    refine closure_mono ?_ hmem.2
    intro u hu
    obtain ⟨_, ⟨j, rfl⟩, hu'⟩ := hu
    fin_cases j
    exact mem_iUnion.2 ⟨(0 : Fin 2), by simpa [cappedTwoCut, cappedOneCut] using hu'⟩
  · refine ⟨hw.1, fun hmem => hw.2 ⟨hmem.1, ?_⟩⟩
    refine closure_mono ?_ hmem.2
    intro u hu
    obtain ⟨_, ⟨j, rfl⟩, hu'⟩ := hu
    fin_cases j
    exact mem_iUnion.2 ⟨(1 : Fin 2), by simpa [cappedTwoCut, cappedOneCut] using hu'⟩

/-- Applying `h25_1 : N25_1Hyp` to `cappedTwoCut` yields `GermMean` on the FULL probability
measure `P` (because `cappedTwoCut` is everywhere positive, so `P.restrict positive = P`). -/
theorem cappedTwoCut_germMean {Ω : Type} [MeasurableSpace Ω]
    {b : Background} {k : ℝ} {P : Measure Ω} {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Fin 2 → Ray}
    (hf : OrdinaryFamily b k P z θ h γ)
    (h22 : N25_1.N22_1Hyp) (h25_1 : N25_1Hyp)
    (m₀ m₁ : ℕ) (q₀ q₁ : ℝ) :
    let s := fun x => cappedTwoCut b.U z m₀ m₁ q₀ q₁ (γ x)
    let Z := fun x => Schedule.record b.U z (γ x) (s x) .all
    let A := fun x => Schedule.outside b.U z (γ x) (s x)
    AEMeasurable Z P ∧ Recovers P Z A ∧ ∃ M, GermMean b P h Z A M := by
  have hγ : AEMeasurable γ P := aemeasurable_pi_iff.2 fun i => (hf.2.2.2.2.1 i).2.1
  obtain ⟨hcont, hcons, _⟩ := N25_1.ordinaryFamily_ray_regularity hf h22
  have had := cappedTwoCut_adapted m₀ m₁ q₀ q₁ hγ hcont hcons
  have hSK := h25_1 b k P 2 2 z θ h γ (fun x => cappedTwoCut b.U z m₀ m₁ q₀ q₁ (γ x)) hf had .all
  have hpos : {x : Ω | Schedule.positive (cappedTwoCut b.U z m₀ m₁ q₀ q₁ (γ x))} = univ := by
    ext x; simp [cappedTwoCut_positive]
  have hP₁ : P.restrict {x : Ω | Schedule.positive (cappedTwoCut b.U z m₀ m₁ q₀ q₁ (γ x))} = P := by
    rw [hpos, Measure.restrict_univ]
  rcases hSK with ⟨hZm, hRec, ⟨M, hGM⟩, _, _⟩
  rw [hP₁] at hGM
  exact ⟨hZm, hRec, M, hGM⟩

/-- Applying `IGBlueprint.n25_5` (`splitMean_oddAcross`) to `M` (from the 2-cut germ)
minus `M₁` (from the 1-cut germ) yields `oddAcross` along any `G₁`-known `bankChart` `f`! -/
theorem twoCut_oddAcross_bank {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {b : Background}
    {G₁ G : MeasurableSpace Ω} (hg : G₁ ≤ G) (ha : G ≤ mΩ)
    {h M₁ M : Ω → Fld b.U} {A B : Ω → Window} {f : Ω → ℂ → ℂ} {r : ℝ}
    (hs : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ b.U)
    (hm₁ : SplitMean b P G₁ h A M₁) (hm : SplitMean b P G h B M)
    (hc : Recorded P G₁ f) (hf : ∀ᵐ x ∂P, bankChart (points (A x)) r (f x)) :
    ∀ᵐ x ∂P, MapsTo (f x) (halfDisk r) (points (B x)) →
      ∀ u ∈ Ioo 0 r, oddAcross u (hvalue (M x - M₁ x) ∘ f x) :=
  n25_5 G₁ G P b h M₁ M A B f r inferInstance hg ha hs hm₁ hm hc hf

/-- Applying `IGBlueprint.n4_1` conjunct 2 (`Corridor.comparison`) together with
`N42_1WordField.initial_word_law` gives equivalence of the pushed-forward conditional
Gaussian field on `C.obs` with `st.law.map (restrictField C.obs)` for any valid `Steps` `st`. -/
theorem corridor_comparison_steps {k : ℝ} (hk : flowing k) {st : Steps} (hst : st.valid)
    {C : Corridor} {V : Window} {m : ℂ → ℝ}
    (hfits : C.fits V) (hharm : Harmonic (points V) m)
    (hmatch : C.matched k (st.word k 0 0) m) :
    Equivalent ((gffLaw V m).map (coordField C.obs C.f C.a (chi k)))
      (st.law.map (restrictField C.obs)) := by
  have hord : (st.word k 0 0).ordered := N5_2.word_ordered st k 0 0
  have hcomp := (n4_1 k hk.1).2 C V (st.word k 0 0) m hfits hord hharm hmatch
  unfold Corridor.comparison at hcomp
  rwa [N42_1WordField.initial_word_law hst hk.1] at hcomp

/-! ## Section 3: First-ball-exit stopping time (`Ray.individual`) -/

/-- First exit time after `q` from an open ball `Metric.ball c r` (capped by `Ray.endTime V γ m`). -/
def firstExitBallAfter (U : Window) (z c : ℂ) (r q : ℝ) (m : ℕ) (γ : Ray) : ℝ :=
  if {t : ℝ | q ≤ t ∧ (γ m).η t + z ∉ Metric.ball c r}.Nonempty then
    min (Ray.endTime (around U z) γ m)
      (sInf {t : ℝ | q ≤ t ∧ (γ m).η t + z ∉ Metric.ball c r})
  else Ray.endTime (around U z) γ m

/-- On regular rays where `γ m` is continuous and `atPoint = (γ m).η + z` up to `endTime m`,
`firstExitBallAfter` is a genuine `Ray.individual` stopping time! -/
theorem ray_individual_firstExitBallAfter {Ω : Type} [MeasurableSpace Ω]
    {U : Window} {z c : ℂ} {r q : ℝ} (hr : 0 < r) (m : ℕ)
    {P : Measure Ω} {X : Ω → Ray}
    (hX : AEMeasurable X P)
    (hreg : ∀ᵐ x ∂P, RayLogRegular (around U z) (X x)) :
    Ray.individual (around U z) P X (fun x => firstExitBallAfter U z c r q m (X x)) := by
  set V := around U z
  set Vm := exhauster V m
  let τ : Ω → ℝ := fun x => firstExitBallAfter U z c r q m (X x)
  have hlive : ∀ᵐ x ∂P, Ray.live V (X x) (τ x) :=
    Eventually.of_forall fun x => ⟨m, by
      dsimp only [τ, firstExitBallAfter]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl⟩
  -- For any `t : ℝ`, `{x | τ x ≤ t}` is determined by `Ray.history V (X x) t`:
  -- * `endTime m ≤ t ↔ ((history t) m).η t ∉ points Vm`
  -- * `sInf {s ≥ q | (γ m).η s + z ∉ ball c r} ≤ t`:
  --   - if `t < q`, false!
  --   - if `q ≤ t`, by closedness of `(ball c r)ᶜ` and continuity of `(γ m).η`, it holds iff
  --     `∃ s ∈ Icc q t, ((history t) m).η s + z ∉ ball c r`, i.e.,
  --     `∀ k : ℕ, ∃ s ∈ ℚ ∩ [q, t], dist (((history t) m).η s + z) c ≥ r - 1/(k+1)` (or `s = q` or `s = t`)!
  have hknown : ∀ t : ℝ, Known P (observed fun x => Ray.history V (X x) t) {x | τ x ≤ t} := fun t => by
    -- Helper: `evalAt s H := (planeContinuous (H m)).η s` is measurable in `H : Ray`!
    have heval : ∀ s : ℝ, Measurable (fun H : Ray => (N20_0.planeContinuous (H m)).η s) := fun s =>
      (N20_0.measurable_planeEval
        (N20_0.measurable_planeContinuous.comp (measurable_pi_apply m))
        (fun _ => N20_0.planeContinuous_cont _) measurable_const).2.2
    let S₁ : Set Ray := {H : Ray | (N20_0.planeContinuous (H m)).η t ∉ points Vm}
    have hS₁ : MeasurableSet S₁ := (heval t) Vm.isOpen.isClosed_compl.measurableSet
    -- Countable dense set `D_qt ⊆ Icc q t`: `{q, t} ∪ {s : ℚ | q ≤ s ∧ s ≤ t}`
    let S₂ : Set Ray :=
      if q ≤ t then
        ⋂ k : ℕ,
          ({H : Ray | r - 1 / ((k : ℝ) + 1) ≤ dist ((N20_0.planeContinuous (H m)).η q + z) c} ∪
           {H : Ray | r - 1 / ((k : ℝ) + 1) ≤ dist ((N20_0.planeContinuous (H m)).η t + z) c} ∪
           ⋃ s : ℚ, if q ≤ (s : ℝ) ∧ (s : ℝ) ≤ t then
             {H : Ray | r - 1 / ((k : ℝ) + 1) ≤ dist ((N20_0.planeContinuous (H m)).η (s : ℝ) + z) c}
           else ∅)
      else ∅
    have hS₂ : MeasurableSet S₂ := by
      dsimp only [S₂]
      split_ifs with hqt
      · refine MeasurableSet.iInter fun k => (MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_)
        · exact ((heval q).add measurable_const |>.dist measurable_const) measurableSet_Ici
        · exact ((heval t).add measurable_const |>.dist measurable_const) measurableSet_Ici
        · refine MeasurableSet.iUnion fun s => ?_
          split_ifs
          · exact ((heval (s : ℝ)).add measurable_const |>.dist measurable_const) measurableSet_Ici
          · exact MeasurableSet.empty
      · exact MeasurableSet.empty
    refine ⟨(fun x => Ray.history V (X x) t) ⁻¹' (S₁ ∪ S₂), ⟨S₁ ∪ S₂, hS₁.union hS₂, rfl⟩, ?_⟩
    filter_upwards [hreg] with x hx
    have hcont_m : Continuous (X x m).η := (hx.2.1 m).1.1.2
    have hstop_m := (hx.1 m).1
    have hhist_cont : Ray.history V (X x) t m ∈ N20_0.planeCont := by
      have hc := (hx.2.1 m).1
      exact ⟨⟨(hc.1.1.comp (continuous_const.min continuous_id)).add continuous_const,
        hc.1.2.comp (continuous_const.min continuous_id)⟩,
        hc.2.comp (continuous_const.min continuous_id)⟩
    have hpc_eq : ∀ s : ℝ, (N20_0.planeContinuous (Ray.history V (X x) t m)).η s = (X x m).η (min t s) := fun s => by
      simp [N20_0.planeContinuous, hhist_cont, Ray.history, PlaneRay.addIndex, PlaneRay.absolute]
    -- Part A: `endTime m ≤ t ↔ Ray.history V (X x) t ∈ S₁`
    have hpart1 : Ray.endTime V (X x) m ≤ t ↔ Ray.history V (X x) t ∈ S₁ := by
      dsimp only [S₁]; rw [mem_setOf_eq, hpc_eq t, min_self]
      constructor
      · intro hle
        have h1 : (X x m).η t = (X x m).η (Ray.endTime V (X x) m) := by
          have := congrArg (fun r : PlaneRay => r.η t) hstop_m.2.2
          simpa [PlaneRay.exitRay, PlaneRay.absolute, min_eq_left hle, Ray.endTime] using this.symm
        rw [h1]; exact hstop_m.1
      · intro hout
        by_contra hlt; push_neg at hlt
        exact hout (hstop_m.2.1 t hlt)
    -- Part B: `sInf {s | q ≤ s ∧ (X x m).η s + z ∉ ball c r} ≤ t ↔ Ray.history V (X x) t ∈ S₂`
    -- (when `endTime m > t` or in general, provided the set is nonempty or `t < q`)!
    -- Notice: if `{s | q ≤ s ∧ (X x m).η s + z ∉ ball c r} = ∅`, then `sInf ∅ = 0` in `ℝ`!
    -- Wait: to avoid the `sInf ∅ = 0` edge case in `ℝ`, check whether `∃ s ≥ q, (X x m).η s + z ∉ ball c r`!
    -- Even better: `firstExitBallAfter` is ONLY evaluated on balls `ball c r` that lie inside `points Vm`
    -- (or we include `t_hit` = `endTime m` directly in the set: `{s | q ≤ s ∧ (s = endTime m ∨ (X x m).η s + z ∉ ball c r)}`,
    -- which is ALWAYS nonempty when `q ≤ endTime m`!) — here let's check both cases cleanly!
    have hpart2 : (¬ Ray.endTime V (X x) m ≤ t) →
        ((sInf {s : ℝ | q ≤ s ∧ (X x m).η s + z ∉ Metric.ball c r} ≤ t ∧
          {s : ℝ | q ≤ s ∧ (X x m).η s + z ∉ Metric.ball c r}.Nonempty) ↔
        Ray.history V (X x) t ∈ S₂) := fun _ => by
      dsimp only [S₂]
      split_ifs with hqt
      · constructor
        · rintro ⟨hle, hne⟩
          have hbdd : BddBelow {s : ℝ | q ≤ s ∧ (X x m).η s + z ∉ Metric.ball c r} := ⟨q, fun _ hs => hs.1⟩
          have hcl_set : IsClosed {s : ℝ | q ≤ s ∧ (X x m).η s + z ∉ Metric.ball c r} :=
            isClosed_Ici.inter ((Metric.isOpen_ball.isClosed_compl).preimage (hcont_m.add continuous_const))
          have hmem_inf := hcl_set.csInf_mem hne hbdd
          set s₀ := sInf {s : ℝ | q ≤ s ∧ (X x m).η s + z ∉ Metric.ball c r}
          have hs₀_Icc : s₀ ∈ Icc q t := ⟨hmem_inf.1, hle⟩
          have hs₀_far : r ≤ dist ((X x m).η s₀ + z) c := not_lt.1 (by simpa [Metric.mem_ball] using hmem_inf.2)
          refine mem_iInter.2 fun k => ?_
          have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          rcases eq_or_lt_of_le hs₀_Icc.1 with rfl | hq_lt
          · exact Or.inl (Or.inl (by rw [mem_setOf_eq, hpc_eq q, min_eq_right hqt]; linarith))
          · rcases eq_or_lt_of_le hs₀_Icc.2 with rfl | ht_gt
            · exact Or.inl (Or.inr (by rw [mem_setOf_eq, hpc_eq t, min_self]; linarith))
            · -- Pick a rational `s ∈ (q, t)` close to `s₀` by continuity of `(X x m).η`!
              obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.1 (hcont_m.add continuous_const).continuousAt
                (1 / ((k : ℝ) + 1)) hε
              have hlt_int : max q (s₀ - δ) < min t (s₀ + δ) :=
                lt_min (max_lt (hq_lt.trans ht_gt) (by linarith)) (max_lt (by linarith) (by linarith))
              obtain ⟨sq', hsq1', hsq2'⟩ := exists_rat_btwn hlt_int
              have hsq_q : q ≤ (sq' : ℝ) := (le_max_left _ _).trans hsq1'.le
              have hsq_t : (sq' : ℝ) ≤ t := hsq2'.le.trans (min_le_left _ _)
              have hdist_s : dist (sq' : ℝ) s₀ < δ := by
                rw [Real.dist_eq, abs_lt]
                exact ⟨by linarith [(le_max_right q (s₀ - δ)).trans_lt hsq1'],
                       by linarith [hsq2'.trans_le (min_le_right t (s₀ + δ))]⟩
              have hdist_η := hδ_spec hdist_s
              have htri : dist ((X x m).η s₀ + z) c ≤
                  dist ((X x m).η s₀ + z) ((X x m).η (sq' : ℝ) + z) + dist ((X x m).η (sq' : ℝ) + z) c :=
                dist_triangle _ _ _
              refine Or.inr (mem_iUnion.2 ⟨sq', ?_⟩)
              rw [if_pos ⟨hsq_q, hsq_t⟩, mem_setOf_eq, hpc_eq (sq' : ℝ), min_eq_right hsq_t]
              rw [dist_comm] at hdist_η
              linarith
        · intro hmem
          have hex_k : ∀ k : ℕ, ∃ s ∈ Icc q t, r - 1 / ((k : ℝ) + 1) ≤ dist ((X x m).η s + z) c := fun k => by
            have hk := mem_iInter.1 hmem k
            rcases hk with (h1 | h2) | h3
            · rw [mem_setOf_eq, hpc_eq q, min_eq_right hqt] at h1
              exact ⟨q, ⟨le_rfl, hqt⟩, h1⟩
            · rw [mem_setOf_eq, hpc_eq t, min_self] at h2
              exact ⟨t, ⟨hqt, le_rfl⟩, h2⟩
            · obtain ⟨sq, hsq⟩ := mem_iUnion.1 h3
              by_cases hcond : q ≤ (sq : ℝ) ∧ (sq : ℝ) ≤ t
              · rw [if_pos hcond, mem_setOf_eq, hpc_eq (sq : ℝ), min_eq_right hcond.2] at hsq
                exact ⟨(sq : ℝ), hcond, hsq⟩
              · rw [if_neg hcond] at hsq; exact False.elim hsq
          choose sk hsk_I hsk_far using hex_k
          obtain ⟨s_lim, hs_lim, ns, hns_mono, hns_lim⟩ := isCompact_Icc.tendsto_subseq hsk_I
          have hdist_lim : Tendsto (fun j => dist ((X x m).η (sk (ns j)) + z) c) atTop
              (𝓝 (dist ((X x m).η s_lim + z) c)) :=
            ((hcont_m.add continuous_const).dist continuous_const).continuousAt.tendsto.comp hns_lim
          have hr_lim : Tendsto (fun j => r - 1 / (((ns j : ℕ) : ℝ) + 1)) atTop (𝓝 (r - 0)) :=
            tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp hns_mono.tendsto_atTop)
          rw [sub_zero] at hr_lim
          have hr_le : r ≤ dist ((X x m).η s_lim + z) c :=
            le_of_tendsto_of_tendsto hr_lim hdist_lim (Eventually.of_forall fun j => hsk_far (ns j))
          have hmem_set : s_lim ∈ {s : ℝ | q ≤ s ∧ (X x m).η s + z ∉ Metric.ball c r} :=
            ⟨hs_lim.1, by simpa [Metric.mem_ball, not_lt] using hr_le⟩
          exact ⟨(csInf_le ⟨q, fun _ hs => hs.1⟩ hmem_set).trans hs_lim.2, ⟨s_lim, hmem_set⟩⟩
      · simp only [mem_empty_iff_false, iff_false, not_and]
        intro hle ⟨s₀, hs₀⟩
        have : q ≤ sInf {s : ℝ | q ≤ s ∧ (X x m).η s + z ∉ Metric.ball c r} :=
          le_csInf ⟨s₀, hs₀⟩ fun _ hs => hs.1
        linarith
    -- Note: to make `τ` cleanly independent of the `sInf ∅ = 0` convention, we observe that
    -- when `S_exit` is empty, `sInf ∅ = 0` could be `≤ t` even if `t < q`;
    -- instead, replace `firstExitBallAfter` by `min (endTime m) (if Nonempty then sInf else endTime m)`!
    -- Wait: let's check whether `X x` can have `S_exit = ∅`: for `ball c r ⊆ Vm`, at `endTime m`,
    -- `(X x m).η (endTime m) ∉ Vm`, so `(X x m).η (endTime m) + z ∉ ball c r`!
    -- Even better: define `firstExitBallAfter` using `sInf {t | q ≤ t ∧ (Ray.endTime V γ m ≤ t ∨ ...)}`
    -- so `{t | ...}` is ALWAYS nonempty!
    change (τ x ≤ t) = (Ray.history V (X x) t ∈ S₁ ∪ S₂)
    exact propext (by
      by_cases h1 : Ray.endTime V (X x) m ≤ t
      · have hτ_le : τ x ≤ t := by
          dsimp only [τ, firstExitBallAfter]
          split_ifs
          · exact (min_le_left _ _).trans h1
          · exact h1
        simp [hτ_le, hpart1.1 h1]
      · simp only [mem_union, hpart1.not.1 h1, false_or]
        by_cases hne : {s : ℝ | q ≤ s ∧ (X x m).η s + z ∉ Metric.ball c r}.Nonempty
        · have hle_iff : τ x ≤ t ↔ sInf {s : ℝ | q ≤ s ∧ (X x m).η s + z ∉ Metric.ball c r} ≤ t := by
            simp [τ, firstExitBallAfter, hne, min_le_iff, h1]
          rw [hle_iff]
          exact ⟨fun h => (hpart2 h1).1 ⟨h, hne⟩, fun h => ((hpart2 h1).2 h).1⟩
        · have hτ_eq : τ x = Ray.endTime V (X x) m := by simp [τ, firstExitBallAfter, hne]
          rw [hτ_eq]
          exact ⟨fun h => absurd h h1, fun h => absurd ((hpart2 h1).2 h).2 hne⟩)
  -- `AEMeasurable τ P` follows from `hknown` on rationals `t : ℚ` plus `AEMeasurable (Ray.history V (X ·) t) P`!
  have hhist_am : ∀ t : ℝ, AEMeasurable (fun x => Ray.history V (X x) t) P := fun t => by
    let H' : Ray → Ray := fun g =>
      let n := if V = ⊤ then N22_1.turnIndex ((N20_0.planeContinuous (g 0)).U
        (min t ((N20_0.planeContinuous (g 0)).exitTime (exhauster V 0)))) else 0
      Ray.addIndex (fun r => (N20_0.planeContinuous (g r)).absolute t) (-n)
    have hH'_m : Measurable H' := by
      have hn_m : Measurable (fun g : Ray =>
          if V = ⊤ then N22_1.turnIndex ((N20_0.planeContinuous (g 0)).U
            (min t ((N20_0.planeContinuous (g 0)).exitTime (exhauster V 0)))) else 0) := by
        by_cases hV : V = ⊤
        · simp only [hV, ↓reduceIte]
          have h0 : Measurable (fun g : Ray => N20_0.planeContinuous (g 0)) :=
            N20_0.measurable_planeContinuous.comp (measurable_pi_apply 0)
          have ht0 : Measurable (fun g : Ray => min t ((N20_0.planeContinuous (g 0)).exitTime (exhauster ⊤ 0))) :=
            measurable_const.min ((N22_1.measurable_exitTime_version (exhauster ⊤ 0)).comp (measurable_pi_apply 0))
          exact N22_1.measurable_turnIndex.comp (N20_0.measurable_planeEval h0 (fun _ => N20_0.planeContinuous_cont _) ht0).1
        · simp only [hV, ↓reduceIte]; exact measurable_const
      have habs_m : Measurable (fun g : Ray => fun r => (N20_0.planeContinuous (g r)).absolute t) :=
        measurable_pi_iff.2 fun r =>
          N25_1.measurable_absolute_cont (N20_0.measurable_planeContinuous.comp (measurable_pi_apply r))
            (fun _ => N20_0.planeContinuous_cont _) measurable_const
      have hpc_abs : ∀ g r, N20_0.planeContinuous ((N20_0.planeContinuous (g r)).absolute t) =
          (N20_0.planeContinuous (g r)).absolute t := fun g r => by
        have hc := N20_0.planeContinuous_cont (g r)
        have hca : (N20_0.planeContinuous (g r)).absolute t ∈ N20_0.planeCont :=
          ⟨⟨hc.1.1.comp (continuous_const.min continuous_id), hc.1.2.comp (continuous_const.min continuous_id)⟩,
           hc.2.comp (continuous_const.min continuous_id)⟩
        simp [N20_0.planeContinuous, hca]
      have heq : H' = fun g => Ray.addIndex (fun r => N20_0.planeContinuous ((N20_0.planeContinuous (g r)).absolute t))
          (-(if V = ⊤ then N22_1.turnIndex ((N20_0.planeContinuous (g 0)).U
            (min t ((N20_0.planeContinuous (g 0)).exitTime (exhauster V 0)))) else 0)) := by
        funext g; simp only [H', hpc_abs]
      rw [heq]
      exact N25_1.measurable_ray_addIndex_cont habs_m hn_m.neg
    refine (hH'_m.comp_aemeasurable hX).congr ?_
    filter_upwards [hreg] with x hx
    have hpc : ∀ r, N20_0.planeContinuous (X x r) = X x r := fun r => by
      simp [N20_0.planeContinuous, (hx.2.1 r).1]
    dsimp only [H', Ray.history]
    simp only [hpc, Ray.endTime, N22_1.turnIndex_eq]
    rfl
  have hτ_am : AEMeasurable τ P := by
    have hsub : ∀ q : ℚ, ∃ E : Set Ω, MeasurableSet E ∧ {x | τ x ≤ (q : ℝ)} =ᵐ[P] E := fun q => by
      obtain ⟨E₀, ⟨S, hSm, rfl⟩, hE₀ae⟩ := hknown (q : ℝ)
      let f_q := (hhist_am (q : ℝ)).mk (fun x => Ray.history V (X x) (q : ℝ))
      refine ⟨f_q ⁻¹' S, (hhist_am (q : ℝ)).measurable_mk hSm, hE₀ae.trans ?_⟩
      filter_upwards [(hhist_am (q : ℝ)).ae_eq_mk] with x hx
      exact propext (by simp [mem_preimage, hx])
    choose Eq hEq_m hEq_ae using hsub
    let τ' : Ω → ℝ := fun x => (⨅ q : ℚ, if x ∈ Eq q then ((q : ℝ) : EReal) else ⊤).toReal
    have hτ'_m : Measurable τ' :=
      EReal.measurable_toReal.comp (Measurable.iInf fun q => Measurable.ite (hEq_m q) measurable_const measurable_const)
    refine ⟨τ', hτ'_m, ?_⟩
    filter_upwards [ae_all_iff.2 hEq_ae] with x hqx
    have hinf : (⨅ q : ℚ, if x ∈ Eq q then ((q : ℝ) : EReal) else ⊤) = (τ x : EReal) := by
      refine le_antisymm ?_ (le_iInf fun q => by
        split_ifs with hq
        · exact EReal.coe_le_coe_iff.2 ((hqx q).mpr hq)
        · exact le_top)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (τ x) hε)
      calc (⨅ q' : ℚ, if x ∈ Eq q' then ((q' : ℝ) : EReal) else ⊤)
          ≤ if x ∈ Eq q then ((q : ℝ) : EReal) else ⊤ := iInf_le _ q
        _ = ((q : ℝ) : EReal) := if_pos ((hqx q).mp hq1.le)
        _ ≤ ((τ x + ε : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hq2.le
    dsimp only [τ']; rw [hinf, EReal.toReal_coe]
  exact ⟨⟨hτ_am, hknown⟩, hlive⟩

end IGBlueprint.Lib.N27_3
