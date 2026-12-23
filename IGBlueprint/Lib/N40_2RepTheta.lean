import IGBlueprint.Lib.N40_2RepGood
import IGBlueprint.Lib.N40_2RepChart
import IGBlueprint.Lib.N30_4FinSMeB
import IGBlueprint.Lib.N22_1FinRs
import IGBlueprint.Lib.N21_2FinRec

/-!
# Node 40.2, repaired form: a test function of the plane in the disk

A function `f` in the plane is read in the chart of the disk after the state `y`. `exists_chartR`: the chart is a jointly
measurable function of the state and the point. `lifted_mem`: if the support of `f` does not meet the trace, the function in
the disk is smooth with compact support.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N20_0 (exteriorTipM exteriorTipM_of_prefix measurable_exteriorTipM)
open IGBlueprint.Lib.N21_3 (puncDisc GoodRay)

variable {S : List (ℝ × ℤ)} {j : ℕ} {y : St} {e : PlaneRay} {d : Radial}

/-! ### A jointly measurable version -/

theorem joint_version {Ω X : Type} [MeasurableSpace Ω] [MetricSpace X] [SeparableSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {β : Type} [NormedAddCommGroup β] [CompleteSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] {u : Ω → X → β} (hu : ∀ x, Measurable fun ω => u ω x) :
    ∃ v : Ω × X → β, Measurable v ∧ ∀ ω x, ContinuousAt (u ω) x → v (ω, x) = u ω x := by
  let g (n : ℕ) (z : Ω × X) : β := u z.1 (SimpleFunc.nearestPt (denseSeq X) n z.2)
  have hg (n : ℕ) : Measurable (g n) := by
    have h1 : Measurable fun z : Ω × ℕ => u z.1 (denseSeq X z.2) :=
      measurable_from_prod_countable_left fun k => hu (denseSeq X k)
    have h2 : Measurable fun z : Ω × X => (z.1, SimpleFunc.nearestPtInd (denseSeq X) n z.2) :=
      measurable_fst.prodMk ((SimpleFunc.measurable _).comp measurable_snd)
    exact h1.comp h2
  refine ⟨fun z => limUnder atTop fun n => g n z,
    (StronglyMeasurable.limUnder fun n => (hg n).stronglyMeasurable).measurable, fun ω x hx => ?_⟩
  have h1 : Tendsto (fun n => SimpleFunc.nearestPt (denseSeq X) n x) atTop (𝓝 x) :=
    SimpleFunc.tendsto_nearestPt ((denseRange_denseSeq X) x)
  exact (hx.tendsto.comp h1).limUnder_eq

/-! ### The chart after a state -/

theorem goodRay_of_gen (h : e.generated) : GoodRay e := ⟨(N20_0.continuous_of_generated h).2, (h 0).1⟩

theorem goodRay_absolute (h : GoodRay e) (s : ℝ) : GoodRay (e.absolute s) := by
  refine ⟨h.1.comp (continuous_const.min continuous_id), h.2.congr' ?_⟩
  filter_upwards [Iic_mem_atBot s] with t ht
  show e.η t = e.η (min s t)
  rw [min_eq_right ht]

theorem Held.contU (h : Held S j y e) : Continuous y.1 := by
  rw [show y.1 = fun t => e.U (min t y.2.2.1) from funext h.U]
  exact (N20_0.continuous_of_generated h.gen).1.comp (continuous_id.min continuous_const)

/-- **The chart is a measurable function of the state.** -/
theorem exists_chartR : ∃ ψ : St × ℂ → ℂ, Measurable ψ ∧ ∀ (S : List (ℝ × ℤ)) (j : ℕ) (y : St) (e : PlaneRay),
    Held S j y e → ∀ w ∈ (puncDisc : Set ℂ), ψ (y, w) = localCoord (e.inv y.2.2.1) w := by
  obtain ⟨F, _, hF, -, hr⟩ := N30_4FinSMe.exists_reading (default : Seed)
  obtain ⟨v, hv, hv'⟩ := joint_version (Ω := ℝ → ℝ) (X := ℝ) (u := fun U t => U t) fun t => measurable_pi_apply t
  let W : St → ℝ → ℝ := fun y u => fracTurn (v (y.1, y.2.2.1)) + (v (y.1, u + y.2.2.1) - v (y.1, y.2.2.1))
  have hW : Measurable W := by
    refine Measurable.of_eval fun u => ?_
    have h1 : Measurable fun y : St => v (y.1, y.2.2.1) := hv.comp (measurable_fst.prodMk measurable_snd.snd.fst)
    have h2 : Measurable fun y : St => v (y.1, u + y.2.2.1) :=
      hv.comp (measurable_fst.prodMk (measurable_snd.snd.fst.const_add u))
    exact (N21_2Fin.measurable_fracTurn.comp h1).add (h2.sub h1)
  let ζ : St → ℝ → ℂ := fun y u => exteriorTipM (W y) (min u 0)
  have hζ : Measurable ζ := Measurable.of_eval fun u => (measurable_exteriorTipM _).comp hW
  obtain ⟨ψ, hψ, hψ'⟩ := joint_version (Ω := St) (X := ℂ) (u := fun y w => Real.exp y.2.2.1 * F (ζ y) w) fun w =>
    (Complex.measurable_ofReal.comp (Real.measurable_exp.comp measurable_snd.snd.fst)).mul
      (((measurable_pi_apply w).comp hF).comp hζ)
  refine ⟨ψ, hψ, fun S j y e h w hw => ?_⟩
  set s := y.2.2.1
  have hsp := N22_1Fin.SamePast.absolute e s
  have hWy : ∀ u ≤ (0:ℝ), W y u = (e.viewedAt s).U u := fun u hu => by
    show fracTurn (v (y.1, s)) + (v (y.1, u + s) - v (y.1, s)) = fracTurn (e.U s) + (e.U (u + s) - e.U s)
    rw [hv' _ _ h.contU.continuousAt, hv' _ _ h.contU.continuousAt, h.U, h.U, min_self, min_eq_left (by linarith)]
  have hWc : Continuous (W y) := by
    have : W y = fun u => fracTurn (y.1 s) + (y.1 (u + s) - y.1 s) := by
      funext u
      show fracTurn (v (y.1, s)) + (v (y.1, u + s) - v (y.1, s)) = _
      rw [hv' _ _ h.contU.continuousAt, hv' _ _ h.contU.continuousAt]
    rw [this]
    exact continuous_const.add ((h.contU.comp (continuous_id.add continuous_const)).sub continuous_const)
  have hζy : ζ y = ((e.absolute s).viewedAt s).η := by
    funext u
    show exteriorTipM (W y) (min u 0) = Real.exp (-s) * e.η (min s (u + s))
    rw [exteriorTipM_of_prefix (N20_0.generated_viewedAt h.gen s) hWc fun r hr => congrArg cis (hWy r (hr.trans (min_le_right _ _)))]
    show Real.exp (-s) * e.η (min u 0 + s) = _
    rw [min_comm s, ← min_add_add_right, zero_add]
  have key : ∀ w ∈ (puncDisc : Set ℂ), Real.exp s * F (ζ y) w = localCoord (e.inv s) w := fun w hw => by
    have h1 := (hr (e.absolute s) s (goodRay_absolute (goodRay_of_gen h.gen) s) (by
      rw [← hsp.trace le_rfl, ← hsp.inv le_rfl]; exact N21_2Fin.rd h.gen s) w hw).1
    rw [← hsp.inv le_rfl] at h1
    rw [hζy, h1]
  rw [hψ' _ _ ?_, key w hw]
  have hc : ContinuousAt (localCoord (e.inv s)) w := by
    have := (N21_2Fin.chart_conf h.gen s).1.continuousOn
    rw [PlaneTurn.points_punctured] at this
    exact this.continuousAt (puncDisc.isOpen.mem_nhds hw)
  exact hc.congr (eventuallyEq_of_mem (puncDisc.isOpen.mem_nhds hw) fun w hw => (key w hw).symm)

/-! ### The function in the disk -/

open Classical in
/-- The function `f` in the chart of the ray `e` at the time `s`. -/
def lft (e : PlaneRay) (s : ℝ) (f : ℂ → ℝ) (w : ℂ) : ℝ :=
  if w ∈ (puncDisc : Set ℂ) then f (localCoord (e.inv s) w) else 0

theorem lft_eq {s : ℝ} {f : ℂ → ℝ} {w : ℂ} (h : w ∈ (puncDisc : Set ℂ)) : lft e s f w = f (localCoord (e.inv s) w) :=
  ite_eq_left h

theorem isClosed_tr (h : e.generated) (s : ℝ) : IsClosed (e.trace s) :=
  N21_3.isClosed_trace e s (h 0).1 (N20_0.continuous_of_generated h).2.continuousOn

/-- The part of the support in the exterior is compact. -/
theorem compact_ext (h : e.generated) {s : ℝ} {K : Set ℂ} (hK : IsCompact K) (hd : Disjoint K (e.trace s)) :
    IsCompact (K ∩ e.exterior s) := by
  refine hK.of_isClosed_subset ?_ inter_subset_left
  refine isClosed_of_closure_subset fun z hz => ?_
  have hzK : z ∈ K := hK.isClosed.closure_subset_iff.2 inter_subset_left hz
  refine ⟨hzK, ?_⟩
  have hO : IsOpen (e.trace s)ᶜ := (isClosed_tr h s).isOpen_compl
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO z (hd.notMem_of_mem_left hzK)
  obtain ⟨x, hx, hxz⟩ := Metric.mem_closure_iff.1 hz ε hε
  exact N21_2Fin.exterior_connect (convex_ball z ε).isPreconnected (disjoint_left.2 fun x hx => hb hx)
    (z := x) (mem_ball'.2 hxz) hx.2 (mem_ball_self hε)

theorem lft_support (h : e.generated) {s : ℝ} {f : ℂ → ℝ} {w : ℂ} (hw : lft e s f w ≠ 0) :
    w ∈ e.jCoord s '' (tsupport f ∩ e.exterior s) := by
  have hw' : w ∈ (puncDisc : Set ℂ) := by
    by_contra hn; exact hw (ite_eq_right hn)
  rw [lft_eq hw'] at hw
  refine ⟨localCoord (e.inv s) w, ⟨subset_tsupport _ hw, ?_⟩, N21_3.jCoord_chart (N21_2Fin.rd h s) hw'⟩
  rw [← N21_3.exterior_eq (N21_2Fin.rd h s)]
  exact ⟨w, hw', rfl⟩

theorem compact_lft (h : e.generated) {s : ℝ} {f : ℂ → ℝ} (hf : HasCompactSupport f)
    (hd : Disjoint (tsupport f) (e.trace s)) : IsCompact (e.jCoord s '' (tsupport f ∩ e.exterior s)) ∧
      e.jCoord s '' (tsupport f ∩ e.exterior s) ⊆ (puncDisc : Set ℂ) := by
  have hr := N21_2Fin.rd h s
  refine ⟨(compact_ext h hf hd).image_of_continuousOn
    ((N21_3.differentiableOn_jCoord hr).continuousOn.mono inter_subset_right), ?_⟩
  rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
  rw [← N21_3.exterior_eq hr] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [N21_3.jCoord_chart hr hw]; exact hw

theorem tsupport_lft (h : e.generated) {s : ℝ} {f : ℂ → ℝ} (hf : HasCompactSupport f)
    (hd : Disjoint (tsupport f) (e.trace s)) : tsupport (lft e s f) ⊆ e.jCoord s '' (tsupport f ∩ e.exterior s) :=
  closure_minimal (fun _ hw => lft_support h hw) (compact_lft h hf hd).1.isClosed

/-- A point of the support comes from a point of the support in the plane. -/
theorem chart_mem (h : e.generated) {s : ℝ} {f : ℂ → ℝ} (hf : HasCompactSupport f)
    (hd : Disjoint (tsupport f) (e.trace s)) {w : ℂ} (hw : w ∈ tsupport (lft e s f)) :
    localCoord (e.inv s) w ∈ tsupport f := by
  obtain ⟨z, hz, rfl⟩ := tsupport_lft h hf hd hw
  have := N21_3.chart_jCoord (N21_2Fin.rd h s) hz.2
  show N21_3.chart (e.inv s) (e.jCoord s z) ∈ _
  rw [this]; exact hz.1

theorem lifted_mem (h : e.generated) {s : ℝ} {f : ℂ → ℝ} (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hf : HasCompactSupport f) (hd : Disjoint (tsupport f) (e.trace s)) : lft e s f ∈ zsSub (dWin : Set ℂ) := by
  obtain ⟨hc, hK⟩ := compact_lft h hf hd
  have ht := tsupport_lft h hf hd
  refine ⟨contDiff_iff_contDiffAt.2 fun w => ?_, hc.of_isClosed_subset (isClosed_tsupport _) ht, fun w hw => ?_⟩
  · by_cases hw : w ∈ (puncDisc : Set ℂ)
    · have h1 : DifferentiableOn ℂ (localCoord (e.inv s)) (puncDisc : Set ℂ) := by
        rw [← PlaneTurn.points_punctured]; exact (N21_2Fin.chart_conf h s).1
      have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (localCoord (e.inv s)) w :=
        ((h1.contDiffOn puncDisc.isOpen).contDiffAt (puncDisc.isOpen.mem_nhds hw)).restrict_scalars ℝ
      refine (hs.contDiffAt.comp w h2).congr_of_eventuallyEq ?_
      exact eventuallyEq_of_mem (puncDisc.isOpen.mem_nhds hw) fun x hx => lft_eq hx
    · have h1 : w ∉ tsupport (lft e s f) := fun h => hw (hK (ht h))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 h1)
  · show w ∈ points dWin
    rw [N21_1Pair.points_diskWin]
    exact (hK (ht hw)).1

end IGBlueprint.Lib.N40_2Rep
