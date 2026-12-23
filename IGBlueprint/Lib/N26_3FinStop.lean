import IGBlueprint.Lib.N26_1FinRecover
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N30_2Trace

/-!
# Node 26.3: exit times are stops of the observed past

* `exit_le_iff`: the exit before `t` is read from the path at countably many times.
* `recordStop_exit`: the exit time is a stop of the past; `geometricExit_exit`: also of the
  unmarked past.
* `measurable_mapCurve`, `translate_cancel`: images of traces under translations.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N26_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin

variable {U V : Window}

theorem compact_trace {e : PlaneRay} (h : e ∈ Starts) (t : ℝ) : IsCompact (e.trace t) := by
  have h1 := N21_3.isCompact_closure_trace (N21_3.goodRay_of_goodCond h.2) t
  rwa [(N21_3.isClosed_trace e t (Starts.tendsto h) h.1.2.1.continuousOn).closure_eq] at h1

/-- the distance from the path to the complement of a window -/
def gap (V : Window) (z : ℂ) : ℝ := infDist z (points V)ᶜ

theorem continuous_gap (V : Window) : Continuous (gap V) := continuous_infDist_pt _

/-- **The exit is read at rational times.** -/
theorem exit_le_iff {e : PlaneRay} (h0 : (0 : ℂ) ∈ points V) (hs : e ∈ Starts) (hl : Leaves V e)
    (t : ℝ) : e.exitTime V ≤ t ↔
      ∀ n : ℕ, ∃ q : ℚ, gap V (e.η (min (q : ℝ) t)) < 1 / ((n : ℝ) + 1) := by
  have hVc : IsClosed (points V)ᶜ := V.isOpen.isClosed_compl
  have hne : ((points V)ᶜ).Nonempty := ⟨_, hl.1⟩
  have hc : Continuous fun s : ℝ => gap V (e.η (min s t)) :=
    (continuous_gap V).comp (hs.1.2.1.comp (continuous_id.min continuous_const))
  constructor
  · intro h n
    have ho : IsOpen {s : ℝ | gap V (e.η (min s t)) < 1 / ((n : ℝ) + 1)} :=
      isOpen_lt hc continuous_const
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨e.exitTime V, by
      show gap V (e.η (min _ t)) < _
      rw [min_eq_left h, gap, infDist_zero_of_mem (show e.η (e.exitTime V) ∈ (points V)ᶜ from hl.1)]
      positivity⟩
    exact ⟨q, hq⟩
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hsub : e.trace t ⊆ points V := by
      rintro z (rfl | ⟨s, hs, rfl⟩)
      · exact h0
      · exact hl.2 s (lt_of_le_of_lt hs hlt)
    obtain ⟨z, hz, hmin⟩ := (compact_trace hs t).exists_isMinOn ⟨0, mem_insert _ _⟩
      (continuous_gap V).continuousOn
    have hpos : 0 < gap V z :=
      (hVc.notMem_iff_infDist_pos hne).1 fun h => h (hsub hz)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    obtain ⟨q, hq⟩ := h n
    have h1 : gap V z ≤ gap V (e.η (min (q : ℝ) t)) :=
      hmin (mem_insert_of_mem _ ⟨_, mem_Iic.2 (min_le_right _ _), rfl⟩)
    linarith

/-- A stop from countably many readings. -/
theorem stop_of_read {H : Type} [MeasurableSpace H] {P : Measure PlaneRay}
    (h0 : (0 : ℂ) ∈ points V) (hP : ∀ᵐ e ∂P, e ∈ Starts ∧ Leaves V e)
    (past : PlaneRay → ℝ → ℝ → H) {rd : H → ℂ} (hrd : Measurable rd)
    (h : ∀ e t s, rd (past e t s) = e.η (min s t)) : RecordStop P past fun e => e.exitTime V := by
  refine ⟨aemeasurable_exitTime (hP.mono fun e he => he.1.1) V, fun t => ?_⟩
  refine known_iff.2 ⟨{f | ∀ n : ℕ, ∃ q : ℚ, gap V (rd (f q)) < 1 / ((n : ℝ) + 1)}, ?_, ?_⟩
  · rw [show {f : ℝ → H | ∀ n : ℕ, ∃ q : ℚ, gap V (rd (f q)) < 1 / ((n : ℝ) + 1)} =
      ⋂ n : ℕ, ⋃ q : ℚ, {f | gap V (rd (f q)) < 1 / ((n : ℝ) + 1)} by ext f; simp]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => measurableSet_lt
      ((continuous_gap V).measurable.comp (hrd.comp (measurable_pi_apply _))) measurable_const
  · filter_upwards [hP] with e he
    show e.exitTime V ≤ t ↔ ∀ n : ℕ, ∃ q : ℚ, gap V (rd (past e t q)) < 1 / ((n : ℝ) + 1)
    simp only [h]
    exact exit_le_iff h0 he.1 he.2 t

theorem recordStop_exit {P : Measure PlaneRay} (h0 : (0 : ℂ) ∈ points V)
    (hP : ∀ᵐ e ∂P, e ∈ Starts ∧ Leaves V e) :
    RecordStop P PlaneRay.past fun e => e.exitTime V :=
  stop_of_read h0 hP (fun e t s => e.past t s) (rd := fun x => x.2.2)
    (measurable_snd.comp measurable_snd) fun _ _ _ => rfl

theorem starts_of_adm {p : Seed} {e : PlaneRay} (h : Adm p V e) : e ∈ Starts :=
  starts_of h.good h.tendsto

theorem geometricExit_exit {p : Seed} {m : ℂ → ℝ} {J : Measure (ExitPair U)}
    (hV : exitWindow V U) (hJ : ExitPrescription p m V J) :
    GeometricExit V J fun e => e.exitTime V := by
  have hprob := hJ.1.1
  refine ⟨stop_of_read hV.1 ?_ (fun e t s => e.unmarked t s) (rd := fun x => x.2)
    measurable_snd fun _ _ _ => rfl, ae_of_all _ fun _ => le_rfl⟩
  exact ae_map_fst (ae_good hJ) ((ae_adm hJ).mono fun x hx => ⟨starts_of_adm hx, hx.leaves⟩)

theorem measurable_mapCurve {g : SphereMap} (hg : Continuous g) :
    Measurable fun c : Curve => c.map g := (N17_2Chart.continuous_mapCurve hg).measurable

theorem translate_cancel (z : ℂ) (c : Curve) : (c.map (translate z)).map (translate (-z)) = c := by
  rw [N61_1.map_comp_curve (N30_2Trace.continuous_translate _) (N30_2Trace.continuous_translate _)]
  have e : translate (-z) ∘ translate z = id := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe w => show pt (w + z + -z) = pt w; rw [add_neg_cancel_right]
  rw [e]
  have h := N7_1L.map_translate_zero c
  have e2 : translate (-((0 : ℝ) : ℂ)) = id := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe w => show pt (w + -((0 : ℝ) : ℂ)) = pt w; simp
  rwa [e2] at h

end IGBlueprint.Lib.N26_3Fin
