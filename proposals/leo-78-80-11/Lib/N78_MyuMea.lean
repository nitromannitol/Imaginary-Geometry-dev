import IGBlueprint.Lib.N78_MyuLin
import IGBlueprint.Lib.N78_MpkAsm
import IGBlueprint.Lib.N78_MomRst
import IGBlueprint.Lib.N62_2FinEnd
import IGBlueprint.Lib.N78_MofCrv
import IGBlueprint.Lib.N78_MofTop
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.DefectA06Cut

/-!
# Node 78.1, `ObsStepJ`: the two observed lines are measurable in the three lines

`ae_ln`: almost every seed line has the properties `Ln`. `limit_aem`: the curve of a seed line is a.e. measurable in its ray. `clip`: a curve which leaves the closed half plane is replaced by a
constant. `movF`, `helF`: the moving and the held observed line as functions of the three lines; `movF_aem`, `helF_aem`: they are a.e. measurable for the law of the three lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N78_Myu
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf
open IGBlueprint.Lib.N78_Mxy (look)

attribute [-instance] IGBlueprint.curveTopology

variable {q θ : ℝ} {w : Word} {z : ℂ}

theorem ae_ln (hq : flowing q) (hz : z ∈ H) : ∀ᵐ h ∂w.field q, Ln z (seedCurve q w z θ h) := by
  have hv := N7_1H.stepsOf_valid q w
  have h1 := N62_2Fin.ae_wlk (θ := θ) hq hv hz
  have h2 := N64_3Fin.ae_good (θ := θ) hq hv hz
  rw [N43_2Fin.law_stepsOf] at h1 h2
  rw [N78_Mpk.seedCurve_eq hz]
  filter_upwards [h1, h2] with h ⟨y, a⟩ b
  exact ⟨hz, a.start, a.open_sub, N64_3Fin.stem_closed hz b⟩

theorem line_ray (hz : z ∈ H) : seedLine q w z θ = halfRay q θ (N7_1H.stepsOf q w) z := by
  unfold seedLine halfRay
  exact congrArg Classical.epsilon (funext fun F => propext (N78_Mpk.seedLine_iff hz F))

theorem limit_aem (hq : flowing q) (hz : z ∈ H) : AEMeasurable (Ray.limitPath hWin z) ((w.field q).map (seedLine q w z θ)) := by
  have h := N78_Mpk.aem_limit (θ := θ) hq (N7_1H.stepsOf_valid q w) hz
  rwa [N43_2Fin.law_stepsOf, ← line_ray hz] at h

/-- The curve, if it is in the closed half plane. -/
def clip (c : Curve) : Curve := if c.trace ⊆ closure half then c else Curve.const pole

theorem clip_meas : Measurable clip :=
  Measurable.ite (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet measurable_id measurable_const

theorem clip_eq {c : Curve} (h : c.trace ⊆ closure half) : clip c = c := ite_eq_left h

theorem clip_in (c : Curve) : (clip c).trace ⊆ closure half := by
  unfold clip
  split_ifs with h
  · exact h
  · rw [DefectA06.trace_const]
    exact singleton_subset_iff.2 N4_5.pole_mem_closure_half

/-- The observed moving line, from the three lines. -/
def movF (z : ℂ) (l : Lens) (T : Curve) (k : Three) : Curve := ((clip ((Ray.limitPath hWin z k.1).join k.2.1)).map (look l)).join T

/-- The observed held line, from the three lines. -/
def helF (z : ℂ) (l : Lens) (F : Curve) (k : Three) : Curve :=
  let c := (clip (Ray.limitPath hWin z k.2.2)).map (atInfinity l.project)
  c.join (F.part (F.firstTime {c.finish}) 1)

variable {μ : Measure Three}

/-- A curve which depends on `k`, clipped and moved by `look`. -/
theorem look_aem {l : Lens} (hl : ContinuousOn (look l) (closure half)) {c : Three → Curve} (h : AEMeasurable c μ) :
    AEMeasurable (fun k => (clip (c k)).map (look l)) μ := by
  have h3 : AEMeasurable (fun k => clip (c k)) μ := clip_meas.comp_aemeasurable h
  have h4 : AEMeasurable (fun c : Curve => c.map (look l)) (μ.map fun k => clip (c k)) := by
    refine N17_2Chart.aemeasurable_map shut_compact hl ?_
    exact (ae_map_iff h3 (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 (ae_of_all _ fun k => clip_in _)
  exact AEMeasurable.comp_aemeasurable (g := fun c : Curve => c.map (look l)) (f := fun k => clip (c k)) h4 h3

theorem join_aem {c d : Three → Curve} (h : AEMeasurable c μ) (h' : AEMeasurable d μ) : AEMeasurable (fun k => (c k).join (d k)) μ :=
  Measurable.comp_aemeasurable (g := fun p : Curve × Curve => p.1.join p.2) (f := fun k => (c k, d k)) CurveMeas.measurable_join (h.prodMk h')

theorem movF_aem {l : Lens} (hl : ContinuousOn (look l) (closure half)) {T : Curve} (h : AEMeasurable (Ray.limitPath hWin z) (μ.map Prod.fst)) :
    AEMeasurable (movF z l T) μ := by
  have h1 : AEMeasurable (fun k : Three => Ray.limitPath hWin z k.1) μ :=
    AEMeasurable.comp_measurable (g := Ray.limitPath hWin z) (f := fun k : Three => k.1) h measurable_fst
  have h0 : AEMeasurable (fun k : Three => k.2.1) μ := measurable_snd.fst.aemeasurable
  have h2 := look_aem hl (join_aem h1 h0)
  exact join_aem h2 aemeasurable_const

/-- A curve, and then the path `F` from its end on. -/
theorem tail_meas (F : Curve) : Measurable fun c : Curve => c.join (F.part (F.firstTime {c.finish}) 1) := by
  have h0 : Measurable fun c : Curve => (F, c.finish) := measurable_const.prodMk N17_2Ends.continuous_finish.measurable
  have h1 : Measurable fun c : Curve => F.firstTime {c.finish} :=
    Measurable.comp (g := fun z : Curve × Sph => z.1.firstTime {z.2}) (f := fun c : Curve => (F, c.finish)) N14_1.measurable_firstTime_point h0
  have h2 : Measurable fun c : Curve => (F, F.firstTime {c.finish}, (1 : ℝ)) := measurable_const.prodMk (h1.prodMk measurable_const)
  have h3 : Measurable fun c : Curve => F.part (F.firstTime {c.finish}) 1 :=
    Measurable.comp (g := fun x : Curve × ℝ × ℝ => x.1.part x.2.1 x.2.2) (f := fun c : Curve => (F, F.firstTime {c.finish}, (1 : ℝ))) CurveMeas.measurable_part h2
  exact Measurable.comp (g := fun p : Curve × Curve => p.1.join p.2) (f := fun c : Curve => (c, F.part (F.firstTime {c.finish}) 1))
    CurveMeas.measurable_join (measurable_id.prodMk h3)

theorem helF_aem [IsFiniteMeasure μ] {l : Lens} (hl : ContinuousOn l.chart (closure half)) {F : Curve} (h : AEMeasurable (Ray.limitPath hWin z) (μ.map fun k : Three => k.2.2)) :
    AEMeasurable (helF z l F) μ := by
  have h1 : AEMeasurable (fun k : Three => Ray.limitPath hWin z k.2.2) μ :=
    AEMeasurable.comp_measurable (g := Ray.limitPath hWin z) (f := fun k : Three => k.2.2) h measurable_snd.snd
  have h3 : AEMeasurable (fun k : Three => clip (Ray.limitPath hWin z k.2.2)) μ := clip_meas.comp_aemeasurable h1
  have h4 := N78_Mof.aem_map hl h3 (ae_of_all _ fun k => clip_in _)
  exact Measurable.comp_aemeasurable (g := fun c : Curve => c.join (F.part (F.firstTime {c.finish}) 1))
    (f := fun k : Three => (clip (Ray.limitPath hWin z k.2.2)).map (atInfinity l.project)) (tail_meas F) h4

/-- The curves of the rays are a.e. measurable for the law of the three lines. -/
theorem three_aem {p : PairParameters} (hp : p.good) (j σ : Bool) {zm zh : ℂ} (hm : zm ∈ H) (hh : zh ∈ H) {Cn : HField → Curve}
    (hK : AEMeasurable (three p j σ zm zh Cn) ((movingWord p j).field p.q)) :
    AEMeasurable (Ray.limitPath hWin zm) ((((movingWord p j).field p.q).map (three p j σ zm zh Cn)).map Prod.fst) ∧
      AEMeasurable (Ray.limitPath hWin zh) ((((movingWord p j).field p.q).map (three p j σ zm zh Cn)).map fun k : Three => k.2.2) := by
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hK, AEMeasurable.map_map_of_aemeasurable measurable_snd.snd.aemeasurable hK]
  exact ⟨limit_aem hp.1 hm, limit_aem hp.1 hh⟩

end IGBlueprint.Lib.N78_Myu
