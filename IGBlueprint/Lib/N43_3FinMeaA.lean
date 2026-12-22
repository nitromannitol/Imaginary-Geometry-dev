import IGBlueprint.Lib.N43_3FinAsm
import IGBlueprint.Lib.N43_2FinTal
import IGBlueprint.Lib.N34_5FinFra
import IGBlueprint.Lib.N7_3FinLists
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.CurveMeasCore

/-!
# Node 43.3: the two arms are functions of the field, from the second stage

`SecondMeas`: the word, the stopped stage and the last arc of the second stage are functions of the field, on the event
that the positive colour lands on the wrong shore at a point of negative cumulative. `measStep_of`: this gives `MeasStep`,
with the other steps of the node.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib

/-- **The second stage of the positive colour is a function of the field.** -/
def SecondMeas : Prop :=
  ∀ (K : ℝ) (w : Word) (z : ℂ), 8 ≤ K → w.twoEnded K → z ∈ H →
    ∃ (W : HField → Word) (Y : HField → Stage) (c : HField → Curve), Measurable W ∧ Measurable Y ∧ Measurable c ∧
      ∀ᵐ h ∂(w.unsigned K).law, let a := inp K w z h
        Wrong a → a.slit.word a = W h ∧ a.slit.second a = Y h ∧ a.slit.tail a = c h

/-! ### Tools -/

section Tools

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}

theorem aem_cases {f f₁ f₂ : Ω → X} {E : Set Ω} (hE : NullMeasurableSet E P) (h1 : AEMeasurable f₁ P)
    (h2 : AEMeasurable f₂ P) (e1 : ∀ᵐ x ∂P, x ∈ E → f x = f₁ x) (e2 : ∀ᵐ x ∂P, x ∉ E → f x = f₂ x) :
    AEMeasurable f P := by
  rw [← Measure.restrict_univ (μ := P), ← union_compl_self E, aemeasurable_union_iff]
  refine ⟨h1.restrict.congr ?_, h2.restrict.congr ?_⟩
  · filter_upwards [(ae_restrict_iff'₀ hE).2 e1] with x hx using hx.symm
  · filter_upwards [(ae_restrict_iff'₀ hE.compl).2 e2] with x hx using hx.symm

end Tools

section Finish

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem measurable_finish : Measurable Curve.finish := by
  have e : Curve.finish = fun c : Curve => c.rep 1 := funext fun c => N17_2Chart.run_coe c 1
  rw [e]
  exact (continuous_eval_const (1 : unitInterval)).measurable.comp CurveRepMeasurable.measurable_rep

end Finish

theorem measurable_re : Measurable fun p : Sph => (value p).re := Complex.measurable_re.comp N1_1.measurable_value

/-- A marked arm is measurable when its five parts are. -/
theorem measurable_mk : Measurable fun x : Ray × ℝ × Option (Word × Stage) × Curve × ℝ =>
    (⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩ : MatchedArm) := measurable_comap_iff.2 measurable_id

theorem mea_ray (s : Side) : MeasurableSet s.ray := by
  have : s.ray = {x : ℝ | 0 < s.sign * x} := rfl
  rw [this]
  exact measurableSet_lt measurable_const (measurable_const.mul measurable_id)

theorem mea_cum (w : Word) (s : Side) : Measurable fun x : ℝ => w.cum s |x| :=
  (N7_3Fin.measurable_cum s).comp (measurable_const.prodMk measurable_norm)

variable {K : ℝ} {w : Word} {z : ℂ}

theorem mea_incoming (hK : 8 ≤ K) (hz : z ∈ H) (s : Side) : Measurable fun h => (inp K w z h).incoming s :=
  (N43_2Fin.version (θ := s.θ) (dual_flowing hK).1 (steps_valid K w) hz).1

/-- The first arcs are functions of the field. -/
theorem aem_initial (hK : 8 ≤ K) (hz : z ∈ H) (s : Side) :
    AEMeasurable (fun h => (inp K w z h).initial s) (w.unsigned K).law := by
  have hk := (dual_flowing hK).1
  have hb := steps_valid K w
  have hHt := N43_1Fin.half_greenian.2.1
  have hlaw : (Background.proper hWin (w.unsigned K).mean).law = (w.unsigned K).law := ite_eq_right hHt
  have h1 := N28_4Fin.aem_geometry (h := id) hk (N43_1Fin.half_fits hb) (N43_2Fin.isProb_law hk hb)
    ⟨aemeasurable_id, by rw [hlaw]; exact Measure.map_id⟩ (N43_2Fin.version (θ := s.θ) hk hb hz).2
  exact CurveMeas.measurable_limitCurve.comp_aemeasurable h1

theorem aem_land (hK : 8 ≤ K) (hz : z ∈ H) (s : Side) : AEMeasurable (fun h => (inp K w z h).land s) (w.unsigned K).law :=
  (measurable_re.comp measurable_finish).comp_aemeasurable (aem_initial hK hz s)

/-- The gap at the first landing as a function of the landing point. -/
theorem mea_gap (K : ℝ) (w : Word) (s : Side) : Measurable fun x : ℝ =>
    if x ∈ s.ray then -w.cum s |x| * lam K else
      (2 + w.cum s.opp |x|) * lam K - if w.cum s.opp |x| < 0 then 0 else period (dual K) := by
  refine Measurable.ite (mea_ray s) ((mea_cum w s).neg.mul_const _) (((measurable_const.add (mea_cum w _)).mul_const _).sub ?_)
  exact Measurable.ite (measurableSet_lt (mea_cum w _) measurable_const) measurable_const measurable_const

theorem aem_contact (hK : 8 ≤ K) (hz : z ∈ H) (s : Side) :
    AEMeasurable (fun h => (inp K w z h).contactGap s) (w.unsigned K).law :=
  (mea_gap K w s).comp_aemeasurable (aem_land hK hz s)

/-! ### One launch -/

/-- An arm with a second stage. -/
def armOf (i : Ray) (g : ℝ) (c : Curve) (x : Word × Stage) (d : Curve) (F : ℝ → ℝ) : MatchedArm :=
  ⟨i, g, some x, c.join d, F (value (c.join d).finish).re⟩

theorem arm_eq {a : ArmInput} {s : Side} (hs : a.land s ∉ s.ray) : arm flip a s =
    armOf (a.incoming s) (a.contactGap s) (a.initial s)
      ((launch flip a s).slit.word (launch flip a s), (launch flip a s).slit.second (launch flip a s))
      (((launch flip a s).slit.tail (launch flip a s)).map (restore flip a s)) (fun x => -a.w.cum s |x| * lam a.K) := ite_eq_right hs

theorem aem_armOf {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {i : Ω → Ray} {g : Ω → ℝ} {c d : Ω → Curve}
    {x : Ω → Word × Stage} {F : ℝ → ℝ} (hi : AEMeasurable i P) (hg : AEMeasurable g P) (hc : AEMeasurable c P)
    (hx : AEMeasurable x P) (hd : AEMeasurable d P) (hF : Measurable F) :
    AEMeasurable (fun ω => armOf (i ω) (g ω) (c ω) (x ω) (d ω) F) P := by
  have hj : AEMeasurable (fun ω => (c ω).join (d ω)) P := by
    refine ⟨fun ω => (hc.mk c ω).join (hd.mk d ω), CurveMeas.measurable_join.comp (hc.measurable_mk.prodMk hd.measurable_mk), ?_⟩
    filter_upwards [hc.ae_eq_mk, hd.ae_eq_mk] with ω h1 h2
    rw [h1, h2]
  have hs : AEMeasurable (fun ω => some (x ω)) P := ⟨fun ω => some (hx.mk x ω), N21_3.measurable_some_comp hx.measurable_mk,
    hx.ae_eq_mk.mono fun ω h => congrArg some h⟩
  have hf : AEMeasurable (fun ω => F (value ((c ω).join (d ω)).finish).re) P :=
    (hF.comp (measurable_re.comp measurable_finish)).comp_aemeasurable hj
  exact measurable_mk.comp_aemeasurable (hi.prodMk (hg.prodMk (hs.prodMk (hj.prodMk hf))))

/-- An arm with a second stage, when the second stage is started in the field `T h` for the word `v` from `u`. -/
theorem arm_part (hS : SecondMeas) (hK : 8 ≤ K) (hz : z ∈ H) (s : Side) {v : Word} {u : ℂ} (hv : v.twoEnded K)
    (hu : u ∈ H) {T : HField → HField} (hT : Measurable T) (hl : (w.unsigned K).law.map T = (v.unsigned K).law)
    {ρ : SphereMap} (hρ : Continuous ρ) {L : Set HField}
    (hL : ∀ h ∈ L, launch flip (inp K w z h) s = inp K v u (T h) ∧ restore flip (inp K w z h) s = ρ)
    (hW : ∀ᵐ h ∂(w.unsigned K).law, (inp K w z h).land s ∉ s.ray → Wrong (launch flip (inp K w z h) s)) :
    ∃ Φ : HField → MatchedArm, AEMeasurable Φ (w.unsigned K).law ∧
      ∀ᵐ h ∂(w.unsigned K).law, h ∈ L → (inp K w z h).land s ∉ s.ray → arm flip (inp K w z h) s = Φ h := by
  obtain ⟨W, Y, c, h1, h2, h3, h4⟩ := hS K v u hK hv hu
  have h5 := ae_pull hT hl h4
  refine ⟨_, aem_armOf (mea_incoming (w := w) hK hz s).aemeasurable (aem_contact hK hz s) (aem_initial hK hz s)
    ((h1.comp hT).prodMk (h2.comp hT)).aemeasurable ((N61_1.measurable_cmap hρ).comp (h3.comp hT)).aemeasurable
    ((mea_cum w s).neg.mul_const (lam K)), ?_⟩
  filter_upwards [h5, hW] with h e1 e2 hh hs
  obtain ⟨e3, e4⟩ := hL h hh
  have e5 := e2 hs
  rw [arm_eq hs]
  rw [e3] at e5 ⊢
  obtain ⟨e6, e7, e8⟩ := e1 e5
  rw [e4, e6, e7, e8]
  rfl

end IGBlueprint.Lib.N43_3Fin
