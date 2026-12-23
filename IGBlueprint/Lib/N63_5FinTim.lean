import IGBlueprint.Lib.N63_5FinCri

/-!
# Node 63.5: the first visit of the stop set of a random target

The stop set is a Borel set of pairs of a target and a point (`meas_stop`). So the first visit is measurable in the target and the curve (`tim_aem`), the set of the curves
which attain it is null measurable (`att_null`), and the stopped arm is measurable (`arm_aem`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N56_9Fin (Ban stopSet firstTime_mem_I)

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local notation "I" => unitInterval

variable {w : Word} {e : Side} {n : ℤ}

/-! ### The cover and the stop set -/

theorem cov_formula (p : ℂ × Sph) : coverIn p.1 p.2 =
    if p.2 = pt 0 then pt p.1
    else if cis (2 * p.1.arg) * Complex.exp (coverTurn (value p.2)) = 1 then pole
    else pt ((p.1 - cis (2 * p.1.arg) * Complex.exp (coverTurn (value p.2)) * star p.1) / (1 - cis (2 * p.1.arg) * Complex.exp (coverTurn (value p.2)))) := by
  by_cases h : p.2 = pt 0
  · rw [ite_eq_left h, h]; exact N56_9Fin.coverIn_zero _
  · rw [ite_eq_right h]
    show diskToHalf p.1 (coverDisk p.1 p.2) = _
    rw [show coverDisk p.1 p.2 = pt (cis (2 * p.1.arg) * Complex.exp (coverTurn (value p.2))) from ite_eq_right h]
    rfl

theorem meas_cov : Measurable fun p : ℂ × Sph => coverIn p.1 p.2 := by
  have h1 : Measurable fun p : ℂ × Sph => cis (2 * p.1.arg) * Complex.exp (coverTurn (value p.2)) := by
    have a : Measurable fun p : ℂ × Sph => cis (2 * p.1.arg) := by
      unfold cis
      exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp ((Complex.measurable_arg.comp measurable_fst).const_mul 2)).mul_const _)
    have b : Measurable fun p : ℂ × Sph => coverTurn (value p.2) := by
      unfold coverTurn
      exact measurable_const.div (N1_1.measurable_value.comp measurable_snd)
    exact a.mul (Complex.measurable_exp.comp b)
  simp only [cov_formula]
  refine Measurable.ite (measurable_snd (measurableSet_singleton _)) (PathMeasurable.measurable_pt.comp measurable_fst) ?_
  refine Measurable.ite (h1 (measurableSet_singleton _)) measurable_const (PathMeasurable.measurable_pt.comp ?_)
  exact (measurable_fst.sub (h1.mul (continuous_star.measurable.comp measurable_fst))).div (measurable_const.sub h1)

/-- The pairs of a target and a point at which a bank stops. -/
def stp (w : Word) (e : Side) (n : ℤ) : Set (ℂ × Sph) := {p | p.2 ∈ stopSet w e n p.1}

theorem meas_stop : MeasurableSet (stp w e n) := by
  have h1 : MeasurableSet (realPt '' (e.ray \ w.breaks)) := by
    have h2 : realPt '' (e.ray \ w.breaks) = {x : Sph | x ≠ pole ∧ (value x).im = 0 ∧ 0 < e.sign * (value x).re ∧ (value x).re ∉ w.breaks} := by
      ext x; constructor
      · rintro ⟨r, ⟨a, b⟩, rfl⟩
        refine ⟨OnePoint.coe_ne_infty _, Complex.ofReal_im r, ?_, ?_⟩
        · show 0 < e.sign * (r : ℂ).re; rw [Complex.ofReal_re]; exact a
        · show (r : ℂ).re ∉ _; rw [Complex.ofReal_re]; exact b
      · rintro ⟨a, b, c, d⟩
        induction x using OnePoint.rec with
        | infty => exact absurd rfl a
        | coe z => exact ⟨z.re, ⟨c, d⟩, congrArg pt (Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans b.symm))⟩
    rw [h2]
    have v := N1_1.measurable_value
    have r : Measurable fun x : Sph => (value x).re := Complex.measurable_re.comp v
    exact ((measurableSet_singleton pole).compl).inter ((measurableSet_eq_fun (Complex.measurable_im.comp v) measurable_const).inter
      ((measurableSet_lt measurable_const (r.const_mul _)).inter (r (w.breaks.measurableSet).compl)))
  have h2 : Measurable lapOf := by
    unfold lapOf coverLap
    exact measurable_const.div ((Complex.measurable_re.comp N1_1.measurable_value).const_mul _)
  exact (meas_cov h1).inter ((h2.comp measurable_snd) measurableSet_Ioo)

/-! ### The first visit -/

theorem run_proj (c : Curve) {t : ℝ} (ht : t ∈ I) : c.run t = c.rep ⟨t, ht⟩ := N1_2.run_eq_rep c ⟨t, ht⟩

theorem tim_null (μ : Measure (ℂ × RawCurve)) [IsFiniteMeasure μ] (a : ℝ) :
    NullMeasurableSet {p : ℂ × RawCurve | ∃ t : I, (t : ℝ) < a ∧ (p.1, p.2 t) ∈ stp w e n} μ := by
  refine QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet ?_ μ
  have hE : MeasurableSet {q : (ℂ × RawCurve) × I | (q.2 : ℝ) < a ∧ (q.1.1, q.1.2 q.2) ∈ stp w e n} := by
    have c1 : Continuous fun q : (ℂ × RawCurve) × I => q.1.2 q.2 := ContinuousEval.continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have c2 : Continuous fun q : (ℂ × RawCurve) × I => (q.1.1, q.1.2 q.2) := (continuous_fst.comp continuous_fst).prodMk c1
    exact (measurableSet_lt (measurable_subtype_coe.comp measurable_snd) measurable_const).inter (c2.measurable meas_stop)
  exact N29_12Fin.analytic_proj hE.analyticSet

theorem tim_lt (v : ℂ) (c : Curve) (a : ℝ) : c.firstTime (stopSet w e n v) < a ↔ 1 < a ∨ ∃ t : I, (t : ℝ) < a ∧ (v, c.rep t) ∈ stp w e n := by
  constructor
  · intro h
    obtain ⟨t, ht, h1⟩ := exists_lt_of_csInf_lt ⟨1, mem_insert _ _⟩ h
    rcases ht with rfl | ⟨h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨⟨t, h2⟩, h1, by rw [run_proj c h2] at h3; exact h3⟩
  · rintro (h | ⟨t, h, h1⟩)
    · exact (firstTime_mem_I c _).2.trans_lt h
    · exact (first_le t.2 (by rw [run_proj c t.2]; exact h1)).trans_lt h

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {v : Ω → ℂ} {c : Ω → Curve}

theorem pair_aem (hv : AEMeasurable v P) (hc : AEMeasurable c P) : AEMeasurable (fun ω => (v ω, (c ω).rep)) P :=
  hv.prodMk (CurveRepMeasurable.measurable_rep.comp_aemeasurable hc)

/-- The first visit is measurable. -/
theorem tim_aem [IsFiniteMeasure P] (hv : AEMeasurable v P) (hc : AEMeasurable c P) : AEMeasurable (fun ω => (c ω).firstTime (stopSet w e n (v ω))) P := by
  have h1 : NullMeasurable (fun ω => (c ω).firstTime (stopSet w e n (v ω))) P := by
    refine @measurable_of_Iio ℝ (NullMeasurableSpace Ω P) _ _ _ _ _ _ _ _ fun a => ?_
    have h2 := (null_pre (pair_aem hv hc) (tim_null (w := w) (e := e) (n := n) _ a))
    have h3 : (fun ω => (c ω).firstTime (stopSet w e n (v ω))) ⁻¹' Iio a =
        {ω | 1 < a} ∪ (fun ω => (v ω, (c ω).rep)) ⁻¹' {p : ℂ × RawCurve | ∃ t : I, (t : ℝ) < a ∧ (p.1, p.2 t) ∈ stp w e n} :=
      Set.ext fun ω => tim_lt (v ω) (c ω) a
    have h4 : NullMeasurableSet ((fun ω => (c ω).firstTime (stopSet w e n (v ω))) ⁻¹' Iio a) P := by
      rw [h3]; exact (MeasurableSet.const _).nullMeasurableSet.union h2
    exact h4
  exact h1.aemeasurable

theorem rep_eval : Measurable fun p : RawCurve × ℝ => p.1 (projIcc (0:ℝ) 1 zero_le_one p.2) := by
  have h0 : Continuous fun p : RawCurve × ℝ => (p.1, projIcc (0:ℝ) 1 zero_le_one p.2) :=
    continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)
  have h : Continuous fun p : RawCurve × ℝ => p.1 (projIcc (0:ℝ) 1 zero_le_one p.2) := ContinuousEval.continuous_eval.comp h0
  exact h.measurable

theorem run_clamp (c : Curve) {t : ℝ} (ht : t ∈ I) : c.run t = c.rep (projIcc (0:ℝ) 1 zero_le_one t) := by
  rw [projIcc_of_mem zero_le_one ht]; exact run_proj c ht

variable [IsFiniteMeasure P]

/-- The points of the curve up to the first visit are measurable. -/
theorem pnt_aem (hv : AEMeasurable v P) (hc : AEMeasurable c P) {b : ℝ} (hb : b ∈ I) :
    AEMeasurable (fun ω => (v ω, (c ω).run ((c ω).firstTime (stopSet w e n (v ω)) * b))) P := by
  have h1 := rep_eval.comp_aemeasurable ((CurveRepMeasurable.measurable_rep.comp_aemeasurable hc).prodMk ((tim_aem (w := w) (e := e) (n := n) hv hc).mul_const b))
  refine hv.prodMk (h1.congr (Eventually.of_forall fun ω => ?_))
  exact (run_clamp (c ω) (unitInterval.mul_mem (firstTime_mem_I _ _) hb)).symm

/-- **The event that the first visit is attained** is null measurable. -/
theorem att_null {Z : Ω → BankPair} (hv : AEMeasurable v P) (hZ : AEMeasurable Z P) : NullMeasurableSet {ω | Att w (v ω) (Z ω)} P := by
  have h1 : ∀ s : Side, NullMeasurableSet {ω | (v ω, (Z ω s).run ((Z ω s).firstTime (stopSet w s.opp (s.select 0 (-1)) (v ω)) * 1)) ∈ stp w s.opp (s.select 0 (-1))} P := fun s =>
    (pnt_aem hv ((measurable_pi_apply s).comp_aemeasurable hZ) ⟨zero_le_one, le_rfl⟩).nullMeasurableSet_preimage meas_stop
  refine (congrArg (NullMeasurableSet · P) (Set.ext fun ω => ?_)).mpr (NullMeasurableSet.iInter h1)
  simp only [mem_iInter, mem_ofPred_eq, mul_one]
  rfl

/-! ### The arm -/

/-- The image of the curve up to the first visit. -/
def armOf (w : Word) (e : Side) (n : ℤ) (u : ℂ) (c : Curve) : Curve := (c.through (stopSet w e n u)).map (coverIn u)

theorem arm_raw {F : SphereMap} {c : Curve} (hF : ContinuousOn F c.trace) {T : ℝ} (hT : T ∈ I) :
    ∃ h : Continuous fun t : I => F (c.run (T * t)), (c.part 0 T).map F = Curve.ofRaw ⟨fun t => F (c.run (T * t)), h⟩ := by
  have hr := N59_2Fin.continuous_run c
  have h1 : Continuous fun t : I => c.run (T * t) := hr.comp (continuous_const.mul continuous_subtype_val)
  have h2 : ∀ t : I, c.run (T * t) ∈ c.trace := fun t => ⟨_, unitInterval.mul_mem hT t.2, rfl⟩
  refine ⟨hF.comp_continuous h1 h2, ?_⟩
  have h3 : c.part 0 T = Curve.ofRaw ⟨fun t : I => c.run (T * t), h1⟩ := N17_2Chart.ofFun_eq fun t => by
    show c.run (T * t) = c.run (0 + (T - 0) * t)
    congr 1; ring
  rw [h3, N17_2Chart.map_ofRaw (N19_2.isCompact_trace c) h2 hF]
  rfl

/-- **The stopped arm is measurable.** -/
theorem arm_aem (hv : AEMeasurable v P) (hc : AEMeasurable c P) (hB : ∀ᵐ ω ∂P, Ban (v ω) (c ω)) :
    AEMeasurable (fun ω => armOf w e n (v ω) (c ω)) P := by
  have hτ := tim_aem (w := w) (e := e) (n := n) hv hc
  obtain ⟨N, hN, hNm, hN'⟩ := (hB.and (hv.ae_eq_mk.and (hc.ae_eq_mk.and hτ.ae_eq_mk))).exists_measurable_mem
  let R : Ω → RawCurve := fun ω => if h : ω ∈ N then
    ⟨fun t => coverIn (v ω) ((c ω).run ((c ω).firstTime (stopSet w e n (v ω)) * t)), (arm_raw (hN' ω h).1.cont (firstTime_mem_I _ _)).1⟩
    else ContinuousMap.const _ pole
  have hR : Measurable R := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    have e1 : (fun ω => R ω t) = fun ω => if ω ∈ N then coverIn (hv.mk _ ω) ((hc.mk _ ω).rep (projIcc (0:ℝ) 1 zero_le_one (hτ.mk _ ω * t))) else pole := by
      funext ω
      by_cases h : ω ∈ N
      · obtain ⟨-, h1, h2, h3⟩ := hN' ω h
        rw [ite_eq_left h, ← h1, ← h2, ← h3, ← run_clamp _ (unitInterval.mul_mem (firstTime_mem_I _ _) t.2)]
        simp only [R, dite_eq_left h]; rfl
      · rw [ite_eq_right h]
        simp only [R, dite_eq_right h]; rfl
    rw [e1]
    refine Measurable.ite hNm (meas_cov.comp (hv.measurable_mk.prodMk ?_)) measurable_const
    exact rep_eval.comp ((CurveRepMeasurable.measurable_rep.comp hc.measurable_mk).prodMk (hτ.measurable_mk.mul_const _))
  refine ⟨fun ω => Curve.ofRaw (R ω), N42_1Fin.measurable_ofRaw.comp hR, ?_⟩
  filter_upwards [hN] with ω h
  show (( c ω).part 0 _).map _ = _
  rw [(arm_raw (hN' ω h).1.cont (firstTime_mem_I _ _)).2]
  simp only [R, dite_eq_left h]

end IGBlueprint.Lib.N63_5Fin
