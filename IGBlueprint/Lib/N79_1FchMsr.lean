import IGBlueprint.Lib.N79_1FollowedRestart

/-!
# Node 79.1, second line: the clause is measurable along a measurable family of paths

`N79_1FollowedRestart.measurable_clauseQ` is for the paths with the certificate of one force point. The second line has three marks. Here the family of the paths is any
measurable one, all of whose members have the restarts (`AllGen`).
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N79_1Fch

open IGBlueprint IGBlueprint.Lib N79_1 N79_1RadialRay N79_1FollowedTransfer N79_1FollowedRestart N23_1 N23_1Fin RadSew
open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveMeas

attribute [local instance] CurveBorel.sphMetric

attribute [-instance] IGBlueprint.curveTopology

noncomputable section

local instance : BorelSpace Sph := ⟨rfl⟩

variable {α : Type} [MeasurableSpace α] {P : α → Path}

/-- The tip is measurable in the time and the path. -/
theorem measurable_tip (hP : Measurable P) (hA : ∀ a, AllGen fun t => P a t) : Measurable fun x : ℝ≥0 × α => radialTip (fun t => P x.2 t) x.1 := by
  have hp : Measurable fun x : ℝ≥0 × α => P x.2 := hP.comp measurable_snd
  have hz : ∀ n, Measurable fun x : ℝ≥0 × α => inner n (P x.2 x.1) := fun n => (measurable_inner_eval n).comp (measurable_fst.prodMk hp)
  refine measurable_of_tendsto_metrizable (f := fun n (x : ℝ≥0 × α) => N21_2Fin.invRead ((x.1, radOf (P x.2, P x.2)), inner n (P x.2 x.1))) (fun n => ?_) ?_
  · exact N21_2Fin.measurable_invRead.comp ((measurable_fst.prodMk (measurable_radOf.comp (hp.prodMk hp))).prodMk (hz n))
  · refine tendsto_pi_nhds.2 fun x => ?_
    have hg := (hA x.2).gen0 x.1
    have h := (hg.1 (cis (P x.2 x.1)) (cis_mem_closure _)).tendsto.comp (tendsto_inner (P x.2 x.1))
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, N21_2Fin.invRead]
    rw [ite_eq_left (inner_mem n _), N21_2Fin.radC_of_mem (radOf_mem _)]
    rfl

/-- The argument of the tip at a fixed time. -/
theorem measurable_coverTip (hP : Measurable P) (hA : ∀ a, AllGen fun t => P a t) (a : ℝ≥0) :
    Measurable fun p : α => (radialCoverTip (fun t => P p t) a).re := by
  have e : ∀ p : α, (radialCoverTip (fun t => P p t) a).re = P p a + (radialCoverLog (fun t => P p t) a (cis (P p a))).im := by
    intro p
    unfold radialCoverTip radialCoverInv
    rw [show Complex.exp (Complex.I * ((P p a : ℝ) : ℂ)) = cis (P p a) by unfold cis; rw [mul_comm]]
    simp
  simp only [e]
  refine ((ContinuousMap.measurable_eval a).comp hP).add ?_
  refine measurable_of_tendsto_metrizable (f := fun n (p : α) => N21_2Fin.corrC 1 0 0 (a, radOf (P p, P p)) (inner n (P p a))) (fun n => ?_) ?_
  · have h : Measurable (Function.uncurry fun (z : D) (ω : ℝ≥0 × Radial) => N21_2Fin.corrC 1 0 0 ω z.1) :=
      measurable_uncurry_of_continuous_of_measurable
        (u := fun (z : D) (ω : ℝ≥0 × Radial) => N21_2Fin.corrC 1 0 0 ω z.1)
        (fun ω => (N21_2Fin.contOn_corrC 1 0 0 ω).domRestrict) fun z => N21_2Fin.measurable_corrC 1 0 0 z.2
    have hin : Measurable fun p : α => (⟨inner n (P p a), inner_mem n _⟩ : D) :=
      ((measurable_inner_eval n).comp ((measurable_const : Measurable fun _ : α => a).prodMk hP)).subtype_mk
    exact (h.comp (hin.prodMk ((measurable_const : Measurable fun _ : α => a).prodMk (measurable_radOf.comp (hP.prodMk hP)))) :)
  · refine tendsto_pi_nhds.2 fun p => ?_
    have hcov := radialCoverLog_spec (hA p).cont ((hA p).gen0 a)
    have h := (hcov.1 (cis (P p a)) (cis_mem_closure _)).tendsto.comp (tendsto_inner (P p a))
    refine ((Complex.continuous_im.tendsto _).comp h).congr fun n => ?_
    simp only [Function.comp_apply, N21_2Fin.corrC, N21_2Fin.radC_of_mem (radOf_mem _)]
    rw [coverLog_eq_logRatio (hA p) a (inner_mem n _)]
    simp [radOf, Radial.inv]

/-- The window of the tip as a continuous path. -/
def winF (hA : ∀ a, AllGen fun t => P a t) (a b : ℝ) (p : α) : C(unitInterval, Sph) :=
  ⟨fun u => pt (radialTip (fun t => P p t) (a + (b - a) * (u : ℝ)).toNNReal),
    OnePoint.continuous_coe.comp ((hA p).tip0.comp (continuous_real_toNNReal.comp (by fun_prop)))⟩

omit [MeasurableSpace α] in
theorem windowCurve_winF (hA : ∀ a, AllGen fun t => P a t) (a b : ℝ) (p : α) : windowCurve (fun t => P p t) a b = Curve.ofRaw (winF hA a b p) := by
  unfold windowCurve Curve.ofFun
  congr 1
  have hex : ∃ g : RawCurve, ∀ u : unitInterval, g u = pt (radialTip (fun t => P p t) (a + (b - a) * (u : ℝ)).toNNReal) := ⟨winF hA a b p, fun _ => rfl⟩
  exact ContinuousMap.ext fun u => Classical.epsilon_spec hex u

theorem measurable_window (hP : Measurable P) (hA : ∀ a, AllGen fun t => P a t) (a b : ℝ) : Measurable fun p : α => windowCurve (fun t => P p t) a b := by
  simp only [windowCurve_winF hA]
  have h : ∀ u : unitInterval, Measurable fun p : α => (winF hA a b p) u := by
    intro u
    have h1 : Measurable fun p : α => radialTip (fun t => P p t) (a + (b - a) * (u : ℝ)).toNNReal :=
      ((measurable_tip hP hA).comp ((measurable_const : Measurable fun _ : α => (a + (b - a) * (u : ℝ)).toNNReal).prodMk measurable_id) :)
    have h2 : Measurable (pt : ℂ → Sph) := OnePoint.continuous_coe.measurable
    exact (h2.comp h1 :)
  exact (CurveBorel.continuous_ofRaw.measurable.comp (ContinuousMap.measurable_iff_eval.2 h) :)

attribute [local irreducible] windowCurve ray radialCoverTip radialTip

/-- The part of one item which reads the times and the tip. -/
theorem measurable_near (hP : Measurable P) (hA : ∀ a, AllGen fun t => P a t) (m : ℕ) (c : ℂ) (ε β a b : ℚ) :
    Measurable fun x : ℝ≥0 × α × Fld dWin => 0 < (a : ℝ) ∧ (a : ℝ) < x.1 ∧ (x.1 : ℝ) < b ∧
      (x.1 : ℝ) - 1 / ((m : ℝ) + 1) < a ∧ (b : ℝ) < x.1 + 1 / ((m : ℝ) + 1) ∧
      dist c (radialTip (fun u => P x.2.1 u) x.1) + (ε : ℝ) < 1 / ((m : ℝ) + 1) ∧
      |(β : ℝ) - (radialCoverTip (fun u => P x.2.1 u) (a : ℝ).toNNReal).re| < 1 / ((m : ℝ) + 1) := by
  have ht : Measurable fun x : ℝ≥0 × α × Fld dWin => (x.1 : ℝ) := measurable_coe_nnreal_real.comp measurable_fst
  have hw : Measurable fun x : ℝ≥0 × α × Fld dWin => x.2.1 := measurable_fst.comp measurable_snd
  have htip : Measurable fun x : ℝ≥0 × α × Fld dWin => radialTip (fun u => P x.2.1 u) x.1 := (measurable_tip hP hA).comp (measurable_fst.prodMk hw)
  have hcov : Measurable fun x : ℝ≥0 × α × Fld dWin => (radialCoverTip (fun u => P x.2.1 u) (a : ℝ).toNNReal).re := (measurable_coverTip hP hA _).comp hw
  have hc : ∀ r : ℝ, Measurable fun _ : ℝ≥0 × α × Fld dWin => r := fun _ => measurable_const
  have c1 := measurable_prop_lt (hc (a : ℝ)) ht
  have c2 := measurable_prop_lt ht (hc (b : ℝ))
  have c3 := measurable_prop_lt (ht.sub_const (1 / ((m : ℝ) + 1))) (hc (a : ℝ))
  have c4 := measurable_prop_lt (hc (b : ℝ)) (ht.add_const (1 / ((m : ℝ) + 1)))
  have hdist : Measurable fun x : ℝ≥0 × α × Fld dWin => dist c (radialTip (fun u => P x.2.1 u) x.1) + (ε : ℝ) :=
    ((measurable_const : Measurable fun _ : ℝ≥0 × α × Fld dWin => c).dist htip).add_const _
  have c5 := measurable_prop_lt hdist (hc (1 / ((m : ℝ) + 1)))
  have habs : Measurable fun x : ℝ≥0 × α × Fld dWin => |(β : ℝ) - (radialCoverTip (fun u => P x.2.1 u) (a : ℝ).toNNReal).re| :=
    continuous_abs.measurable.comp ((hc (β : ℝ)).sub hcov)
  have c6 := measurable_prop_lt habs (hc (1 / ((m : ℝ) + 1)))
  exact measurable_const.and (c1.and (c2.and (c3.and (c4.and (c5.and c6)))))

/-- The part of one item which reads the curve and the field. -/
theorem measurable_sub (hP : Measurable P) (hA : ∀ a, AllGen fun t => P a t) {k : ℝ} (hk : flowing k) (hpg : PlaneGraph (.flow k 0 0)) (s : ℝ) {Ω : Set ℂ}
    (hΩD : Ω ⊆ D) {z c : ℂ} {δ η ε β : ℚ} (hI : ItemConst Ω z c δ η ε β) (a b : ℚ) :
    Measurable fun x : ℝ≥0 × α × Fld dWin => (windowCurve (fun u => P x.2.1 u) a b).subarc
      (ray k s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z x.2.2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hI
  have hray : Measurable fun x : ℝ≥0 × α × Fld dWin => ray k s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z x.2.2 :=
    (measurable_ray hk hpg s β _ z h4 h1 h2 (h3.trans hΩD) h5).comp (measurable_snd.comp measurable_snd)
  have hw : Measurable fun x : ℝ≥0 × α × Fld dWin => x.2.1 := measurable_fst.comp measurable_snd
  exact measurable_prop_subarc (((measurable_window hP hA (a : ℝ) b).comp hw :)) hray

/-- **The countable clause is measurable along the family.** -/
theorem measurable_clauseF (hP : Measurable P) (hA : ∀ a, AllGen fun t => P a t) {k : ℝ} (hk : flowing k) (hpg : PlaneGraph (.flow k 0 0)) (s : ℝ) {Ω : Set ℂ}
    (hΩD : Ω ⊆ D) (Z : ℕ → ℂ) : Measurable fun x : ℝ≥0 × α × Fld dWin => ClauseQ k s Ω Z (fun u => P x.2.1 u) x.2.2 x.1 := by
  unfold ClauseQ
  refine Measurable.forall fun m => Measurable.exists fun n => Measurable.exists fun cx =>
    Measurable.exists fun cy => Measurable.exists fun δ => Measurable.exists fun η =>
    Measurable.exists fun ε => Measurable.exists fun β => Measurable.exists fun a =>
    Measurable.exists fun b => ?_
  by_cases hI : ItemConst Ω (Z n) ((cx : ℂ) + (cy : ℂ) * Complex.I) δ η ε β
  swap
  · simp only [hI, false_and]
    exact measurable_const
  have h := (measurable_near hP hA m ((cx : ℂ) + (cy : ℂ) * Complex.I) ε β a b).and (measurable_sub hP hA hk hpg s hΩD hI a b)
  refine (congrArg Measurable (funext fun x => propext ?_)).mp h
  simp only [hI, true_and, and_assoc]

end

end IGBlueprint.Lib.N79_1Fch
