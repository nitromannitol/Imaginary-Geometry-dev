import IGBlueprint.Lib.N12_2FinOscFib

/-!
# Node 12.2: the density of the weighted records

`fE`: the integral over the ends. `past_dis`: the past given its record. `Nn`: the density of the weighted records with respect to the
reference law, `comp_eq`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin.Osc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N12_2Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile} (S : Sys k p) {C : Copy S.A} (hC : C.compatible) {D : ℝ} (hD : Adm S D)

/-- The integral over the ends, given the past and the output. -/
def fE (C : Copy S.A) (D : ℝ) (Φ : Pst × (Output × Remainders) → ℝ≥0∞) (q : Pst × Output) : ℝ≥0∞ :=
  ∫⁻ r, Φ (q.1, (q.2, r)) ∂(S.F C D).outer (C.middle S.L D false q.1.1) (C.missing S.L D false q.1.1) q.2

include hC hD in
theorem meas_fE {Φ : Pst × (Output × Remainders) → ℝ≥0∞} (mΦ : Measurable Φ) : Measurable (fE S C D Φ) := by
  have m1 : Measurable fun q : (Pst × Output) × Remainders => Φ (q.1.1, (q.1.2, q.2)) :=
    mΦ.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have m2 : Measurable fun q : Pst × Output => (C.middle S.L D false q.1.1, C.missing S.L D false q.1.1, q.2) :=
    ((meas_middle S C D false).comp (measurable_fst.comp measurable_fst)).prodMk
      (((meas_missing S C D false).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  exact m1.lintegral_kernel_prod_right' (κ := (oK (S.F C D) (ff S hC hD)).comap _ m2)

/-- The density with respect to the reference law. -/
def Nn (C : Copy S.A) (D : ℝ) (Φ : Pst × (Output × Remainders) → ℝ≥0∞) (κ : Kernel Curve Pst) (z : Update) : ℝ≥0∞ :=
  ∫⁻ y, fE S C D Φ (y, z.2) ∂κ z.1

include hC hD in
theorem meas_Nn {Φ : Pst × (Output × Remainders) → ℝ≥0∞} (mΦ : Measurable Φ) (κ : Kernel Curve Pst) [IsMarkovKernel κ] :
    Measurable (Nn S C D Φ κ) := by
  have m1 : Measurable fun q : Update × Pst => fE S C D Φ (q.2, q.1.2) :=
    (meas_fE S hC hD mΦ).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  exact m1.lintegral_kernel_prod_right' (κ := κ.comap (Prod.fst : Update → Curve) measurable_fst)

variable (hk : ordinary k) (hp : p.valid) (hw : p.one = none) {P : Measure Chain} (hP : StripChain p k P)
include hC hD hk hp hP

/-- **The past given its record.** -/
theorem past_dis : ∃ (E : Set Pst) (κ : Kernel Curve Pst), IsMarkovKernel κ ∧ MeasurableSet E ∧ (∀ y ∈ E, y.1 ∈ C.mTest S.L D false true) ∧
    ((fun X : Chain => X.past 0) ⁻¹' E : Set Chain) =ᵐ[P] S.past D C ∧
    (∀ f : Curve × Pst → ℝ≥0∞, Measurable f → ∫⁻ X in S.past D C, f (C.middle S.L D false (X.old 0), X.past 0) ∂P =
      ∫⁻ x, ∫⁻ y, f (x, y) ∂κ x ∂S.inp P D C) ∧
    ∀ᵐ x ∂S.inp P D C, ∀ᵐ y ∂κ x, y ∈ E ∧ C.middle S.L D false y.1 = x := by
  have hPp := hP.1
  have hH : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hN : Nonempty Pst := ⟨(nonempty_of_isProbabilityMeasure P).some.past 0⟩
  obtain ⟨E, mE, h1, h2⟩ := past_ae S hC hD hk hp hP
  have mm := meas_middle S C D false
  set η : Measure Pst := (P.restrict (S.past D C)).map fun X => X.past 0 with hη
  have mq : Measurable fun y : Pst => C.middle S.L D false y.1 := mm.comp measurable_fst
  have e1 : η.map (fun y : Pst => C.middle S.L D false y.1) = S.inp P D C := by
    rw [hη, Measure.map_map mq (measurable_past 0)]; rfl
  set κ := condDistrib id (fun y : Pst => C.middle S.L D false y.1) η
  have e2 : S.inp P D C ⊗ₘ κ = η.map fun y => (C.middle S.L D false y.1, y) := by
    rw [← e1]; exact compProd_map_condDistrib mq.aemeasurable aemeasurable_id
  have hfin : IsFiniteMeasure (S.inp P D C) := by unfold Sys.inp; infer_instance
  have mp : Measurable fun y : Pst => (C.middle S.L D false y.1, y) := mq.prodMk measurable_id
  refine ⟨E, κ, inferInstance, mE, h1, h2, fun f hf => ?_, ?_⟩
  · rw [← Measure.lintegral_compProd hf, e2, lintegral_map hf mp, hη]
    exact (lintegral_map (hf.comp mp) (measurable_past 0)).symm
  · have hs : MeasurableSet {q : Curve × Pst | q.2 ∈ E ∧ C.middle S.L D false q.2.1 = q.1} :=
      (measurable_snd mE).inter (measurableSet_eq_fun (mq.comp measurable_snd) measurable_fst)
    refine (Measure.ae_compProd_iff hs).1 ?_
    rw [e2]
    refine (ae_map_iff mp.aemeasurable hs).2 ?_
    refine (ae_map_iff (measurable_past 0).aemeasurable (mp hs)).2 ?_
    filter_upwards [ae_restrict_mem₀ (past_null S hC hD hk hp hP), ae_restrict_of_ae h2] with X a b
    exact ⟨(iff_of_eq b).2 a, rfl⟩

include hw

/-- **The density of the weighted records.** -/
theorem comp_eq {Φ : Pst × (Output × Remainders) → ℝ≥0∞} (mΦ : Measurable Φ) {E : Set Pst} {κ : Kernel Curve Pst} [IsMarkovKernel κ]
    (mE : MeasurableSet E) (h1 : ∀ y ∈ E, y.1 ∈ C.mTest S.L D false true)
    (h2 : ((fun X : Chain => X.past 0) ⁻¹' E : Set Chain) =ᵐ[P] S.past D C)
    (h3 : ∀ f : Curve × Pst → ℝ≥0∞, Measurable f → ∫⁻ X in S.past D C, f (C.middle S.L D false (X.old 0), X.past 0) ∂P =
      ∫⁻ x, ∫⁻ y, f (x, y) ∂κ x ∂S.inp P D C) :
    ((P.restrict {X | X ∈ S.past D C ∧ Sys.upd k p X ∈ S.fit D C}).withDensity fun X =>
      Φ (X.past 0, C.observe p S.L D ((X 0).walks p k, X.old 1))).map (fun X => S.obs D C (Sys.upd k p X)) =
    (S.ref P D C).withDensity (Nn S C D Φ κ) := by
  have hPp := hP.1
  have mm := meas_middle S C D false
  have mU := upd_aem hk hp hP
  have mf : MeasurableSet (S.fit D C) := (ms S hC hD _ _).prod (os S hC hD)
  have mg : AEMeasurable (fun X => S.obs D C (Sys.upd k p X)) P := (meas_obs S C D).comp_aemeasurable mU
  set N : Set Chain := {X | X ∈ S.past D C ∧ Sys.upd k p X ∈ S.fit D C} with hNd
  have nf : NullMeasurableSet (Sys.upd k p ⁻¹' S.fit D C) P := mU.nullMeasurableSet_preimage mf
  set G : Chain → ℝ≥0∞ := fun X => Φ (X.past 0, C.observe p S.L D ((X 0).walks p k, X.old 1)) with hG
  have hac : (P.restrict N).withDensity G ≪ P := (withDensity_absolutelyContinuous _ G).trans Measure.absolutelyContinuous_restrict
  have hp0 := past_null S hC hD hk hp hP
  have hNn : NullMeasurableSet N P := hp0.inter nf
  refine Measure.ext fun B mB => ?_
  have hN2 : NullMeasurableSet ((fun X => S.obs D C (Sys.upd k p X)) ⁻¹' B) P := mg.nullMeasurableSet_preimage mB
  have i1 : Measurable fun q : Pst × (Output × Remainders) => B.indicator (1 : Update → ℝ≥0∞) (C.middle S.L D false q.1.1, q.2.1) :=
    (measurable_one.indicator mB).comp ((mm.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd))
  have h4 := chain_int S hC hD hk hp hw hP mE (fun y hy => broad_of_longer S C D _ (h1 y hy))
    (f := fun q => B.indicator 1 (C.middle S.L D false q.1.1, q.2.1) * Φ q) (i1.mul mΦ)
  rw [Measure.restrict_congr_set h2] at h4
  rw [Measure.map_apply_of_aemeasurable (mg.mono_ac hac) mB, withDensity_apply₀ G (hN2.mono_ac Measure.absolutelyContinuous_restrict),
    withDensity_apply _ mB]
  -- the left side
  have e1 : ∫⁻ X in (fun X => S.obs D C (Sys.upd k p X)) ⁻¹' B, G X ∂P.restrict N = ∫⁻ X in S.past D C,
      (C.wTest p S.L D ×ˢ C.mTest S.L D true false).indicator (M := ℝ≥0∞) (fun z => B.indicator 1 (C.middle S.L D false (X.past 0).1,
        (C.observe p S.L D z).1) * Φ (X.past 0, C.observe p S.L D z)) ((X 0).walks p k, X.old 1) ∂P := by
    rw [Measure.restrict_restrict₀ (hN2.mono_ac Measure.absolutelyContinuous_restrict), ← lintegral_indicator₀ (hN2.inter hNn),
      ← lintegral_indicator₀ hp0]
    refine lintegral_congr fun X => ?_
    by_cases a : X ∈ S.past D C
    · rw [indicator_of_mem a]
      by_cases b : ((X 0).walks p k, X.old 1) ∈ C.wTest p S.L D ×ˢ C.mTest S.L D true false
      · rw [indicator_of_mem b]
        by_cases c : S.obs D C (Sys.upd k p X) ∈ B
        · rw [indicator_of_mem (show X ∈ (fun X => S.obs D C (Sys.upd k p X)) ⁻¹' B ∩ N from ⟨c, a, (fit_iff S a).2 b⟩)]
          have : B.indicator (1 : Update → ℝ≥0∞) (S.obs D C (Sys.upd k p X)) = 1 := indicator_of_mem c _
          exact ((congrArg (· * G X) this).trans (one_mul _)).symm
        · rw [indicator_of_notMem (fun h => c h.1)]
          have : B.indicator (1 : Update → ℝ≥0∞) (S.obs D C (Sys.upd k p X)) = 0 := indicator_of_notMem c _
          exact ((congrArg (· * G X) this).trans (zero_mul _)).symm
      · rw [indicator_of_notMem b, indicator_of_notMem (fun h => b ((fit_iff S a).1 h.2.2))]
    · rw [indicator_of_notMem a, indicator_of_notMem (fun h => a h.2.1)]
  rw [e1]
  refine h4.trans ?_
  -- the right side
  have mfE := meas_fE S hC hD mΦ
  have mN := meas_Nn S hC hD mΦ κ
  have mt : Measurable fun q : (Curve × Pst) × Output => B.indicator (1 : Update → ℝ≥0∞) (q.1.1, q.2) * fE S C D Φ (q.1.2, q.2) :=
    ((measurable_one.indicator mB).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (mfE.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have mh : Measurable fun q : Curve × Pst => ∫⁻ z, B.indicator (1 : Update → ℝ≥0∞) (q.1, z) * fE S C D Φ (q.2, z) ∂rK (S.F C D) (ff S hC hD) q.1 :=
    mt.lintegral_kernel_prod_right' (κ := (rK (S.F C D) (ff S hC hD)).comap (Prod.fst : Curve × Pst → Curve) measurable_fst)
  have e2 := h3 _ mh
  simp only [rK_eq] at e2
  refine Eq.trans ?_ (e2.trans ?_)
  · refine lintegral_congr fun X => lintegral_congr fun z => ?_
    have mo : Measurable fun r => Φ (X.past 0, (z, r)) := mΦ.comp (measurable_prodMk_left.comp measurable_prodMk_left)
    exact lintegral_const_mul (B.indicator (1 : Update → ℝ≥0∞) (C.middle S.L D false (X.old 0), z)) mo
  · have mi : Measurable (B.indicator (Nn S C D Φ κ)) := mN.indicator mB
    rw [← lintegral_indicator mB]
    refine Eq.trans (lintegral_congr fun x => ?_) (lint_ref' (ff S hC hD) (μ := S.inp P D C) mi).symm
    have hsf : SFinite ((S.F C D).reference x) := by rw [← rK_eq (ff S hC hD)]; infer_instance
    have mx : Measurable fun q : Pst × Output => B.indicator (1 : Update → ℝ≥0∞) (x, q.2) * fE S C D Φ (q.1, q.2) :=
      mt.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    rw [lintegral_lintegral_swap (f := fun (y : Pst) (z : Output) => B.indicator (1 : Update → ℝ≥0∞) (x, z) * fE S C D Φ (y, z)) mx.aemeasurable]
    refine lintegral_congr fun z => ?_
    show ∫⁻ y, B.indicator (1 : Update → ℝ≥0∞) (x, z) * fE S C D Φ (y, z) ∂κ x = _
    have my : Measurable fun y : Pst => fE S C D Φ (y, z) := mfE.comp measurable_prodMk_right
    rw [lintegral_const_mul _ my]
    by_cases h : ((x, z) : Update) ∈ B
    · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, one_mul]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]

end IGBlueprint.Lib.N12_2Fin.Osc
