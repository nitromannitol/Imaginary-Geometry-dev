import IGBlueprint.Lib.N12_2FinCor

/-!
# Node 12.2: the comparison law on one copy

`ref_int`: integrals against the reference law. `mass_bd`: the mass of the ends. `rho_good`: the middle given its record.
`den_bd`: the density `den` is bounded above and below.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile} (S : Sys k p) {C : Copy S.A} (hC : C.compatible) {D : ℝ} (hD : Adm S D)

/-- The law of the records of the middles under `Q`. -/
def cQ (D : ℝ) (C : Copy S.A) : Measure Curve := ((p.Q k).restrict (C.mTest S.L D false false)).map (C.middle S.L D false)

theorem inp_int (P : Measure Chain) (C : Copy S.A) (D : ℝ) {f : Curve → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂S.inp P D C = ∫⁻ X in S.past D C, f (C.middle S.L D false (X.old 0)) ∂P :=
  lintegral_map hf ((meas_middle S C D false).comp (measurable_old 0))

theorem broad_of_longer (C : Copy S.A) (D : ℝ) (out : Bool) : C.mTest S.L D out true ⊆ C.mTest S.L D out false := fun _ hx =>
  ⟨hx.1, fun e => (((S.av e).1 _).2.2.2.2.2.2 rfl).2.2.2 _ (hx.2 e)⟩

include hC hD

theorem ref_int (P : Measure Chain) {f : Update → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂S.ref P D C = ∫⁻ X in S.past D C, ∫⁻ z, f (C.middle S.L D false (X.old 0), z)
      ∂(S.F C D).reference (C.middle S.L D false (X.old 0)) ∂P := by
  have h1 := lint_ref' (ff S hC hD) (μ := S.inp P D C) hf
  refine h1.trans (inp_int S P C D ?_)
  have h2 : Measurable fun x => ∫⁻ y, f (x, y) ∂rK (S.F C D) (ff S hC hD) x := hf.lintegral_kernel_prod_right'
  simpa only [rK_eq] using h2

/-- The mass of the ends is bounded above and, for the longer label, below. -/
theorem mass_bd {x : Curve} (hx : x ∈ C.mTest S.L D false false) :
    ∀ᵐ z ∂(S.F C D).reference (C.middle S.L D false x),
      (S.F C D).outer (C.middle S.L D false x) (C.missing S.L D false x) z univ ≤ ENNReal.ofReal S.M ∧
      (x ∈ C.mTest S.L D false true →
        ENNReal.ofReal (1 / S.M) ≤ (S.F C D).outer (C.middle S.L D false x) (C.missing S.L D false x) z univ) := by
  obtain ⟨-, -, h3, h4⟩ := (spl S hC hD).2.2 x hx
  filter_upwards [h3] with z hz
  have hf := (ff S hC hD).2.2.2.2.2 (C.middle S.L D false x) (C.missing S.L D false x) z
  obtain ⟨h5, h6⟩ := h4 z hz
  refine ⟨?_, fun h => ?_⟩
  · rw [← ENNReal.ofReal_toReal (measure_ne_top ((S.F C D).outer _ _ z) univ)]
    exact ENNReal.ofReal_le_ofReal h5
  · rw [← ENNReal.ofReal_toReal (measure_ne_top ((S.F C D).outer _ _ z) univ)]
    exact ENNReal.ofReal_le_ofReal (h6 h)

omit hC hD in
theorem rho_eq (hQ : IsProbabilityMeasure (p.Q k)) :
    S.rho D C = condDistrib id (C.middle S.L D false) ((p.Q k).restrict (C.mTest S.L D false false)) := by
  unfold Sys.rho
  have h : IsFiniteMeasure ((p.Q k).restrict (C.mTest S.L D false false)) := inferInstance
  exact dite_eq_left h

/-- **The middle given its record.** -/
theorem rho_good (hQ : IsProbabilityMeasure (p.Q k)) :
    IsMarkovKernel (S.rho D C) ∧ cQ S D C ⊗ₘ S.rho D C =
        ((p.Q k).restrict (C.mTest S.L D false false)).map (fun x => (C.middle S.L D false x, x)) ∧
      ∀ᵐ X ∂cQ S D C, (∀ᵐ x ∂S.rho D C X, x ∈ C.mTest S.L D false false ∧ C.middle S.L D false x = X) ∧
        ENNReal.ofReal (1 / S.M) ≤ S.rho D C X (C.mTest S.L D false true) := by
  set μ := (p.Q k).restrict (C.mTest S.L D false false) with hμ
  have mm := meas_middle S C D false
  have e1 := rho_eq S (C := C) (D := D) hQ
  have hmk : IsMarkovKernel (S.rho D C) := by rw [e1]; infer_instance
  have e2 : cQ S D C ⊗ₘ S.rho D C = μ.map fun x => (C.middle S.L D false x, x) := by
    rw [e1]; exact compProd_map_condDistrib mm.aemeasurable aemeasurable_id
  have : IsFiniteMeasure (cQ S D C) := by unfold cQ; infer_instance
  refine ⟨hmk, e2, ?_⟩
  have h1 : ∀ᵐ X ∂cQ S D C, ∀ᵐ x ∂S.rho D C X, x ∈ C.mTest S.L D false false ∧ C.middle S.L D false x = X := by
    have hs : MeasurableSet {q : Curve × Curve | q.2 ∈ C.mTest S.L D false false ∧ C.middle S.L D false q.2 = q.1} :=
      (measurable_snd (ms S hC hD _ _)).inter (measurableSet_eq_fun (mm.comp measurable_snd) measurable_fst)
    refine (Measure.ae_compProd_iff hs).1 ?_
    rw [e2]
    refine (ae_map_iff (mm.prodMk measurable_id).aemeasurable hs).2 ?_
    exact (ae_restrict_mem (ms S hC hD _ _)).mono fun x hx => ⟨hx, rfl⟩
  have h2 : ∀ᵐ X ∂cQ S D C, ENNReal.ofReal (1 / S.M) ≤ S.rho D C X (C.mTest S.L D false true) := by
    obtain ⟨⟨K, hK, h3⟩, -⟩ := (S.split C hC D hD.1 hD.2).2 false
    obtain ⟨κ, hκ, h4, h5⟩ := N1_1.map_pair_eq_compProd hK
    have h6 : S.rho D C =ᵐ[cQ S D C] κ := by
      rw [e1]
      exact condDistrib_ae_eq_of_measure_eq_compProd mm.aemeasurable aemeasurable_id h5
    filter_upwards [h3, h4, h6] with X a b c
    rw [c, ← ENNReal.ofReal_toReal (measure_ne_top (κ X) _), b]
    exact ENNReal.ofReal_le_ofReal a
  exact h1.and h2

theorem meas_den (hQ : IsProbabilityMeasure (p.Q k)) : Measurable (S.den D C) := by
  have := (rho_good S hC hD hQ).1
  have h1 : Measurable fun q : Update × Curve => (S.F C D).outer q.1.1 (C.missing S.L D false q.2) q.1.2 univ :=
    ((oK _ (ff S hC hD)).measurable_coe .univ).comp ((measurable_fst.comp measurable_fst).prodMk
      (((meas_missing S C D false).comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
  exact h1.lintegral_kernel_prod_right' (κ := (S.rho D C).comap (Prod.fst : Update → Curve) measurable_fst)

/-- **The density is bounded**, for almost all records of middles. -/
theorem den_bd' (hQ : IsProbabilityMeasure (p.Q k)) : ∀ᵐ X ∂cQ S D C, ∀ᵐ z ∂(S.F C D).reference X,
    ENNReal.ofReal (1 / S.M ^ 2) ≤ S.den D C (X, z) ∧ S.den D C (X, z) ≤ ENNReal.ofReal S.M := by
  obtain ⟨i1, -, h⟩ := rho_good S hC hD hQ
  have hM : 0 < S.M := one_pos.trans_le S.hM
  filter_upwards [h] with X ⟨h1, h2⟩
  have mo : Measurable fun q : Curve × Output => (S.F C D).outer X (C.missing S.L D false q.1) q.2 univ :=
    ((oK _ (ff S hC hD)).measurable_coe .univ).comp (measurable_const.prodMk
      (((meas_missing S C D false).comp measurable_fst).prodMk measurable_snd))
  have h3 : ∀ᵐ x ∂S.rho D C X, ∀ᵐ z ∂(S.F C D).reference X,
      (S.F C D).outer X (C.missing S.L D false x) z univ ≤ ENNReal.ofReal S.M ∧
        (x ∈ C.mTest S.L D false true → ENNReal.ofReal (1 / S.M) ≤ (S.F C D).outer X (C.missing S.L D false x) z univ) := by
    filter_upwards [h1] with x ⟨a, b⟩
    have := mass_bd S hC hD a
    rwa [b] at this
  have hsf : SFinite ((S.F C D).reference X) := by rw [← rK_eq (ff S hC hD)]; infer_instance
  have h4 := (Measure.ae_ae_comm (p := fun x z => (S.F C D).outer X (C.missing S.L D false x) z univ ≤ ENNReal.ofReal S.M ∧
        (x ∈ C.mTest S.L D false true → ENNReal.ofReal (1 / S.M) ≤ (S.F C D).outer X (C.missing S.L D false x) z univ)) (by
    refine (measurableSet_le mo measurable_const).inter ?_
    have h5 : MeasurableSet {q : Curve × Output | q.1 ∈ C.mTest S.L D false true} := measurable_fst (ms S hC hD _ _)
    have h6 := h5.compl.union (measurableSet_le (measurable_const (a := ENNReal.ofReal (1 / S.M))) mo)
    exact h6.congr (Set.ext fun q => imp_iff_not_or.symm))).1 h3
  filter_upwards [h4] with z hz
  constructor
  · calc ENNReal.ofReal (1 / S.M ^ 2) = ENNReal.ofReal (1 / S.M) * ENNReal.ofReal (1 / S.M) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
      _ ≤ ENNReal.ofReal (1 / S.M) * S.rho D C X (C.mTest S.L D false true) := mul_le_mul' le_rfl h2
      _ = ∫⁻ x in C.mTest S.L D false true, ENNReal.ofReal (1 / S.M) ∂S.rho D C X := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in C.mTest S.L D false true, (S.F C D).outer X (C.missing S.L D false x) z univ ∂S.rho D C X := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem (ms S hC hD _ _)] with x a b using a.2 b
      _ ≤ _ := setLIntegral_le_lintegral _ _
  · calc S.den D C (X, z) ≤ ∫⁻ _, ENNReal.ofReal S.M ∂S.rho D C X := lintegral_mono_ae (hz.mono fun x hx => hx.1)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end IGBlueprint.Lib.N12_2Fin
