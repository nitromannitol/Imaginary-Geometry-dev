import IGBlueprint.Lib.N12_2FinDen

/-!
# Node 12.2: the inputs on the longer label

`past_ae`: the event `past` is given by the past. `inp_ac`: the records of the inputs have a density with respect to those of `Q`.
`base_eq`: the law of the records of an update which fits a copy. `up_le`, `ref_le`: the two comparisons with the reference law.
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
  (hk : ordinary k) (hp : p.valid) (hw : p.one = none) {P : Measure Chain} (hP : StripChain p k P)
include hC hD hk hp hP

theorem past_ae : ∃ E : Set Pst, MeasurableSet E ∧ (∀ y ∈ E, y.1 ∈ C.mTest S.L D false true) ∧
    ((fun X : Chain => X.past 0) ⁻¹' E : Set Chain) =ᵐ[P] S.past D C := by
  have hPp := hP.1
  have hWr : ∃ φ : StripRow → Walks, Measurable φ ∧ ∀ᵐ X ∂P, (X (-1)).walks p k = φ (X (-1)) := by
    obtain ⟨F, hFm, hF⟩ := N13_4Fin.exists_fresh hk hp
    have mo := (measurable_old (-1)).aemeasurable (μ := P)
    have h2 : IsProbabilityMeasure (P.map fun X => X.old (-1)) := (Measure.isProbabilityMeasure_map_iff mo).2 hPp
    have h4 := N13_4Fin.walks_aem hk hp hF ((ae_map_iff mo N9_4Fin.measurableSet_middle).2 (hP.2 (-1)).2.1)
    rw [← row_law hP hF (-1)] at h4
    exact ⟨h4.mk _, h4.measurable_mk, ae_of_ae_map (measurable_pi_apply (-1 : ℤ)).aemeasurable h4.ae_eq_mk⟩
  obtain ⟨φ, mφ, hφ⟩ := hWr
  refine ⟨{y | y.1 ∈ C.mTest S.L D false true} ∩ ⋃ C' : {C' : Copy S.A // C'.compatible ∧ C'.j = C.i ∧ C'.y = C.x},
    {y : Pst | φ (y.2 0) ∈ C'.1.wTest p S.L D}, ?_, fun y hy => hy.1, ?_⟩
  · refine (measurable_fst (ms S hC hD _ _)).inter (MeasurableSet.iUnion fun C' => ?_)
    exact (mφ.comp ((measurable_pi_apply 0).comp measurable_snd)) (ws S C'.2.1 hD)
  · filter_upwards [hφ] with X hX
    have e : (X.past 0).2 0 = X (-1) := by show X (0 - 1 - ((0 : ℕ) : ℤ)) = _; norm_num
    refine propext ?_
    show (X.old 0 ∈ C.mTest S.L D false true ∧ (X.past 0) ∈ ⋃ C' : {C' : Copy S.A // C'.compatible ∧ C'.j = C.i ∧ C'.y = C.x},
      {y : Pst | φ (y.2 0) ∈ C'.1.wTest p S.L D}) ↔ _
    rw [mem_iUnion]
    simp only [mem_ofPred_eq, e, ← hX]
    exact and_congr_right fun _ => ⟨fun ⟨C', h⟩ => ⟨C'.1, C'.2.1, C'.2.2.1, C'.2.2.2, h⟩, fun ⟨C', a, b, c, h⟩ => ⟨⟨C', a, b, c⟩, h⟩⟩

theorem past_null : NullMeasurableSet (S.past D C) P := by
  obtain ⟨E, h1, -, h2⟩ := past_ae S hC hD hk hp hP
  exact (measurable_past 0 h1).nullMeasurableSet.congr h2

include hw

/-- **The records of the inputs are absolutely continuous.** -/
theorem inp_ac : S.inp P D C ≪ cQ S D C := by
  have hPp := hP.1
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  have mm := meas_middle S C D false
  have mmo : Measurable fun X : Chain => C.middle S.L D false (X.old 0) := mm.comp (measurable_old 0)
  unfold Sys.inp
  rw [Measure.map_apply mmo hN]
  obtain ⟨κ, hκ, e, c⟩ := red_ker hk hp hw hP (-1)
  have key : ∀ C' : {C' : Copy S.A // C'.compatible ∧ C'.j = C.i ∧ C'.y = C.x}, ∀ᵐ X ∂P,
      (X (-1)).walks p k ∈ C'.1.wTest p S.L D → X.old 0 ∉ C.mTest S.L D false false ∩ C.middle S.L D false ⁻¹' N := by
    rintro ⟨C', hC', h1, h2⟩
    have mB := (ms S hC hD false false).inter (mm hN)
    have h3 := (c.ae_iff (N := {q : (Pst × Walks) × Curve | q.1.2 ∈ C'.wTest p S.L D →
      q.2 ∉ C.mTest S.L D false false ∩ C.middle S.L D false ⁻¹' N}) (by
        have m1 : Measurable fun q : (Pst × Walks) × Curve => q.1.2 := measurable_snd.comp measurable_fst
        have m2 : Measurable fun q : (Pst × Walks) × Curve => q.2 := measurable_snd
        have h4 := (m1 (ws S hC' hD)).compl.union (m2 mB).compl
        exact h4.congr (Set.ext fun q => imp_iff_not_or.symm))).2 ?_
    · exact h3
    · filter_upwards [ae_of_ae_map (walks_row hk hp hP (-1)) e] with X hX
      show ∀ᵐ y ∂κ ((X (-1)).walks p k), (X (-1)).walks p k ∈ C'.wTest p S.L D → _
      by_cases hW : (X (-1)).walks p k ∈ C'.wTest p S.L D
      · rw [hX]
        have h5 := ((S.split C' hC' D hD.1 hD.2).2 true).2 _ hW
        have e1 : C'.mTest S.L D true false = C.mTest S.L D false false := by
          obtain ⟨i', l', j', x', y'⟩ := C'; obtain ⟨i, l, j, x, y⟩ := C
          simp only at h1 h2; subst h1 h2; rfl
        have e2 : C'.middle S.L D true = C.middle S.L D false := by
          obtain ⟨i', l', j', x', y'⟩ := C'; obtain ⟨i, l, j, x, y⟩ := C
          simp only at h1 h2; subst h1 h2; rfl
        rw [e1, e2] at h5
        have h6 := h5 h0
        rw [Measure.map_apply mm hN, Measure.restrict_apply (mm hN), inter_comm] at h6
        exact (measure_eq_zero_iff_ae_notMem.1 h6).mono fun y hy _ => hy
      · exact .of_forall fun y h => absurd h hW
  have h7 : ∀ᵐ X ∂P, X ∈ S.past D C → C.middle S.L D false (X.old 0) ∉ N := by
    filter_upwards [ae_all_iff.2 key] with X hX hXp hXN
    obtain ⟨a, C', b1, b2, b3, b4⟩ := hXp
    exact hX ⟨C', b1, b2, b3⟩ b4 ⟨broad_of_longer S C D _ a, hXN⟩
  have h8 : ∀ᵐ X ∂P.restrict (S.past D C), C.middle S.L D false (X.old 0) ∉ N :=
    (ae_restrict_iff'₀ (past_null S hC hD hk hp hP)).2 h7
  exact measure_eq_zero_iff_ae_notMem.2 h8

/-- The event that the input is long and the update fits. -/
def Ev (P : Measure Chain) (D : ℝ) (C : Copy S.A) (G : Set Update) : ℝ≥0∞ :=
  P {X | X ∈ S.past D C ∧ Sys.upd k p X ∈ S.fit D C ∧ S.obs D C (Sys.upd k p X) ∈ G}

omit hC hD hk hp hw hP in
theorem fit_iff {D : ℝ} {C : Copy S.A} {X : Chain} (h : X ∈ S.past D C) : Sys.upd k p X ∈ S.fit D C ↔
    ((X 0).walks p k, X.old 1) ∈ C.wTest p S.L D ×ˢ C.mTest S.L D true false :=
  ⟨fun h => h.2, fun h' => ⟨broad_of_longer S C D _ h.1, h'⟩⟩

/-- **The law of the records of an update which fits.** -/
theorem base_eq {G : Set Update} (hG : MeasurableSet G) : Ev S P D C G =
    ∫⁻ X in S.past D C, ∫⁻ z, G.indicator 1 (C.middle S.L D false (X.old 0), z) *
      (S.F C D).outer (C.middle S.L D false (X.old 0)) (C.missing S.L D false (X.old 0)) z univ
        ∂(S.F C D).reference (C.middle S.L D false (X.old 0)) ∂P := by
  obtain ⟨E, h1, h2, h3⟩ := past_ae S hC hD hk hp hP
  have mm := meas_middle S C D false
  have h4 := chain_int S hC hD hk hp hw hP h1 (fun y hy => broad_of_longer S C D _ (h2 y hy))
    (f := fun q => G.indicator 1 (C.middle S.L D false q.1.1, q.2.1))
    ((measurable_one.indicator hG).comp ((mm.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd)))
  rw [Measure.restrict_congr_set h3] at h4
  simp only [lintegral_const] at h4
  refine Eq.trans ?_ h4
  have mU := upd_aem hk hp hP
  have hnull : NullMeasurableSet {X | Sys.upd k p X ∈ S.fit D C ∧ S.obs D C (Sys.upd k p X) ∈ G} P :=
    (mU.nullMeasurableSet_preimage (((ms S hC hD _ _).prod (os S hC hD)))).inter
      (((meas_obs S C D).comp_aemeasurable mU).nullMeasurableSet_preimage hG)
  have h5 : Ev S P D C G = P.restrict (S.past D C) {X | Sys.upd k p X ∈ S.fit D C ∧ S.obs D C (Sys.upd k p X) ∈ G} := by
    rw [Measure.restrict_apply₀ (hnull.mono_ac Measure.absolutelyContinuous_restrict), inter_comm]; rfl
  rw [h5, ← lintegral_indicator_one₀ (hnull.mono_ac Measure.absolutelyContinuous_restrict)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem₀ (past_null S hC hD hk hp hP)] with X hX
  by_cases a : ((X 0).walks p k, X.old 1) ∈ C.wTest p S.L D ×ˢ C.mTest S.L D true false
  · rw [indicator_of_mem a]
    by_cases b : S.obs D C (Sys.upd k p X) ∈ G
    · rw [indicator_of_mem (show X ∈ {X | Sys.upd k p X ∈ S.fit D C ∧ S.obs D C (Sys.upd k p X) ∈ G} from ⟨(fit_iff S hX).2 a, b⟩)]
      exact Eq.symm (indicator_of_mem (s := G) b (1 : Update → ℝ≥0∞))
    · rw [indicator_of_notMem (show X ∉ {X | Sys.upd k p X ∈ S.fit D C ∧ S.obs D C (Sys.upd k p X) ∈ G} from fun h => b h.2)]
      exact Eq.symm (indicator_of_notMem (s := G) b (1 : Update → ℝ≥0∞))
  · rw [indicator_of_notMem a, indicator_of_notMem (fun h => a ((fit_iff S hX).1 h.1))]

/-- The law of the update is bounded by the reference law. -/
theorem up_le {G : Set Update} (hG : MeasurableSet G) : Ev S P D C G ≤ ENNReal.ofReal S.M * S.ref P D C G := by
  rw [base_eq S hC hD hk hp hw hP hG, ← lintegral_indicator_one hG, ref_int S hC hD P (measurable_one.indicator hG),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem₀ (past_null S hC hD hk hp hP)] with X hX
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [mass_bd S hC hD (broad_of_longer S C D _ hX.1)] with z hz
  rw [mul_comm]
  exact mul_le_mul' hz.1 le_rfl

/-- The reference law is bounded by the law of the update. -/
theorem ref_le {G : Set Update} (hG : MeasurableSet G) : S.ref P D C G ≤ ENNReal.ofReal S.M * Ev S P D C G := by
  have hM : 0 < S.M := one_pos.trans_le S.hM
  rw [base_eq S hC hD hk hp hw hP hG, ← lintegral_indicator_one hG, ref_int S hC hD P (measurable_one.indicator hG),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem₀ (past_null S hC hD hk hp hP)] with X hX
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [mass_bd S hC hD (broad_of_longer S C D _ hX.1)] with z hz
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal S.M * ENNReal.ofReal (1 / S.M) := by
    rw [← ENNReal.ofReal_mul hM.le, mul_one_div_cancel hM.ne', ENNReal.ofReal_one]
  calc _ = 1 * G.indicator 1 (C.middle S.L D false (X.old 0), z) := (one_mul _).symm
    _ = ENNReal.ofReal S.M * (G.indicator 1 (C.middle S.L D false (X.old 0), z) * ENNReal.ofReal (1 / S.M)) := by
        nth_rewrite 1 [h1]; ring
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl (hz.2 hX.1))

end IGBlueprint.Lib.N12_2Fin
