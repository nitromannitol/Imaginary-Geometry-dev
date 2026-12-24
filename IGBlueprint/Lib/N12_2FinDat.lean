import IGBlueprint.Lib.N12_2FinGam
import IGBlueprint.Lib.N12_2FinMes

/-!
# Node 12.2: the step `DataStep`

`q_sym`: the comparison law is a density in the first record against a symmetric law. `dom_of`: the law of the records is bounded by it.
`dataStep : BalStep k p → DataStep S`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

theorem meas_flip (S : Sys k p) : Measurable S.flip :=
  ((measurable_of_countable turn).comp measurable_fst).prodMk (measurable_swapU.comp measurable_snd)

theorem meas_vtx (S : Sys k p) : Measurable S.vtx :=
  ((measurable_of_countable fun C : Copy S.A => (C.i, C.x)).comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)

/-- The first record alone depends on the first labels only. -/
theorem same_inp (S : Sys k p) (P : Measure Chain) (D : ℝ) {C C' : Copy S.A} (h : (C.i, C.x) = (C'.i, C'.x)) :
    S.inp P D C = S.inp P D C' ∧ cQ S D C = cQ S D C' ∧ idx C = idx C' := by
  obtain ⟨i, l, j, x, y⟩ := C
  obtain ⟨i', l', j', x', y'⟩ := C'
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

/-- The density in the first record. -/
def dns (S : Sys k p) (P : Measure Chain) (D : ℝ) (e : (((e : End) → Fin (S.A e).m) × (End → ℕ)) × Curve) : ℝ≥0∞ :=
  if h : ∃ C : Copy S.A, (C.i, C.x) = e.1 then
    ENNReal.ofReal (Real.exp (-idx h.choose)) * (S.inp P D h.choose).rnDeriv (cQ S D h.choose) e.2 else 0

theorem dns_eq (S : Sys k p) (P : Measure Chain) (D : ℝ) (C : Copy S.A) (x : Curve) :
    dns S P D ((C.i, C.x), x) = ENNReal.ofReal (Real.exp (-idx C)) * (S.inp P D C).rnDeriv (cQ S D C) x := by
  have h : ∃ C' : Copy S.A, (C'.i, C'.x) = (C.i, C.x) := ⟨C, rfl⟩
  obtain ⟨h1, h2, h3⟩ := same_inp S P D h.choose_spec
  unfold dns
  rw [dite_eq_left h, h1, h2, h3]

theorem meas_dns (S : Sys k p) (P : Measure Chain) (D : ℝ) : Measurable (dns S P D) := by
  have := finite_end
  refine measurable_from_prod_countable_right fun e => ?_
  by_cases h : ∃ C : Copy S.A, (C.i, C.x) = e
  · obtain ⟨C, rfl⟩ := h
    simp only [dns_eq]
    exact (Measure.measurable_rnDeriv _ _).const_mul _
  · have h1 : ∀ x, dns S P D (e, x) = 0 := fun x => by unfold dns; exact dite_eq_right h
    simp only [h1]; exact measurable_const

theorem joint_dens {F : Factors} (hF : F.finite) {μ : Measure Curve} {r : Curve → ℝ≥0∞} (hr : Measurable r) :
    joint (μ.withDensity r) F.reference = (joint μ F.reference).withDensity (r ∘ Prod.fst) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h1 : Measurable fun x => ∫⁻ y, f (x, y) ∂F.reference x := by
    have := hf.lintegral_kernel_prod_right' (κ := rK F hF)
    simpa only [rK_eq] using this
  have h2 : Measurable (r ∘ (Prod.fst : Curve × Output → Curve)) := hr.comp measurable_fst
  rw [lintegral_withDensity_eq_lintegral_mul _ h2 hf, lint_ref' hF hf, lint_ref' hF (h2.mul hf),
    lintegral_withDensity_eq_lintegral_mul _ hr h1]
  refine lintegral_congr fun x => ?_
  exact (lintegral_const_mul _ (hf.comp measurable_prodMk_left)).symm

variable (S : Sys k p) {D : ℝ} (hD : Adm S D) (hk : ordinary k) (hp : p.valid) (hw : p.one = none)
include hD hk hp hw

theorem one_dens {P : Measure Chain} (hP : StripChain p k P) {C : Copy S.A} (hC : C.compatible) :
    (S.qOne P D C).map (Prod.mk C) = ((Gam S D C).map (Prod.mk C)).withDensity (dns S P D ∘ S.vtx) := by
  have hQ := prob_Q hk hp hw
  have := hP.1
  have h1 : IsFiniteMeasure (cQ S D C) := by unfold cQ; infer_instance
  have h2 : IsFiniteMeasure (S.inp P D C) := by unfold Sys.inp; infer_instance
  have hF := ff S hC hD
  have md := meas_den S hC hD hQ
  have mr := Measure.measurable_rnDeriv (S.inp P D C) (cQ S D C)
  have mr' : Measurable ((S.inp P D C).rnDeriv (cQ S D C) ∘ (Prod.fst : Update → Curve)) := mr.comp measurable_fst
  have e1 : S.ref P D C = (joint (cQ S D C) (S.F C D).reference).withDensity ((S.inp P D C).rnDeriv (cQ S D C) ∘ Prod.fst) := by
    rw [← joint_dens hF mr, Measure.withDensity_rnDeriv_eq _ _ (inp_ac S hC hD hk hp hw hP)]; rfl
  have mk : Measurable (Prod.mk C : Update → Copy S.A × Update) := measurable_prodMk_left
  have mf : Measurable (dns S P D ∘ S.vtx) := (meas_dns S P D).comp (meas_vtx S)
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply mk hB, withDensity_apply _ hB, setLIntegral_map hB mf mk]
  have e2 : S.qOne P D C = (Gam S D C).withDensity (fun u => dns S P D (S.vtx (C, u))) := by
    unfold Sys.qOne Gam
    rw [e1, ← withDensity_mul _ mr' (md.const_mul _), ← withDensity_mul _ md (g := fun u => dns S P D (S.vtx (C, u))) (mf.comp mk)]
    congr 1
    funext u
    show (S.inp P D C).rnDeriv (cQ S D C) u.1 * (_ * S.den D C u) = S.den D C u * dns S P D ((C.i, C.x), u.1)
    rw [dns_eq]; ring
  rw [e2, withDensity_apply _ (mk hB)]; rfl

/-- **The comparison law is a density in the first record against a symmetric law.** -/
theorem q_sym (hB : BalStep k p) {P : Measure Chain} (hP : StripChain p k P) :
    ∃ (Γ : Measure (Copy S.A × Update)) (f : (((e : End) → Fin (S.A e).m) × (End → ℕ)) × Curve → ℝ≥0∞),
      Γ.map S.flip = Γ ∧ Measurable f ∧ S.qLaw P D = Γ.withDensity (f ∘ S.vtx) := by
  refine ⟨Measure.sum fun C : {C : Copy S.A // C.compatible} => (Gam S D C.1).map (Prod.mk C.1), dns S P D, ?_, meas_dns S P D, ?_⟩
  · have mk : ∀ C : Copy S.A, Measurable (Prod.mk C : Update → Copy S.A × Update) := fun C => measurable_prodMk_left
    set σ : {C : Copy S.A // C.compatible} ≃ {C : Copy S.A // C.compatible} :=
      ⟨fun C => ⟨turn C.1, compat_turn C.2⟩, fun C => ⟨turn C.1, compat_turn C.2⟩, fun C => rfl, fun C => rfl⟩ with hσ
    refine Measure.ext fun B hB' => ?_
    rw [Measure.map_apply (meas_flip S) hB', Measure.sum_apply _ (meas_flip S hB'), Measure.sum_apply _ hB']
    rw [← σ.tsum_eq]
    refine tsum_congr fun C => ?_
    have e1 := gam_turn S (compat_turn C.2) hD hk hp hw hB
    rw [turn_turn] at e1
    rw [Measure.map_apply (mk _) (meas_flip S hB'), Measure.map_apply (mk _) hB', ← e1, Measure.map_apply measurable_swapU (mk _ hB')]
    rfl
  · rw [withDensity_sum]
    unfold Sys.qLaw
    congr 1
    exact funext fun C => one_dens S hD hk hp hw hP C.2

theorem q_mass {P : Measure Chain} (hP : StripChain p k P) : S.qLaw P D univ ≤ ENNReal.ofReal (S.M ^ 2) * Wt S := by
  have hM : 0 < S.M := one_pos.trans_le S.hM
  have := hP.1
  rw [qLaw_apply S P D .univ, mul_comm, Wt, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun C => (q_le S C.2 hD hk hp hw hP .univ).trans (mul_le_mul' le_rfl ?_)
  rw [pow_two, ENNReal.ofReal_mul hM.le]
  exact mul_le_mul' le_rfl ((ref_le S C.2 hD hk hp hw hP .univ).trans (mul_le_of_le_one_right' prob_le_one))

/-- **The law of the records is bounded by the comparison law.** -/
theorem dom_of [Nonempty (Copy S.A)] {A : Measure Update} {P : Measure Chain} (hP : ChainOf k p A P)
    (ha : AEMeasurable (fun X => (S.pick D X, S.obs D (S.pick D X) (Sys.upd k p X))) P)
    (hs : ∀ᵐ X ∂P, (S.pick D X).compatible ∧ Sys.upd k p X ∈ S.fit D (S.pick D X) ∧ X ∈ S.past D (S.pick D X)) :
    S.aLaw P D ≤ (S.qLaw P D).withDensity fun z => ENNReal.ofReal (S.M ^ 3 * Real.exp (idx z.1)) := by
  have hM : 0 < S.M := one_pos.trans_le S.hM
  have mk : ∀ C : Copy S.A, Measurable (Prod.mk C : Update → Copy S.A × Update) := fun C => measurable_prodMk_left
  have mw : Measurable fun z : Copy S.A × Update => ENNReal.ofReal (S.M ^ 3 * Real.exp (idx z.1)) :=
    (measurable_of_countable fun C : Copy S.A => ENNReal.ofReal (S.M ^ 3 * Real.exp (idx C))).comp measurable_fst
  refine Measure.le_iff.2 fun B hB => ?_
  rw [Sys.aLaw, Measure.map_apply_of_aemeasurable ha hB]
  unfold Sys.qLaw
  rw [withDensity_sum, Measure.sum_apply _ hB]
  calc _ ≤ P (⋃ C : {C : Copy S.A // C.compatible}, {X | X ∈ S.past D C.1 ∧ Sys.upd k p X ∈ S.fit D C.1 ∧
          S.obs D C.1 (Sys.upd k p X) ∈ Prod.mk C.1 ⁻¹' B}) := by
        refine measure_mono_ae ?_
        filter_upwards [hs] with X ⟨h1, h2, h3⟩ hX
        exact mem_iUnion.2 ⟨⟨S.pick D X, h1⟩, h3, h2, hX⟩
    _ ≤ ∑' C : {C : Copy S.A // C.compatible}, Ev S P D C.1 (Prod.mk C.1 ⁻¹' B) := measure_iUnion_le _
    _ ≤ _ := ENNReal.tsum_le_tsum fun C => ?_
  rw [withDensity_apply _ hB, setLIntegral_map hB mw (mk _)]
  show _ ≤ ∫⁻ _ in Prod.mk C.1 ⁻¹' B, ENNReal.ofReal (S.M ^ 3 * Real.exp (idx C.1)) ∂S.qOne P D C.1
  rw [setLIntegral_const]
  refine (up_le S C.2 hD hk hp hw hP.1 (mk _ hB)).trans ((mul_le_mul' le_rfl (le_q S C.2 hD hk hp hw hP.1 (mk _ hB))).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hM.le]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_rfl
  show S.M * (S.M ^ 2 * Real.exp (idx C.1)) = S.M ^ 3 * Real.exp (idx C.1)
  ring

omit hD in
/-- **The step `DataStep`** from the symmetry of the reference step. -/
theorem dataStep (hB : BalStep k p) : DataStep S := by
  intro hne A P hP
  obtain ⟨C, c, D₁, hC, hc, h1⟩ := rel_all hk hp hw S
  obtain ⟨D₂, h2⟩ := adm_ev S
  obtain ⟨D₃, h3⟩ := selStep hk hp hw S A P hP
  have hM : 0 < S.M := one_pos.trans_le S.hM
  set K := max (2 * C) (max (S.M ^ 3) (S.M ^ 2 * (Wt S).toReal)) with hK
  refine ⟨K, c / 2, max D₁ (max D₂ D₃), lt_max_of_lt_left (by positivity), by positivity, fun D hD => ?_⟩
  have hD1 := (le_max_left _ _).trans hD
  have hA := h2 D (((le_max_left _ _).trans (le_max_right _ _)).trans hD)
  have hs := h3 D (((le_max_right _ _).trans (le_max_right _ _)).trans hD)
  have hr := fun e => h1 D hD1 P hP.1 e true
  have ha := data_aem (S := S) (D := D) (fun e => (hr e).1) hP.2.1
  have := hP.1.1
  refine ⟨ha, ?_⟩
  constructor
  · exact (Measure.isProbabilityMeasure_map_iff ha).2 this
  · exact meas_flip S
  · exact fun z => rfl
  · exact meas_vtx S
  · exact (measurable_of_countable fun C : Copy S.A => idx C).comp measurable_fst
  · refine (q_mass S hA hk hp hw hP.1).trans ?_
    conv_lhs => rw [← ENNReal.ofReal_toReal (wt_fin S), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))
  · refine (dom_of S hA hk hp hw hP ha (pick_ok hs)).trans (withDensity_mono (.of_forall fun z => ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
  · intro n
    refine (tail_of hP hC hr (pick_fit hs) n).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · exact law_of hP (fun e => (hr e).1) (pick_fit hs)
  · exact q_sym S hA hk hp hw hB hP.1

end IGBlueprint.Lib.N12_2Fin
