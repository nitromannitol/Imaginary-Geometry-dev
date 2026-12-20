import IGBlueprint.Lib.N21_1DiskIntegrand
import IGBlueprint.Lib.N21_1PairStoppedRead
import IGBlueprint.Lib.N21_1RestartShiftEnergy

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg
open InteractingSLE.Sec2.Restart
open InteractingSLE.Sec2.Assembly (enc)

/-- The actual tested integrand for an initially selected test is jointly
measurable through a later stopped observation on its entire past. -/
theorem exists_restartIntegrandRead {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial} (had : Adapted F (fun t ω => (X ω).past t))
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (a : CircleWord) (hG : MeasurableSet[F 0] {ω | radialValidityEvent a.data.length (X ω)})
    {U : Ω → ℝ≥0} (hU : IsStoppingTime F (fun ω => (U ω:WithTop ℝ≥0)))
    {ψ : Ω → DiskTest} (hψ : ∀ z,Measurable[hU.measurableSpace] (fun ω => ψ ω z)) :
    ∃ K : Ω × ℝ → ℝ,Measurable[(hU.measurableSpace).prod inferInstance] K ∧
      ∀ ω u,0  ≤  u → u  ≤  (U ω:ℝ) → K (ω,u)=diskIntegrand a.data.length X (ψ ω) ω u := by
  have hr := measurable_record_atStop hU had hc a
  rw [restartFiltration_zero] at hr
  have hR : Measurable[hU.measurableSpace] (fun ω => (X ω).past (U ω)) := hr.snd.fst
  have hcert := (IsStoppingTime.le_measurableSpace_of_const_le hU (fun ω => (zero_le : (0:WithTop ℝ≥0)  ≤  (U ω:WithTop ℝ≥0)))) _ hG
  letI mU : MeasurableSpace Ω := hU.measurableSpace
  let Y (ω : Ω) := (X ω).past (U ω)
  let K (p : Ω × ℝ) : ℝ := if radialValidityEvent a.data.length (X p.1) ∧ ENNReal.ofReal p.2<(Y p.1).2.2 then
      ∫ z,diskPoissonRead (enc (Y p.1).1,p.2.toNNReal,z)*ψ p.1 z else 0
  have hYm : Measurable Y := hR
  have hψm : Measurable (fun p : Ω × ℂ => ψ p.1 p.2) :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun z ω => ψ ω z) (fun ω => (ψ ω).continuous) hψ).comp measurable_swap
  have hPk : Measurable (fun p : (Ω × ℝ) × ℂ => diskPoissonRead (enc (Y p.1.1).1,p.1.2.toNNReal,p.2)*ψ p.1.1 p.2) := by
    apply Measurable.mul
    · exact measurable_diskPoissonRead.comp (((IGBlueprint.Lib.OneStrong.measurable_enc.comp hYm.fst).comp measurable_fst.fst).prodMk
        ((continuous_real_toNNReal.measurable.comp measurable_fst.snd).prodMk measurable_snd))
    · exact hψm.comp (measurable_fst.fst.prodMk measurable_snd)
  have hKm : Measurable K := by
    unfold K
    exact Measurable.ite ((measurable_fst hcert).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) ((hYm.snd.snd).comp measurable_fst)))
      hPk.stronglyMeasurable.integral_prod_right'.measurable measurable_const
  refine ⟨K,hKm,fun ω u hu hut => ?_⟩
  have htime : u.toNNReal  ≤  U ω := Real.toNNReal_le_iff_le_coe.2 hut
  have hlife := radial_past_life_lt (r := X ω) htime
  have hcoe : ENNReal.ofReal u=(u.toNNReal:ℝ≥0∞) := rfl
  unfold K diskIntegrand Y
  simp only [Prod.fst,Prod.snd,hcoe,hlife]
  split_ifs with h
  · change diskTestPoissonRead (ψ ω) (enc ((X ω).past (U ω)).1,u.toNNReal)=diskTestPoissonRead (ψ ω) (enc (X ω).W,u.toNNReal)
    rw [diskTestPoissonRead_past (hc ω).1 htime,diskTestPoissonRead_eq (hc ω).1]
  · rfl

/-- A test chosen at a stopping time has predictable old-clock block
averages at the maximum of that stop and the grid left endpoint. -/
theorem measurable_restartIntegrand_coef {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial} (had : Adapted F (fun t ω => (X ω).past t))
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (a : CircleWord) (hG : MeasurableSet[F 0] {ω | radialValidityEvent a.data.length (X ω)})
    {T : Ω → ℝ≥0} (hT : IsStoppingTime F (fun ω => (T ω:WithTop ℝ≥0)))
    {ψ : Ω → DiskTest} (hψ : ∀ z,Measurable[hT.measurableSpace] (fun ω => ψ ω z))
    (n j : ℕ) : Measurable[(hT.max (isStoppingTime_const F (gridT n j))).measurableSpace]
      (coef (fun ω => diskIntegrand a.data.length X (ψ ω) ω) n j) := by
  let U (ω : Ω) := max (T ω) (gridT n j)
  have hU := hT.max (isStoppingTime_const F (gridT n j))
  have hTU : hT.measurableSpace  ≤  hU.measurableSpace := IsStoppingTime.measurableSpace_mono hT hU (fun _ => le_max_left _ _)
  obtain ⟨K,hKm,hK⟩ := exists_restartIntegrandRead had hc a hG (U := U) (by simpa only [U,WithTop.coe_max] using hU)
    (ψ := ψ) (fun z => (hψ z).mono hTU le_rfl)
  let I := Ioc (grid n (j-1)) (grid n j)
  letI mU : MeasurableSpace Ω := hU.measurableSpace
  have he : (coef (fun ω => diskIntegrand a.data.length X (ψ ω) ω) n j)=fun ω => (∫ u in I,K (ω,u))/mesh n := by
    funext ω
    unfold coef avgB
    rw [intervalIntegral.integral_of_le (grid_mono n (Nat.sub_le j 1))]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have ht : grid n j ≤ (U ω:ℝ) := NNReal.coe_le_coe.2 (show gridT n j ≤ U ω from le_max_right _ _)
    exact (hK ω u ((grid_nonneg _ _).trans hu.1.le) (hu.2.trans ht)).symm
  rw [he]
  have hm : Measurable fun ω => ∫ u in I,K (ω,u) := by
    have he' : (fun ω => ∫ u in I,K (ω,u))=fun ω => ∫ u,(univ×ˢ I).indicator K (ω,u) := by
      funext ω;rw [← integral_indicator measurableSet_Ioc];apply integral_congr_ae;exact ae_of_all _ fun _ => by simp [indicator_apply,I]
    rw [he']
    exact (hKm.indicator (MeasurableSet.univ.prod measurableSet_Ioc)).stronglyMeasurable.integral_prod_right'.measurable
  exact hm.div_const _

/-- Translating the random test integrand past the stopping time gives
predictable previous-block averages in the restarted filtration. -/
theorem measurable_shiftedRestartIntegrand_coef {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial} (had : Adapted F (fun t ω => (X ω).past t))
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (a : CircleWord) (hG : MeasurableSet[F 0] {ω | radialValidityEvent a.data.length (X ω)})
    {T : Ω → ℝ≥0} (hT : IsStoppingTime F (fun ω => (T ω:WithTop ℝ≥0)))
    {ψ : Ω → DiskTest} (hψ : ∀ z,Measurable[hT.measurableSpace] (fun ω => ψ ω z))
    (n j : ℕ) : Measurable[restartFiltration F T hT (gridT n j)]
      (coef (fun ω u => diskIntegrand a.data.length X (ψ ω) ω ((T ω:ℝ)+u)) n j) := by
  let U (ω : Ω) := T ω+gridT n j
  have hU := isStoppingTime_add_const hT (gridT n j)
  have hTU : hT.measurableSpace ≤ hU.measurableSpace := IsStoppingTime.measurableSpace_mono hT hU (fun ω => WithTop.coe_le_coe.2 le_self_add)
  obtain ⟨K,hKm,hK⟩ := exists_restartIntegrandRead had hc a hG (U := U) hU
    (ψ := ψ) (fun z => (hψ z).mono hTU le_rfl)
  rw [restartFiltration_apply]
  let I := Ioc (grid n (j-1)) (grid n j)
  letI mU : MeasurableSpace Ω := hU.measurableSpace
  have hTm : Measurable T := by
    have h := measurable_clock_at_stop hT
    rw [restartFiltration_zero] at h
    exact h.mono hTU le_rfl
  let K' (p : Ω × ℝ) := K (p.1,(T p.1:ℝ)+p.2)
  have hK'm : Measurable K' := hKm.comp (measurable_fst.prodMk (((NNReal.continuous_coe.measurable.comp hTm).comp measurable_fst).add measurable_snd))
  have he : (coef (fun ω u => diskIntegrand a.data.length X (ψ ω) ω ((T ω:ℝ)+u)) n j)=fun ω => (∫ u in I,K' (ω,u))/mesh n := by
    funext ω
    unfold coef avgB
    rw [intervalIntegral.integral_of_le (grid_mono n (Nat.sub_le j 1))]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have h0 : 0 ≤ (T ω:ℝ)+u := add_nonneg (T ω).2 ((grid_nonneg _ _).trans hu.1.le)
    have ht : (T ω:ℝ)+u ≤ (U ω:ℝ) := by simp only [U,NNReal.coe_add,coe_gridT]; linarith [hu.2]
    exact (hK ω _ h0 ht).symm
  rw [he]
  have hm : Measurable fun ω => ∫ u in I,K' (ω,u) := by
    have he' : (fun ω => ∫ u in I,K' (ω,u))=fun ω => ∫ u,(univ×ˢ I).indicator K' (ω,u) := by
      funext ω;rw [← integral_indicator measurableSet_Ioc];apply integral_congr_ae;exact ae_of_all _ fun _ => by simp [indicator_apply,I]
    rw [he']
    exact (hK'm.indicator (MeasurableSet.univ.prod measurableSet_Ioc)).stronglyMeasurable.integral_prod_right'.measurable
  exact hm.div_const _

/-- Translation to a later finite time preserves half-line square
integrability and only decreases the total energy. -/
theorem restart_memLp_translate {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioi 0))) (T : ℝ≥0) :
    MemLp (fun u => g ((T:ℝ)+u)) 2 (volume.restrict (Ioi 0)) ∧
      (∫ u in Ioi 0,g ((T:ℝ)+u)^2) ≤ ∫ u in Ioi 0,g u^2 := by
  have hp : MeasurePreserving (fun u : ℝ => (T:ℝ)+u) volume volume := measurePreserving_add_left (volume : Measure ℝ) (T:ℝ)
  have he : MeasurableEmbedding (fun u : ℝ => (T:ℝ)+u) := (Homeomorph.addLeft (T:ℝ)).measurableEmbedding
  have hpre : (fun u : ℝ => (T:ℝ)+u) ⁻¹' Ioi (T:ℝ)=Ioi 0 := by ext u; simp
  have hp' : MeasurePreserving (fun u : ℝ => (T:ℝ)+u) (volume.restrict (Ioi 0)) (volume.restrict (Ioi (T:ℝ))) := by
    rw [← hpre]
    exact hp.restrict_preimage_emb he _
  have hsub : Ioi (T:ℝ)⊆Ioi 0 := fun _ hu => T.2.trans_lt hu
  refine ⟨(hg.mono_measure (Measure.restrict_mono hsub le_rfl)).comp_measurePreserving hp',?_⟩
  rw [← restart_integral_translate (T:ℝ) (fun u => g u^2)]
  exact setIntegral_mono_set hg.integrable_sq (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hsub)

end IGBlueprint.Lib.N21_1Pair
