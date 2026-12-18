import IGBlueprint.Lib.N28_3EntranceBank
import IGBlueprint.Lib.N28_3AbsoluteUniform
import IGBlueprint.Lib.N28_3AlignmentBridge
import IGBlueprint.Lib.N29_1HistoryConditional
import LQGMetric.Field.StandardBorelDistOn

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1 LQGMetric

private theorem measurable_difference_fields {W : Window} :
    Measurable (fun z : Fld W × Fld W => z.1-z.2) :=
  N25_2.measurable_fld_iff.2 fun φ => ((N25_2.measurable_eval φ).comp measurable_fst).sub
    ((N25_2.measurable_eval φ).comp measurable_snd)

/-- The regular reciprocal disk mean is a Borel distribution-valued
function of the actual record. -/
theorem measurable_record_mean_field (p : Seed) :
    Measurable (fun z : ExteriorRecord => regular dWin (recordHarmonic p z)) := by
  apply N25_2.measurable_fld_iff.2
  intro φ
  have hloc (z : ExteriorRecord) : LocallyIntegrableOn (recordHarmonic p z) (points dWin) := by
    have hc : ContinuousOn (recordHarmonic p z) (points dWin) := by
      rw [show points dWin = IGBlueprint.D from Metric.isOpen_ball.interior_eq]
      exact (N21_3.harmonicOnNhd_harmonic _ _ _).continuousOn
    exact hc.locallyIntegrableOn dWin.isOpen.measurableSet
  have he : (fun z : ExteriorRecord => regular dWin (recordHarmonic p z) φ) =
      fun z => ∫ w, recordHarmonic p z w*φ w := funext fun z => N25_2.regular_apply (hloc z) φ
  rw [he]
  exact (((measurable_recordHarmonic p).mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

/-- Recover an actual absolute conditional disk sample from the prescribed
restart, retaining its coupling to the literal quotient disk observation.
This avoids a measurable-selection assumption for the existence of an
absolute lift that reads all openings. -/
theorem ae_entrance_aligned {p : Seed} (hp : p.good) :
    ∀ᵐ x ∂entrance p, ∃ j : ℤ, (x.1.addIndex j).aligned p x.2.rep := by
  let P := entrance p
  haveI := N24_5.isProb_entrance hp
  let F := fun x : PlanePair p => x.1.record p.ρ 0
  let G := fun x : PlanePair p => x.1.rechart p 0 x.2
  let μ := P.map F
  obtain ⟨K,hGiven,hK⟩ := entrance_disk_restart hp 0
  change Given P F G K at hGiven
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hGiven.1).2 inferInstance
  have hrecord : ∀ᵐ z ∂μ, z.2.2 ∈ reciprocalRecordSet p.ρ := by
    have hm : MeasurableSet {z : ExteriorRecord | z.2.2 ∈ reciprocalRecordSet p.ρ} :=
      (measurableSet_reciprocalRecordSet p.ρ).preimage (measurable_snd.comp measurable_snd)
    apply (ae_map_iff hGiven.1 hm).2
    filter_upwards [(N24_5.isEntrance hp).2.2.1] with x hc
    exact initial_mem_reciprocalRecordSet (fun t => (hc.2 t).1) p.ρ 0
  have hordered : ∀ᵐ z ∂μ, z.2.2.ordered := by
    filter_upwards [hrecord] with z hz
    rw [reciprocalRecordSet_word hz]
    exact (legal_reciprocalRecord hp.2 hz).1
  obtain ⟨L,hL,-⟩ := (N24_5.isEntrance hp).2.2.2
  obtain ⟨L',hL'm,hL'e⟩ := hL.1.1
  let Kraw := fun z : ExteriorRecord => (L z.2.2).map Prod.snd
  let Kraw' := fun z : ExteriorRecord => (L' z.2.2).map Prod.snd
  have hKraw'm : Measurable Kraw' :=
    (Measure.measurable_map Prod.snd measurable_snd).comp (hL'm.comp (measurable_snd.comp measurable_snd))
  have hKmeas : AEMeasurable Kraw μ := by
    refine hKraw'm.aemeasurable.congr ?_
    filter_upwards [hordered] with z hz
    change (L' z.2.2).map Prod.snd = (L z.2.2).map Prod.snd
    rw [hL'e hz]
  have hKprob : ∀ᵐ z ∂μ, IsProbabilityMeasure (Kraw z) := by
    filter_upwards [hordered] with z hz
    haveI : IsProbabilityMeasure (L z.2.2) := hL.1.2 _ hz
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  obtain ⟨κ,hκ,hκK⟩ := N1_1.exists_markov_version hKmeas hKprob
  letI := hκ
  have hKfull : ∀ᵐ z ∂μ, κ z = gffLaw dWin (z.2.2.harmonic p.q p.C) := by
    filter_upwards [hκK,hordered] with z hz ho
    exact hz.trans ((hL.2 z.2.2 ho).1.2)
  let red := reduceField p.r ∘ (restrictField (U := dWin) punctured)
  have hsub : punctured ≤ dWin := interior_mono diff_subset
  have hredm : Measurable red := (show Measurable (reduceField (U := punctured) p.r) from fun _ h => h).comp
    (N25_2.measurable_restrictField hsub)
  obtain ⟨κR,hκR,hκRK,hjoint⟩ := N1_1.map_pair_eq_compProd hGiven
  letI := hκR
  have hmap : ∀ᵐ z ∂μ, (κ z).map red = κR z := by
    filter_upwards [hKfull,hK,hκRK] with z hf hk hr
    rw [hf,hr,hk.2.2]
  obtain ⟨E,hE,hEae,hEgood⟩ := exists_uniform_absolute_bank_event
  let mean := fun z => regular dWin (recordHarmonic p z)
  have hmean : Measurable mean := measurable_record_mean_field p
  have hnoise (z : ExteriorRecord) (hz : z.2.2 ∈ reciprocalRecordSet p.ρ) :
      recordHarmonic p z = z.2.2.harmonic p.q p.C := by
    unfold recordHarmonic
    rw [← reciprocalRecordSet_word hz]
  have hgood : ∀ᵐ z ∂μ, ∀ᵐ g ∂κ z, g-mean z ∈ E := by
    filter_upwards [hKfull,hK,hrecord] with z hf hk hz
    rw [hf]
    have hg := hk.2.1
    have hm : LocallyIntegrableOn (z.2.2.harmonic p.q p.C) (points dWin) := by
      have hc : ContinuousOn (z.2.2.harmonic p.q p.C) (points dWin) := by
        rw [show points dWin = IGBlueprint.D from Metric.isOpen_ball.interior_eq]
        exact (N21_3.harmonicOnNhd_harmonic _ _ _).continuousOn
      exact hc.locallyIntegrableOn dWin.isOpen.measurableSet
    haveI : IsProbabilityMeasure (gffLaw dWin (z.2.2.harmonic p.q p.C)) := hg.1
    have hv := ((N25_2.gff_iff hm).1 hg).2.2
    change ∀ᵐ g ∂gffLaw dWin (z.2.2.harmonic p.q p.C), g-regular dWin (recordHarmonic p z) ∈ E
    rw [hnoise z hz]
    exact hEae hv
  let J := μ ⊗ₘ κ
  have hgoodJ : ∀ᵐ z ∂J, z.2-mean z.1 ∈ E :=
    Measure.ae_compProd_of_ae_ae (hE.preimage ((measurable_difference_fields).comp
      (measurable_snd.prodMk (hmean.comp measurable_fst)))) hgood
  let Ψ := fun z : ExteriorRecord × DiskField => ((z.1,red z.2),z.2)
  have hΨ : Measurable Ψ := (measurable_fst.prodMk (hredm.comp measurable_snd)).prodMk measurable_snd
  let J' := J.map Ψ
  haveI : IsProbabilityMeasure J := inferInstanceAs (IsProbabilityMeasure (μ ⊗ₘ κ))
  haveI : IsProbabilityMeasure J' := (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 inferInstance
  have hproj : J'.fst = P.map (fun x => (F x,G x)) := by
    rw [hjoint]
    change (J.map Ψ).map Prod.fst = μ ⊗ₘ κR
    rw [Measure.map_map measurable_fst hΨ]
    apply Measure.ext_prod
    intro A B hA hB
    change (J.map (fun z : ExteriorRecord × DiskField => (z.1,red z.2))) (A ×ˢ B) = _
    have hPair : Measurable (fun z : ExteriorRecord × DiskField => (z.1,red z.2)) :=
      measurable_fst.prodMk (hredm.comp measurable_snd)
    rw [Measure.map_apply hPair (hA.prod hB)]
    change J (A ×ˢ (red ⁻¹' B)) = _
    rw [show J = μ ⊗ₘ κ from rfl,Measure.compProd_apply_prod hA (hredm hB),Measure.compProd_apply_prod hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hmap] with z hz
    rw [← hz,Measure.map_apply hredm hB]
  have hr := N21_2.seed_r_pos hp
  have hV : (points punctured).Nonempty := by
    rw [PlaneTurn.points_punctured]
    refine ⟨(1/2 : ℂ),?_,?_⟩
    · change (1/2 : ℂ) ∈ Metric.ball (0 : ℂ) 1
      norm_num [Metric.mem_ball,dist_zero_right,Complex.norm_div]
    · norm_num
  have hrep := measurable_rep_window hV hr
  let B := {z : (ExteriorRecord × ModField punctured p.r) × DiskField |
    red z.2 = z.1.2 ∧ z.2-mean z.1.1 ∈ E}
  have hBm : MeasurableSet B := by
    have he (a b : ModField punctured p.r) : a = b ↔ a.rep = b.rep := by
      constructor
      · exact congrArg ModField.rep
      · intro he
        rw [← (N25_2Pin.rep_spec hV hr a).1,← (N25_2Pin.rep_spec hV hr b).1,he]
    simp_rw [B,he]
    exact (measurableSet_eq_fun (hrep.comp (hredm.comp measurable_snd)) (hrep.comp (measurable_snd.comp measurable_fst))).inter
      (hE.preimage ((measurable_difference_fields).comp
        (measurable_snd.prodMk (hmean.comp (measurable_fst.comp measurable_fst)))))
  have hBae : ∀ᵐ z ∂J', z ∈ B :=
    (ae_map_iff hΨ.aemeasurable hBm).2 (hgoodJ.mono fun z hz => ⟨rfl,hz⟩)
  letI : StandardBorelSpace DiskField := inferInstance
  let κA := J'.condKernel
  haveI : IsMarkovKernel κA := inferInstanceAs (IsMarkovKernel J'.condKernel)
  rw [← J'.disintegrate κA] at hBae
  have hcond := Measure.ae_ae_of_ae_compProd hBae
  rw [hproj] at hcond
  have hactual := ae_of_ae_map (hGiven.1.prodMk hGiven.2.1) hcond
  filter_upwards [hactual,(N24_5.isEntrance hp).2.2.1] with x hx hcan
  obtain ⟨g,hg,hgE⟩ := hx.exists
  have he : x.1.generated := fun t => (hcan.2 t).1
  let U := fracTurn (x.1.U 0)
  let X := x.1.X 0
  have hX : X ∈ Icc 0 fullTurn := ((he 0).2.2.2 0 le_rfl).1
  have hword : x.1.initial p.ρ 0 = CircleWord.reciprocal (-U) (-(U+X)) p.ρ := by
    unfold PlaneRay.initial PlaneRay.v PlaneRay.w
    dsimp only [U,X]
    congr 1
    ring
  have hmEq : recordHarmonic p (F x) = (CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C := by
    rw [hnoise (F x) (initial_mem_reciprocalRecordSet he p.ρ 0)]
    change (x.1.initial p.ρ 0).harmonic p.q p.C = _
    rw [hword]
  have hEg : g-regular dWin ((CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C) ∈ E := by
    change g-regular dWin (recordHarmonic p (F x)) ∈ E at hgE
    rwa [hmEq] at hgE
  refine aligned_of_disk_lift hp he hcan.1 x.2 g hg ?_
  intro o ho hv hu
  exact hEgood p hp U X hX g hEg o (ho.trans hword) hv hu

end IGBlueprint.Lib.N28_3
