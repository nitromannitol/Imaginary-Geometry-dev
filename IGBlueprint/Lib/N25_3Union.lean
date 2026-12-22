import IGBlueprint.Gauges
import IGBlueprint.DiskMean
import IGBlueprint.Lib.N30_2ContainmentEvent
import IGBlueprint.Lib.N30_2Ker
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N21_3Stop

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N25_3
open IGBlueprint LQGMetric

/-- On the empty window every distribution vanishes. -/
theorem subsingleton_fld_of_empty {O : Window} (hO : ¬ (points O).Nonempty) :
    Subsingleton (Fld O) := by
  refine ⟨fun a b => ?_⟩
  ext φ
  have hφ : φ = 0 := by
    ext z
    have hz : z ∉ tsupport (φ : ℂ → ℝ) := fun h => hO ⟨z, φ.tsupport_subset h⟩
    exact image_eq_zero_of_notMem_tsupport hz
  rw [hφ, map_zero, map_zero]

/-- The gauge localization used in the containment test is measurable. -/
theorem measurable_localize {b : Background} (hb : b.valid) {O : Window} (hO : O ≤ b.U) :
    Measurable (b.gauge.localize O : Fld b.U → Fld O) := by
  have hr : Measurable (restrictField O : Fld b.U → Fld O) :=
    Lib.N2_3R.measurable_restrictField hO
  rcases hb with ⟨_, _, _, habs⟩ | ⟨_, _, hg⟩
  · have e : (b.gauge.localize O : Fld b.U → Fld O) = restrictField O := by
      funext h
      simp only [Gauge.localize, habs, Gauge.pin]
    rw [e]
    exact hr
  · by_cases hne : (points O).Nonempty
    · exact (Lib.N25_2Pin.measurable_pin hne hg).comp hr
    · haveI := subsingleton_fld_of_empty hne
      intro s _
      rcases Subsingleton.set_cases (p := fun t => MeasurableSet
          (b.gauge.localize O ⁻¹' t : Set (Fld b.U))) (by simp) (by simp) s with h
      exact h

/-- Points of the complement of a finite union of walls. -/
theorem points_leaveOpen {ι : Type} [Finite ι] (U : Window) (A : ι → Window) :
    points (leaveOpen U A) = points U ∩ ⋂ i, points (A i) :=
  IsOpen.interior_eq (U.isOpen.inter (isOpen_iInter_of_finite fun i => (A i).isOpen))

theorem measurable_leaveOpen {ι : Type} [Finite ι] (U : Window) :
    Measurable (fun A : ι → Window => leaveOpen U A) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨W, hW, rfl⟩
  have he : (fun A : ι → Window => leaveOpen U A) ⁻¹' {V : Window | (W \ points V).Nonempty} =
      {_A : ι → Window | (W \ points U).Nonempty} ∪
        ⋃ i, {A : ι → Window | (W \ points (A i)).Nonempty} := by
    ext A
    simp only [mem_preimage, mem_setOf_eq, mem_union, mem_iUnion, points_leaveOpen]
    constructor
    · rintro ⟨z, hzW, hz⟩
      by_cases hzU : z ∈ points U
      · have : z ∉ ⋂ i, points (A i) := fun h => hz ⟨hzU, h⟩
        obtain ⟨i, hi⟩ := not_forall.1 (fun h => this (mem_iInter.2 h))
        exact Or.inr ⟨i, z, hzW, hi⟩
      · exact Or.inl ⟨z, hzW, hzU⟩
    · rintro (⟨z, hzW, hz⟩ | ⟨i, z, hzW, hz⟩)
      · exact ⟨z, hzW, fun h => hz h.1⟩
      · exact ⟨z, hzW, fun h => hz (mem_iInter.1 h.2 i)⟩
  rw [he]
  have hbase : MeasurableSet {V : Window | (W \ points V).Nonempty} :=
    MeasurableSpace.measurableSet_generateFrom ⟨W, hW, rfl⟩
  exact (MeasurableSet.const _).union
    (MeasurableSet.iUnion fun i =>
    (measurable_pi_apply i hbase : MeasurableSet
      ((fun f : ι → Window => f i) ⁻¹' {V : Window | (W \ points V).Nonempty})))

theorem wall_leaveOpen_subset {ι : Type} [Finite ι] (b : Background) (A : ι → Window)
    (O : Window) :
    b.wall (leaveOpen b.U A) ⊆ points O ↔ ∀ i, b.wall (A i) ⊆ points O := by
  simp only [Background.wall, points_leaveOpen]
  constructor
  · intro h i z hz
    exact h ⟨hz.1, fun h' => hz.2 (mem_iInter.1 h'.2 i)⟩
  · intro h z hz
    have : z ∉ ⋂ i, points (A i) := fun h' => hz.2 ⟨hz.1, h'⟩
    obtain ⟨i, hi⟩ := not_forall.1 (fun h' => this (mem_iInter.2 h'))
    exact h i ⟨hz.1, hi⟩

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The conditional law given the field computes conditional
probabilities with respect to the field's read σ-algebra. -/
theorem condExp_read_given {H Z : Type} [MeasurableSpace H] [MeasurableSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P] {h : Ω → H} {A : Ω → Z} {K : H → Measure Z}
    (hK : Given P h A K) {S : Set Z} (hS : MeasurableSet S) :
    P[(A ⁻¹' S).indicator (fun _ => (1 : ℝ)) | readSigma P h] =ᵐ[P]
      fun ω => (K (h ω) S).toReal := by
  obtain ⟨hh, hA, hKm, hprob, heq⟩ := hK
  have hm : readSigma P h ≤ mΩ := MeasurableSpace.generateFrom_le fun _ hs => hs.1
  set K' := hKm.mk K with hK'
  set h' := hh.mk h with hh'
  have hae : ∀ᵐ ω ∂P, K (h ω) = K' (h' ω) := by
    filter_upwards [ae_of_ae_map hh hKm.ae_eq_mk, hh.ae_eq_mk] with ω h1 h2
    rw [h1, h2]
  have hq : Measurable[readSigma P h] fun ω => (K' (h' ω) S).toReal :=
    (((Measure.measurable_coe hS).comp hKm.measurable_mk).comp
      (Lib.N30_2Ker.measurable_mk_readSigma hh)).ennreal_toReal
  have hprobω : ∀ᵐ ω ∂P, IsProbabilityMeasure (K (h ω)) := ae_of_ae_map hh hprob
  have hint : Integrable (fun ω => (K' (h' ω) S).toReal) P := by
    refine Integrable.of_bound (hq.mono hm le_rfl).aestronglyMeasurable 1 ?_
    filter_upwards [hae, hprobω] with ω h1 h2
    rw [← h1, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hA' : NullMeasurableSet (A ⁻¹' S) P := hA.nullMeasurableSet_preimage hS
  have hind : Integrable ((A ⁻¹' S).indicator fun _ => (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator₀ hA'
  suffices key : P[(A ⁻¹' S).indicator (fun _ => (1 : ℝ)) | readSigma P h] =ᵐ[P]
      fun ω => (K' (h' ω) S).toReal by
    exact key.trans (hae.mono fun ω hω => by simp only [hω])
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hind (fun s _ _ => hint.integrableOn)
    (fun s hs _ => ?_) hq.stronglyMeasurable.aestronglyMeasurable).symm
  obtain ⟨_, ⟨T, hT, rfl⟩, hsT⟩ := Lib.N21_3.known_of_readSigma P h hs
  have hset : s =ᵐ[P] h ⁻¹' T := by
    filter_upwards [hsT] with ω hω
    exact propext hω
  rw [setIntegral_congr_set hset, setIntegral_congr_set hset,
    integral_indicator₀ (hA'.mono_ac Measure.absolutelyContinuous_restrict),
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply₀ (hA'.mono_ac Measure.absolutelyContinuous_restrict)]
  have hlhs : P (A ⁻¹' S ∩ h ⁻¹' T) = ∫⁻ ω in h ⁻¹' T, K (h ω) S ∂P := by
    rw [inter_comm]
    exact heq T S hT hS
  rw [hlhs]
  have haeK : (fun ω => K (h ω) S) =ᵐ[P.restrict (h ⁻¹' T)] fun ω => K' (h' ω) S :=
    ae_restrict_of_ae (hae.mono fun ω hω => by simp only [hω])
  rw [lintegral_congr_ae haeK]
  refine integral_toReal ?_ ?_
  · exact (((Measure.measurable_coe hS).comp hKm.measurable_mk).comp
      hh.measurable_mk).aemeasurable
  · refine ae_restrict_of_ae ?_
    filter_upwards [hae, hprobω] with ω h1 h2
    rw [← h1]
    exact measure_lt_top _ _

/-- 25.3, union clause: the containment test survives every finite
union which is conditionally independent given the field. -/
theorem containment_leaveOpen (b : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld b.U) (hb : b.valid) (n : ℕ) (A : Ω → Fin n → Window)
    (hind : IndependentOver P h A)
    (hC : ∀ i, Containment b P h (fun x => A x i)) :
    Containment b P h (fun x => leaveOpen b.U (A x)) := by
  intro O hO B hB
  dsimp only
  obtain ⟨K, hK, hKind⟩ := hind
  set G : Ω → Fld O := b.gauge.localize O ∘ h with hG
  have hGh : readSigma P G ≤ readSigma P h := by
    refine Lib.N21_3.readSigma_mono P ?_
    have e : observed G = (observed (b.gauge.localize O : Fld b.U → Fld O)).comap h := by
      unfold observed
      rw [MeasurableSpace.comap_comp]
    rw [e]
    exact MeasurableSpace.comap_mono (measurable_localize hb hO).comap_le
  have hhm : readSigma P h ≤ mΩ := MeasurableSpace.generateFrom_le fun _ hs => hs.1
  have hhae : AEMeasurable h P := hK.1
  set W : Set (Fin n → Window) := {z | ∀ i, b.wall (z i) ⊆ points O} with hW
  have hWi : ∀ i, MeasurableSet
      ((fun z : Fin n → Window => z i) ⁻¹' {V | b.wall V ⊆ points O}) := fun i =>
    measurable_pi_apply i
      (Lib.N30_2ContainmentEvent.measurableSet_wall_subset_open b.U O.isOpen)
  have hWm : MeasurableSet W := by
    have e : W = ⋂ i, (fun z : Fin n → Window => z i) ⁻¹' {V | b.wall V ⊆ points O} := by
      ext z
      simp [hW]
    rw [e]
    exact MeasurableSet.iInter hWi
  have hprob : ∀ᵐ ω ∂P, IsProbabilityMeasure (K (h ω)) := ae_of_ae_map hhae hK.2.2.2.1
  have hindω : ∀ᵐ ω ∂P, iIndepFun (fun i (z : Fin n → Window) => z i) (K (h ω)) :=
    ae_of_ae_map hhae hKind
  let Good (S : Set (Fin n → Window)) : Prop :=
    ∃ f : Ω → ℝ≥0∞, Measurable[readSigma P G] f ∧ ∀ᵐ ω ∂P, K (h ω) (W ∩ S) = f ω
  have hrect : ∀ C : Fin n → Set Window, (∀ i, MeasurableSet (C i)) →
      Good (univ.pi C) := by
    intro C hCm
    set T : Fin n → Set Window := fun i => {V | b.wall V ⊆ points O} ∩ C i with hT
    have hTm : ∀ i, MeasurableSet (T i) := fun i =>
      (Lib.N30_2ContainmentEvent.measurableSet_wall_subset_open b.U O.isOpen).inter (hCm i)
    set f : Fin n → Ω → ℝ≥0∞ := fun i => fun ω => ENNReal.ofReal
      ((P[((fun x => A x i) ⁻¹' T i).indicator (fun _ => (1 : ℝ)) | readSigma P G]) ω) with hf
    have hfm : ∀ i, Measurable[readSigma P G] (f i) := fun i =>
      stronglyMeasurable_condExp.measurable.ennreal_ofReal
    have hfe : ∀ i, ∀ᵐ ω ∂P, K (h ω) ((fun z : Fin n → Window => z i) ⁻¹' T i) = f i ω := by
      intro i
      have h1 := hC i O hO (C i) (hCm i)
      have h2 := condExp_read_given (P := P) hK (S := (fun z : Fin n → Window => z i) ⁻¹' T i)
        (measurable_pi_apply i (hTm i))
      filter_upwards [h1, h2, hprob] with ω e1 e2 hp
      have e3 : (P[((fun x => A x i) ⁻¹' T i).indicator (fun _ => (1 : ℝ)) |
          readSigma P G]) ω = (K (h ω) ((fun z : Fin n → Window => z i) ⁻¹' T i)).toReal :=
        e1.symm.trans e2
      simp only [hf]
      rw [e3, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    refine ⟨fun ω => ∏ i, f i ω, Finset.measurable_prod _ (fun i _ => hfm i), ?_⟩
    filter_upwards [ae_all_iff.2 hfe, hindω] with ω he hi
    have e : W ∩ univ.pi C = ⋂ i ∈ (Finset.univ : Finset (Fin n)),
        (fun z : Fin n → Window => z i) ⁻¹' T i := by
      ext z
      simp [hW, hT, forall_and]
    rw [e, hi.measure_inter_preimage_eq_mul Finset.univ (fun i _ => hTm i)]
    exact Finset.prod_congr rfl fun i _ => he i
  have hall : ∀ S : Set (Fin n → Window), MeasurableSet S → Good S := by
    intro S hS
    refine MeasurableSpace.induction_on_inter (C := fun S _ => Good S)
      generateFrom_pi.symm isPiSystem_pi ?_ ?_ ?_ ?_ S hS
    · exact ⟨0, measurable_const, ae_of_all _ fun ω => by simp⟩
    · rintro _ ⟨C, hCm, rfl⟩
      exact hrect C fun i => hCm i (mem_univ i)
    · rintro S hSm ⟨f, hfm, hfe⟩
      obtain ⟨g, hgm, hge⟩ := hrect (fun _ => univ) fun _ => MeasurableSet.univ
      refine ⟨fun ω => g ω - f ω, hgm.sub hfm, ?_⟩
      filter_upwards [hfe, hge, hprob] with ω e1 e2 hp
      rw [pi_univ, inter_univ] at e2
      rw [← e1, ← e2, ← sdiff_eq, ← sdiff_self_inter,
        measure_sdiff inter_subset_left (hWm.inter hSm).nullMeasurableSet (measure_ne_top _ _)]
    · intro F hd hFm hF
      choose f hfm hfe using hF
      refine ⟨fun ω => ∑' k, f k ω, Measurable.ennreal_tsum hfm, ?_⟩
      filter_upwards [ae_all_iff.2 hfe] with ω he
      rw [inter_iUnion, measure_iUnion
        (fun i j hij => (hd hij).mono inter_subset_right inter_subset_right)
        (fun i => hWm.inter (hFm i))]
      exact tsum_congr he
  set S : Set (Fin n → Window) := (fun z => leaveOpen b.U z) ⁻¹' B with hS
  have hSm : MeasurableSet S := measurable_leaveOpen b.U hB
  have hE : {x | b.wall (leaveOpen b.U (A x)) ⊆ points O ∧ leaveOpen b.U (A x) ∈ B} =
      A ⁻¹' (W ∩ S) := by
    ext x
    simp only [mem_setOf_eq, mem_preimage, mem_inter_iff, hW, hS, wall_leaveOpen_subset]
  rw [hE]
  obtain ⟨f, hfm, hfe⟩ := hall S hSm
  set Y : Ω → ℝ := (A ⁻¹' (W ∩ S)).indicator (fun _ => (1 : ℝ)) with hY
  have hg : Measurable[readSigma P G] fun ω => (f ω).toReal := hfm.ennreal_toReal
  have h1 : P[Y | readSigma P h] =ᵐ[P] fun ω => (f ω).toReal := by
    refine (condExp_read_given hK (hWm.inter hSm)).trans ?_
    filter_upwards [hfe] with ω e
    rw [e]
  have hgi : Integrable (fun ω => (f ω).toReal) P := integrable_condExp.congr h1
  have h2 : P[P[Y | readSigma P h] | readSigma P G] =ᵐ[P] P[Y | readSigma P G] :=
    condExp_condExp_of_le hGh hhm
  have h3 : P[P[Y | readSigma P h] | readSigma P G] =ᵐ[P] fun ω => (f ω).toReal :=
    (condExp_congr_ae h1).trans (condExp_of_stronglyMeasurable (hGh.trans hhm)
      hg.stronglyMeasurable hgi).eventuallyEq
  exact h1.trans (h3.symm.trans h2)

end IGBlueprint.Lib.N25_3
