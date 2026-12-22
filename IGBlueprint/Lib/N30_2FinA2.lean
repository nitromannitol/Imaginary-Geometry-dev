import IGBlueprint.Lib.N30_2FinDefs
import IGBlueprint.Lib.N30_2Rec
import IGBlueprint.Lib.N27_3K1Pull
import IGBlueprint.Lib.N30_2FinA2Law

/-!
# Node 30.2, step A2: the conclusion passes to the space of the run

`pull_back`: the clauses of `marked` and `commonSeed` for a run on the space of a sample hold for the sample. The mean is
composed with the map. The field law of the background must be a probability measure and not a point mass: in Mathlib the
image of a measure under a map which is not almost everywhere measurable is a point mass. Both hold for a good seed whose
background fits (`N30_2FinA2Law.lean`), so for every survey with samples (`pull_back_of_samples`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_2FinA2

open IGBlueprint IGBlueprint.Lib.N30_2Fin IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N27_1Fin

/-! ### Clauses for a sample -/

section Pull

variable {Ω X Y Z : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [mY : MeasurableSpace Y] [MeasurableSpace Z]
  {P : Measure Ω} {J : Measure Y} {Φ : Ω → Y}

theorem recovers_pull (hΦ : AEMeasurable Φ P) (hJ : P.map Φ = J) {F : Y → X} {G : Y → Z} (h : Recovers J F G)
    {F' : Ω → X} {G' : Ω → Z} (hF : ∀ᵐ x ∂P, F (Φ x) = F' x) (hG : ∀ᵐ x ∂P, G (Φ x) = G' x) : Recovers P F' G' := by
  subst hJ
  obtain ⟨h1, f, hf, h2⟩ := h
  refine ⟨(h1.comp_aemeasurable hΦ).congr hF, f, hf, ?_⟩
  filter_upwards [ae_of_ae_map hΦ h2, hF, hG] with x a b c
  rw [← b, ← c]; exact a

/-- The restriction to an event of the sample. -/
theorem restrict_pull (hΦ : AEMeasurable Φ P) (hJ : P.map Φ = J) {S : Set Y} (hS : NullMeasurableSet S J) {S' : Set Ω}
    (h : ∀ᵐ x ∂P, Φ x ∈ S ↔ x ∈ S') : (P.restrict S').map Φ = J.restrict S := by
  subst hJ
  rw [Measure.restrict_congr_set hS.toMeasurable_ae_eq.symm,
    Measure.restrict_map_of_aemeasurable hΦ (measurableSet_toMeasurable _ _)]
  congr 1
  refine Measure.restrict_congr_set ?_
  filter_upwards [ae_of_ae_map hΦ hS.toMeasurable_ae_eq, h] with x h1 h2
  exact propext (h2.symm.trans (iff_of_eq h1).symm)

/-- In a Green conditional law the characters of the field are integrable. -/
theorem green_int {F : Y → X} {V : Window} {h N : Y → Fld V} {A : Y → Set ℂ} (hg : GreenGiven J (readSigma J F) h N A)
    (φ : Test V) : Integrable (fun y => cis (h y φ)) J := by
  by_contra hn
  have h1 := hg.2.2 φ
  rw [condExp_of_not_integrable hn] at h1
  refine hn ?_
  have h2 : J = 0 := by
    refine ae_eq_bot.1 (eventually_false_iff_eq_bot.1 (h1.mono fun y hy => ?_))
    exact (Complex.exp_ne_zero _) hy.symm
  rw [h2]; exact integrable_zero_measure

/-- **A Green conditional law on the space of a sample holds for the sample**, for every measure and field. -/
theorem green_pull (hΦ : AEMeasurable Φ P) (hJ : P.map Φ = J) {F : Y → X} (hF : AEMeasurable F J) {V : Window}
    {h N : Y → Fld V} {A : Y → Set ℂ} (hg : GreenGiven J (readSigma J F) h N A) :
    GreenGiven P (readSigma P fun x => F (Φ x)) (fun x => h (Φ x)) (fun x => N (Φ x)) (fun x => A (Φ x)) := by
  subst hJ
  set J := P.map Φ with hJ
  have hfin : IsFiniteMeasure J := by
    have h1 := (green_int hg 0).norm
    simp only [norm_cis_one] at h1
    exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 h1
  have hPf : IsFiniteMeasure P := ⟨by
    have h1 := measure_lt_top J univ
    rwa [hJ, Measure.map_apply_of_aemeasurable hΦ MeasurableSet.univ, preimage_univ] at h1⟩
  refine ⟨hg.1.comp_aemeasurable hΦ, fun B hB => N27_3K1.known_pull hΦ rfl (hg.2.1 B hB), fun φ => ?_⟩
  have hfi : Integrable (fun y => cis (h y φ)) J := green_int hg φ
  set v : Y → ℂ := J[fun y => cis (h y φ) | readSigma J F]
  have hvm : StronglyMeasurable[readSigma J F] v := stronglyMeasurable_condExp
  have hvi : Integrable v J := integrable_condExp
  have hle := N42_1Fin.readSigma_le (P := P) fun x => F (Φ x)
  have hleJ := N42_1Fin.readSigma_le (P := J) F
  have hi1 : Integrable (fun x => cis (h (Φ x) φ)) P := (integrable_map_measure hfi.1 hΦ).1 hfi
  have hi2 : Integrable (fun x => v (Φ x)) P := (integrable_map_measure hvi.1 hΦ).1 hvi
  have key : (fun x => v (Φ x)) =ᵐ[P] P[fun x => cis (h (Φ x) φ) | readSigma P fun x => F (Φ x)] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle hi1 (fun s _ _ => hi2.integrableOn) ?_ ?_
    · intro s hs _
      obtain ⟨-, C, hC, h3⟩ := N22_1Fin.mem_readSigma.1 hs
      set C' : Set Y := toMeasurable J (F ⁻¹' C)
      have hC'm : MeasurableSet C' := measurableSet_toMeasurable _ _
      have hC' : ∀ᵐ y ∂J, y ∈ C' ↔ F y ∈ C := by
        have h5 : NullMeasurableSet (F ⁻¹' C) J := hF.nullMeasurableSet_preimage hC
        filter_upwards [h5.toMeasurable_ae_eq] with y hy
        exact iff_of_eq hy
      have hC'r : MeasurableSet[readSigma J F] C' := N22_1Fin.mem_readSigma.2 ⟨hC'm, C, hC, hC'⟩
      have h4 : s =ᵐ[P] Φ ⁻¹' C' := by
        filter_upwards [h3, ae_of_ae_map hΦ hC'] with x h5 h6
        exact propext (h5.trans h6.symm)
      rw [setIntegral_congr_set h4, setIntegral_congr_set h4]
      have e1 : ∫ x in Φ ⁻¹' C', v (Φ x) ∂P = ∫ y in C', v y ∂J := by
        rw [setIntegral_map hC'm hvi.1 hΦ]
      have e2 : ∫ x in Φ ⁻¹' C', cis (h (Φ x) φ) ∂P = ∫ y in C', cis (h y φ) ∂J := by
        rw [setIntegral_map hC'm hfi.1 hΦ]
      rw [e1, e2]
      exact setIntegral_condExp hleJ hfi hC'r
    · refine ⟨fun x => v (hΦ.mk Φ x), hvm.comp_measurable (N27_3K1.measurable_pull hΦ rfl), ?_⟩
      filter_upwards [hΦ.ae_eq_mk] with x hx
      show v _ = v _
      rw [hx]
  exact key.symm.trans (ae_of_ae_map hΦ (hg.2.2 φ))

/-- **An independent field law passes to the sample.** -/
theorem prod_pull (hΦ : AEMeasurable Φ P) (hJ : P.map Φ = J) {F : Y → X} {G : Y → Z} {ν : Measure Z}
    [IsProbabilityMeasure ν] (hν : ∀ a, ν ≠ Measure.dirac a) (h : J.map (fun y => (F y, G y)) = (J.map F).prod ν)
    (hF : AEMeasurable F J) {F' : Ω → X} {G' : Ω → Z} (h1 : ∀ᵐ x ∂P, F (Φ x) = F' x) (h2 : ∀ᵐ x ∂P, G (Φ x) = G' x) :
    P.map (fun x => (F' x, G' x)) = (P.map F').prod ν := by
  subst hJ
  rcases eq_or_ne P 0 with h0 | h0
  · rw [h0]; simp
  have hm : AEMeasurable (fun y => (F y, G y)) (P.map Φ) := by
    by_contra hm
    have h3 : P.map Φ ≠ 0 := fun h3 => h0 ((Measure.map_eq_zero_iff hΦ).1 h3)
    rw [Measure.map_of_not_aemeasurable_of_ne_zero hm h3] at h
    have h4 := congrArg (Measure.map Prod.snd) h
    rw [Measure.map_dirac' measurable_snd, Measure.map_snd_prod] at h4
    have h5 := congrArg (fun μ : Measure Z => μ univ) h4
    simp only [measure_univ, Measure.smul_apply, smul_eq_mul, mul_one] at h5
    rw [← h5, one_smul] at h4
    exact hν _ h4.symm
  have e1 : P.map (fun x => (F' x, G' x)) = (P.map Φ).map fun y => (F y, G y) := by
    rw [AEMeasurable.map_map_of_aemeasurable hm hΦ]
    refine Measure.map_congr ?_
    filter_upwards [h1, h2] with x a b
    exact Prod.ext a.symm b.symm
  have e2 : P.map F' = (P.map Φ).map F := by
    rw [AEMeasurable.map_map_of_aemeasurable hF hΦ]
    exact Measure.map_congr (h1.mono fun x a => a.symm)
  rw [e1, e2, h]

end Pull

/-! ### The run -/

variable {n m : ℕ} {d : Survey n}

/-- The event of a positive request is read from the geometric record. -/
theorem null_positive {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {r : SurveyRun d m Ω} (hZ : AEMeasurable r.Z P) :
    NullMeasurableSet r.positive P := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : r.positive = ∅ := eq_empty_iff_forall_notMem.2 fun x ⟨i, _⟩ => (r.s x i).label.elim0
    rw [this]; exact .empty
  have : NeZero n := ⟨hn.ne'⟩
  have hS : MeasurableSet (⋃ i : Fin m, {l : Reports n | (N30_2Rec.entry l i).2.1 = .seed}ᶜ) :=
    MeasurableSet.iUnion fun i => ((measurable_fst.comp (measurable_snd.comp (N30_2Rec.measurable_entry (i : ℕ))))
      N30_2Rec.measurableSet_seed).compl
  refine (hZ.nullMeasurableSet_preimage hS).congr (ae_of_all _ fun x => propext ?_)
  beta_reduce
  rw [mem_preimage, mem_iUnion]
  show _ ↔ ∃ i, (r.s x i).atCut ≠ .seed
  refine exists_congr fun i => ?_
  have : N30_2Rec.entry (r.Z x) i = _ := N30_2Rec.entry_record d.b.U d.z (r.γ x) (r.s x) .geometric i
  rw [mem_compl_iff, mem_ofPred_eq, this]; rfl

/-- **Step A2 of node 30.2.** The conclusion passes to the space of the run. -/
theorem pull_back (hp : d.p.good) (hb : d.b.fits d.p) : PullBack d m := by
  have hlaw := N29_12Fin.isProb_bg hp hb
  intro Ω Ω' _ _ P P' r r' Ψ hΨ hP' he ⟨⟨M, hM⟩, hcs⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hM
  have eR : ∀ᵐ x ∂P, r'.R (Ψ x) = r.R x := he.mono fun x hx => by
    show Schedule.record _ _ _ _ _ = Schedule.record _ _ _ _ _
    rw [hx.2.1, hx.2.2]
  have eZ : ∀ᵐ x ∂P, r'.Z (Ψ x) = r.Z x := he.mono fun x hx => by
    show Schedule.record _ _ _ _ _ = Schedule.record _ _ _ _ _
    rw [hx.2.1, hx.2.2]
  have eC : ∀ᵐ x ∂P, r'.complement (Ψ x) = r.complement x := he.mono fun x hx => by
    show Schedule.outside _ _ _ _ = Schedule.outside _ _ _ _
    rw [hx.2.1, hx.2.2]
  have eO : ∀ᵐ x ∂P, r'.origin (Ψ x) = r.origin x := he.mono fun x hx => by
    show Request.origin _ _ _ _ = Request.origin _ _ _ _
    rw [hx.2.1, hx.2.2]
  have eJ : ∀ᵐ x ∂P, r'.J (Ψ x) = r.J x := by
    filter_upwards [he, eO] with x hx hO
    funext i
    unfold SurveyRun.J SurveyRun.active
    rw [hO, hx.2.1, hx.2.2]
  have eF : ∀ᵐ x ∂P, r'.field (Ψ x) = r.field x := by
    filter_upwards [he, eO] with x hx hO
    show shift _ _ = shift _ _
    rw [hO, hx.1]
  have eP : ∀ᵐ x ∂P, Ψ x ∈ r'.positive ↔ x ∈ r.positive := he.mono fun x hx => by
    show Schedule.positive _ ↔ Schedule.positive _
    rw [hx.2.2]
  have hnull := null_positive c1
  have h1 : (P.restrict r.positive).map Ψ = P'.restrict r'.positive := restrict_pull hΨ hP' hnull eP
  have h0 : (P.restrict r.positiveᶜ).map Ψ = P'.restrict r'.positiveᶜ :=
    restrict_pull hΨ hP' hnull.compl (eP.mono fun x hx => not_congr hx)
  have a1 : ∀ {q : Ω → Prop}, (∀ᵐ x ∂P, q x) → ∀ᵐ x ∂P.restrict r.positive, q x := fun h => ae_restrict_of_ae h
  have a0 : ∀ {q : Ω → Prop}, (∀ᵐ x ∂P, q x) → ∀ᵐ x ∂P.restrict r.positiveᶜ, q x := fun h => ae_restrict_of_ae h
  refine ⟨⟨fun x => M (Ψ x), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i j => ?_⟩
  · rw [← hP'] at c1
    exact (c1.comp_aemeasurable hΨ).congr eZ
  · exact recovers_pull hΨ hP' c2 eZ eC
  · refine recovers_pull hΨ hP' c3 eR ?_
    filter_upwards [eZ, eJ] with x a b using Prod.ext a b
  · refine recovers_pull hΨ hP' c4 ?_ eR
    filter_upwards [eZ, eJ] with x a b using Prod.ext a b
  · exact recovers_pull hΨ.restrict h1 c5 (a1 eR) (ae_of_all _ fun _ => rfl)
  · rw [← h1] at c6
    filter_upwards [ae_of_ae_map hΨ.restrict c6, a1 eC] with x a b
    rw [← b]; exact a
  · have h2 := green_pull hΨ.restrict h1 c5.1 c7
    rw [N42_1Fin.readSigma_congr (a1 eR)] at h2
    refine ⟨h2.1, h2.2.1, fun φ => ?_⟩
    have h3 : (fun x => cis (r'.field (Ψ x) φ)) =ᵐ[P.restrict r.positive] fun x => cis (r.field x φ) :=
      (a1 eF).mono fun x hx => by beta_reduce; rw [hx]
    refine (condExp_congr_ae h3).symm.trans ((h2.2.2 φ).trans ?_)
    filter_upwards [a1 eC] with x hx
    show charGaussian _ (greenCov (points (r'.complement (Ψ x))) φ φ) = _
    rw [hx]; rfl
  · have h2 : AEMeasurable r'.R (P'.restrict r'.positiveᶜ) := c3.1.restrict
    exact prod_pull hΨ.restrict h0 (law_ne_dirac hp hb) c8 h2 (a0 eR) (a0 (he.mono fun x hx => hx.1))
  · refine recovers_pull hΨ hP' (hcs i j) ?_ ?_
    · refine he.mono fun x hx => ?_
      show Request.report _ _ _ _ _ = Request.report _ _ _ _ _
      rw [hx.2.1, hx.2.2]
    · filter_upwards [he, eJ] with x hx hJ
      unfold SurveyRun.active
      rw [hJ, hx.2.2]

/-- **Step A2 for a survey with samples.** -/
theorem pull_back_of_samples {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray}
    (hs : d.samples P h γ) : PullBack d m := pull_back hs.1 hs.2.2.2.1

end IGBlueprint.Lib.N30_2FinA2
