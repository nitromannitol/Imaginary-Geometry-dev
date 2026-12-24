import IGBlueprint.Lib.PrintedP4Full3MeanStd
import IGBlueprint.Lib.PrintedP4R1DAny
import IGBlueprint.Lib.N42_1HarmonicLimit
import InteractingSLE.Spec.Sec5.Aux61GHistHarmonic

/-!
# The mean with stops in `[-∞, ∞]` is known to the record, on every probability space

The statement on a standard Borel space is used on the space of the field, the mean and the values
of the stops, with their joint law. There the lines and the rays have copies, and the record of the
copies is the record of the first space. The Green law given the record and the mean passes to the
new space because both conditional expectations are functions of the record and the mean.
-/

set_option autoImplicit false
-- the hypotheses keep the names they have in the theorems
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV

open InteractingSLE InteractingSLE.Restart IGBlueprint.Lib.N42_1HarmonicLimit

variable {p q N : ℕ}

/-- The values of a stop in coordinates which form a standard space. -/
def stopCode (e : EReal) : Bool × Bool × ℝ := (decide (e = ⊤), decide (e = ⊥), e.toReal)

/-- The value of a stop from its coordinates. -/
def stopDecode (t : Bool × Bool × ℝ) : EReal :=
  if t.1 = true then ⊤ else if t.2.1 = true then ⊥ else (t.2.2 : EReal)

theorem stopDecode_stopCode (e : EReal) : stopDecode (stopCode e) = e := by
  induction e using EReal.rec <;> simp [stopCode, stopDecode]

theorem measurable_stopCode : Measurable stopCode := by
  have h : ∀ a : EReal, Measurable fun e : EReal => decide (e = a) := fun a => by
    have e1 : (fun e : EReal => decide (e = a)) = fun e => if e = a then true else false := by
      funext e
      by_cases he : e = a <;> simp [he]
    rw [e1]
    exact Measurable.ite (measurableSet_singleton a) measurable_const measurable_const
  exact (h ⊤).prodMk ((h ⊥).prodMk measurable_ereal_toReal)

theorem measurable_stopDecode : Measurable stopDecode := by
  refine Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_const ?_
  refine Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
    measurable_const ?_
  exact measurable_coe_real_ereal.comp (measurable_snd.comp measurable_snd)

/-- Harmonicity of a field on the complement of the sets of a record is measurable. -/
theorem measurableSet_harmonic_rest2Of (z : Fin q → ℂ) (ξ : Fin N → Fin p ⊕ Fin q) :
    MeasurableSet {a : HField × Rec2 N | HarmonicDist a.1 (rest2Of z ξ a.2)} := by
  have hsub (i : BasisIndex) :
      MeasurableSet {a : HField × Rec2 N | (localWindow i : Set ℂ) ⊆ rest2Of z ξ a.2} := by
    have he : {a : HField × Rec2 N | (localWindow i : Set ℂ) ⊆ rest2Of z ξ a.2}
        = ⋂ n : ℕ, ⋂ j : Fin N, ({a : HField × Rec2 N | live2 a.2 j}ᶜ ∪
          {a | (LQGMetric.exhaustK (localWindow i) n : Set ℂ) ⊆ (recSet z ξ j (toStop a.2))ᶜ}) := by
      ext a
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
      constructor
      · intro h n j
        by_cases hj : live2 a.2 j
        · refine Or.inr fun w hw hws => ?_
          exact (h (LQGMetric.exhaustK_subset _ _ hw)).2 (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, hws⟩⟩)
        · exact Or.inl hj
      · intro h w hw
        refine ⟨localWindow_le i hw, fun hc => ?_⟩
        obtain ⟨j, hc⟩ := mem_iUnion.1 hc
        obtain ⟨hj, hws⟩ := mem_iUnion.1 hc
        obtain ⟨n, hn⟩ := LQGMetric.exists_exhaustK_superset (localWindow i) isCompact_singleton
          (singleton_subset_iff.2 hw)
        rcases h n j with h1 | h1
        · exact h1 hj
        · exact h1 (hn (mem_singleton w)) hws
    rw [he]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun j => ?_
    refine (measurable_snd (measurableSet_live2 j)).compl.union ?_
    have hm : MeasurableSet {r : StopVals N |
        (LQGMetric.exhaustK (localWindow i) n : Set ℂ) ⊆ (recSet z ξ j r)ᶜ} :=
      measurableSet_subset_compl_closure (fun a => measurable_recPts z ξ j a)
        (LQGMetric.exhaustK (localWindow i) n).isCompact
    exact (measurable_toStop.comp measurable_snd) hm
  have he : {a : HField × Rec2 N | HarmonicDist a.1 (rest2Of z ξ a.2)}
      = ⋂ i : BasisIndex, {a | (localWindow i : Set ℂ) ⊆ rest2Of z ξ a.2 →
        IsHarmonicDistOn a.1 (localWindow i)} := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter]
    change IsHarmonicDistOn a.1 (rest2Of z ξ a.2) ↔ _
    constructor
    · intro h i hi
      exact LocalSets.IsHarmonicDistOn.mono h hi
    · exact harmonic_of_localWindows (rest2Of_open z ξ a.2).1 (rest2Of_open z ξ a.2).2
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  have hs : MeasurableSet {a : HField × Rec2 N | IsHarmonicDistOn a.1 (localWindow i)} :=
    measurable_fst (InteractingSLE.Sec5.Aux61GHist.measurableSet_isHarmonicDistOn (localWindow_le i))
  exact (hsub i).imp hs

/-- The field, the mean and the values of the stops. -/
abbrev J (N : ℕ) := HField × HField × (Fin N → ℝ≥0∞) × (Fin N → Bool × Bool × ℝ)

/-- **The mean is a function of the record**, with stops in `[-∞, ∞]`. -/
theorem full2_mean_holds {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {b : Steps} {h : Ω → HField}
    {x φ : Fin p → ℝ} {z : Fin q → ℂ} {θ : Fin q → ℝ} {η : Fin p → Ω → ℝ≥0 → ℂ}
    {ζ : Fin p → Ω → ℝ≥0∞} {γ : Fin q → Ω → Ray} {ξ : Fin N → Fin p ⊕ Fin q}
    {σ : Fin N → Ω → ℝ≥0∞} {ρ : Fin N → Ω → EReal}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (H₀ : Full2Hyp P k b h x φ z θ η ζ γ ξ σ ρ) (M : Ω → HField) (hM : AEMeasurable M P)
    (hharm : ∀ᵐ ω ∂P, HarmonicDist (M ω) (rest2 η z γ k θ ξ σ ρ ω))
    (hgreen : GreenGiven P (readSigma P (fun ω => (rec2 η ζ z γ k θ ξ σ ρ ω, M ω))) h M
      (rest2 η z γ k θ ξ σ ρ)) :
    ∀ χ : HTest, ∃ F : Rec2 N → ℝ, Measurable F ∧
      ∀ᵐ ω ∂P, M ω χ = F (rec2 η ζ z γ k θ ξ σ ρ ω) := by
  intro χ
  have hk : flowing k := H₀.hk
  have hb : b.valid := H₀.hb
  have hu := IGBlueprint.Lib.N42_1WordField.steps_mean_spec hb
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hhm : Measurable h := H₀.hh.1
  set M₁ : Ω → HField := hM.mk M with hM₁
  set σ₁ : Fin N → Ω → ℝ≥0∞ := fun j => (H₀.hm j).1.mk (σ j) with hσ₁
  set ρ₁ : Fin N → Ω → EReal := fun j => (H₀.hm j).2.mk (ρ j) with hρ₁
  have hMe : ∀ᵐ ω ∂P, M ω = M₁ ω := hM.ae_eq_mk
  have hσe : ∀ᵐ ω ∂P, ∀ j, σ j ω = σ₁ j ω := ae_all_iff.2 fun j => (H₀.hm j).1.ae_eq_mk
  have hρe : ∀ᵐ ω ∂P, ∀ j, ρ j ω = ρ₁ j ω := ae_all_iff.2 fun j => (H₀.hm j).2.ae_eq_mk
  -- the new space
  let T : Ω → J N := fun ω => (h ω, M₁ ω, fun j => σ₁ j ω, fun j => stopCode (ρ₁ j ω))
  have hT : Measurable T :=
    hhm.prodMk (hM.measurable_mk.prodMk
      ((measurable_pi_iff.2 fun j => (H₀.hm j).1.measurable_mk).prodMk
        (measurable_pi_iff.2 fun j => measurable_stopCode.comp (H₀.hm j).2.measurable_mk)))
  set ν : Measure (J N) := P.map T with hν
  have : IsProbabilityMeasure ν :=
    ⟨by rw [hν, Measure.map_apply hT MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have pullν : ∀ {Q : J N → Prop}, (∀ᵐ s ∂ν, Q s) → ∀ᵐ ω ∂P, Q (T ω) := fun hQ =>
    ae_of_ae_map hT.aemeasurable hQ
  have pushν : ∀ {Q : J N → Prop}, MeasurableSet {s | Q s} → (∀ᵐ ω ∂P, Q (T ω)) →
      ∀ᵐ s ∂ν, Q s := fun hQ hω => (ae_map_iff hT.aemeasurable hQ).2 hω
  set σ₂ : Fin N → J N → ℝ≥0∞ := fun j s => s.2.2.1 j with hσ₂
  set ρ₂ : Fin N → J N → EReal := fun j s => stopDecode (s.2.2.2 j) with hρ₂
  have hσ₂m : ∀ j, Measurable (σ₂ j) := fun j =>
    (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hρ₂m : ∀ j, Measurable (ρ₂ j) := fun j => measurable_stopDecode.comp
    ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hσT : ∀ᵐ ω ∂P, ∀ j, σ₂ j (T ω) = σ j ω := hσe.mono fun ω e j => (e j).symm
  have hρT : ∀ᵐ ω ∂P, ∀ j, ρ₂ j (T ω) = ρ j ω := hρe.mono fun ω e j =>
    (stopDecode_stopCode _).trans (e j).symm
  -- the field on the new space
  have hfst : ν.map Prod.fst = P.map h := by
    rw [hν, Measure.map_map measurable_fst hT]
    rfl
  have hlaw₂ : HasLawOn ν (Prod.fst : J N → HField) b.law :=
    ⟨measurable_fst.aemeasurable, hfst.trans H₀.hlaw.2⟩
  have hh₂ : InteractingSLE.IsGFFWithBoundaryData ν (Prod.fst : J N → HField) b.value b.changes :=
    InteractingSLE.Sec5.CfRegQ.isGFFWithBoundaryData_of_map_eq H₀.hh measurable_fst hfst.symm
  -- the lines
  choose η₂ ζ₂ hη₂ using fun i => InteractingSLE.exists_isFlowLine hk.1 hk.2 b.value b.changes hb
    (x i) (φ i) hh₂
  choose Φl hΦlm hΦl using fun i => InteractingSLE.AuditFix.ContactInputs.lemma75.{0} k hk.1 hk.2
    b.value b.changes hb (x i) (φ i)
  have hlines : ∀ᵐ ω ∂P, ∀ i, ζ₂ i (T ω) = ζ i ω ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ i ω → η₂ i (T ω) t = η i ω t := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [pullν (hΦl i ν Prod.fst hh₂ _ _ (hη₂ i)), hΦl i P h H₀.hh _ _ (H₀.hη i)]
      with ω h1 h2
    have e : ζ₂ i (T ω) = ζ i ω := h1.1.symm.trans h2.1
    refine ⟨e, fun t ht => ?_⟩
    exact (h1.2 t (e ▸ ht)).symm.trans (h2.2 t ht)
  have hpast : ∀ᵐ ω ∂P, ∀ i s, linePast (η₂ i) (ζ₂ i) s (T ω) = linePast (η i) (ζ i) s ω := by
    filter_upwards [hlines] with ω hω i s
    obtain ⟨e, he⟩ := hω i
    unfold linePast
    rw [e]
    congr 1
    funext r
    exact he _ ((ENNReal.coe_toNNReal_le_self).trans (min_le_right _ _))
  -- the rays
  have hγ := H₀.hγ
  have rays : ∀ i, ∃ γ' : J N → Ray,
      RaySample (.proper hWin b.mean) (.flow k 0 0) ν (z i) (θ i) Prod.fst γ' ∧
      ∀ᵐ ω ∂P, γ' (T ω) = γ i ω := by
    intro i
    obtain ⟨-, htop, hconn, -⟩ := IGBlueprint.Lib.N43_1Fin.half_greenian
    have hfits : (Background.proper hWin b.mean).fits (.flow k 0 0) := IGBlueprint.Lib.N43_1Fin.half_fits hb
    have hzH : z i ∈ points hWin := (hγ i).1
    set V : Window := around hWin (z i) with hV
    set c : ℝ := θ i * (Seed.flow k 0 0).σ with hc
    have hprop : properData V (fun w => b.mean (w + z i) + c) :=
      IGBlueprint.Lib.N25_1.properData_around (b := .proper hWin b.mean) hfits.1 hconn htop hzH c
    obtain ⟨-, -, hs⟩ := id (hγ i)
    have hs' : HasLawOn P (fun ω => (γ i ω, moveField V (z i) c (h ω)))
        (maximal (.flow k 0 0) V fun w => b.mean (w + z i) + c) := by
      exact (ite_eq_right htop ▸ hs : HasLawOn P _ _)
    obtain ⟨Fr, hFr, -, hFx⟩ := IGBlueprint.Lib.N78_Mri.exists_ray hk hprop
    have hFγ : ∀ᵐ ω ∂P, Fr (moveField V (z i) c (h ω)) = γ i ω := by
      rw [← hs'.2] at hFx
      exact ae_of_ae_map hs'.1 hFx
    have hmove : Measurable (moveField (U := hWin) V (z i) c) :=
      IGBlueprint.Lib.N25_1.measurable_moveField (z i) c fun w hw => by
        rw [hV, IGBlueprint.Lib.N25_6Fin.points_around htop] at hw
        exact hw
    set pr : HField → Ray × Fld V := fun f => (Fr (moveField V (z i) c f), moveField V (z i) c f)
      with hpr
    have hprm : Measurable pr := (hFr.comp hmove).prodMk hmove
    refine ⟨fun s => Fr (moveField V (z i) c s.1),
      ⟨hzH, ((hFr.comp hmove).comp measurable_fst).aemeasurable, ?_⟩, hFγ⟩
    have key : HasLawOn ν (fun s : J N => pr s.1)
        (maximal (.flow k 0 0) V fun w => b.mean (w + z i) + c) := by
      refine ⟨(hprm.comp measurable_fst).aemeasurable, ?_⟩
      have e1 : ν.map (fun s : J N => pr s.1) = (ν.map Prod.fst).map pr :=
        (Measure.map_map hprm measurable_fst).symm
      rw [e1, hfst, AEMeasurable.map_map_of_aemeasurable hprm.aemeasurable H₀.hlaw.1, ← hs'.2]
      refine Measure.map_congr (hFγ.mono fun ω e => ?_)
      exact Prod.ext e rfl
    dsimp only
    rw [ite_eq_right (show (Background.proper hWin b.mean).U ≠ ⊤ from htop)]
    exact key
  choose γ₂ hγ₂ hrays using rays
  have hrec : ∀ᵐ ω ∂P, rec2 η₂ ζ₂ z γ₂ k θ ξ σ₂ ρ₂ (T ω) = rec2 η ζ z γ k θ ξ σ ρ ω := by
    filter_upwards [hσT, hρT, hpast, ae_all_iff.2 hrays] with ω hs hr hp hg
    funext j
    unfold rec2
    rcases ξ j with i | i
    · simp only [Sum.elim_inl]
      rw [hs j, hp i]
    · simp only [Sum.elim_inr]
      unfold rayWhole rayPast
      rw [hr j, hg i]
  -- the record on the new space is a function of the field and the stops
  have hσζ₂ : ∀ j i, ξ j = .inl i → ∀ᵐ s ∂ν, σ₂ j s ≤ ζ₂ i s := by
    intro j i hj
    have h1 : ∀ᵐ s ∂ν, σ₂ j s ≤ (Φl i s.1).1 := by
      refine pushν (measurableSet_le (hσ₂m j)
        (measurable_fst.comp ((hΦlm i).comp measurable_fst))) ?_
      filter_upwards [hσT, hΦl i P h H₀.hh _ _ (H₀.hη i), H₀.hζ j i hj] with ω hs hΦ hle
      show σ₂ j (T ω) ≤ (Φl i (h ω)).1
      rw [hs j, hΦ.1]
      exact hle
    filter_upwards [h1, hΦl i ν Prod.fst hh₂ _ _ (hη₂ i)] with s h1 h2
    exact h1.trans_eq h2.1
  obtain ⟨A, hA, hAe⟩ := full2_read ν hk hb hh₂ hlaw₂ hη₂ hγ₂ ξ
  set V : J N → Rec2 N × HField := fun s =>
    (A (s.1, fun j => σ₂ j s, fun j => ρ₂ j s), s.2.1) with hV
  have hVm : Measurable V :=
    (hA.comp (measurable_fst.prodMk ((measurable_pi_iff.2 hσ₂m).prodMk
      (measurable_pi_iff.2 hρ₂m)))).prodMk (measurable_fst.comp measurable_snd)
  have hVae : (fun s => (rec2 η₂ ζ₂ z γ₂ k θ ξ σ₂ ρ₂ s, s.2.1)) =ᵐ[ν] V := by
    filter_upwards [hAe] with s hs
    exact Prod.ext (hs σ₂ ρ₂) rfl
  have hVP : ∀ᵐ ω ∂P, V (T ω) = (rec2 η ζ z γ k θ ξ σ ρ ω, M ω) := by
    filter_upwards [pullν hVae, hrec, hMe] with ω h1 h2 h3
    rw [← h1]
    exact Prod.ext h2 h3.symm
  have hrs := ae_rec2Set P hk hb H₀.hη H₀.hγ H₀.hζ (z := z) (θ := θ) (ρ := ρ)
  have hrs₂ := ae_rec2Set ν hk hb hη₂ hγ₂ hσζ₂ (z := z) (θ := θ) (ρ := ρ₂)
  have hharm₂ : ∀ᵐ s ∂ν, HarmonicDist s.2.1 (rest2 η₂ z γ₂ k θ ξ σ₂ ρ₂ s) := by
    have h1 : ∀ᵐ s ∂ν, HarmonicDist s.2.1 (rest2Of z ξ (V s).1) := by
      refine pushν (((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp hVm))
        (measurableSet_harmonic_rest2Of z ξ)) ?_
      filter_upwards [hharm, hVP, hMe, hrs] with ω h1 h2 h3 h4
      show HarmonicDist (M₁ ω) (rest2Of z ξ (V (T ω)).1)
      rw [h2, ← h3, h4.2.2.2]
      exact h1
    filter_upwards [h1, hVae, hrs₂] with s h1 h2 h3
    rw [← h3.2.2.2, show rec2 η₂ ζ₂ z γ₂ k θ ξ σ₂ ρ₂ s = (V s).1 from congrArg Prod.fst h2]
    exact h1
  have hMm₂ : Measurable fun s : J N => s.2.1 := measurable_fst.comp measurable_snd
  have hgreen₂ : GreenGiven ν
      (readSigma ν (fun s => (rec2 η₂ ζ₂ z γ₂ k θ ξ σ₂ ρ₂ s, s.2.1))) Prod.fst
      (fun s => s.2.1) (rest2 η₂ z γ₂ k θ ξ σ₂ ρ₂) := by
    refine ⟨hMm₂.aemeasurable, fun B hB => ?_, fun ψ => ?_⟩
    · refine ⟨(fun s : J N => s.2.1) ⁻¹' B, ?_, ae_of_all _ fun _ => Iff.rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨hMm₂ hB,
        (fun s => (rec2 η₂ ζ₂ z γ₂ k θ ξ σ₂ ρ₂ s, s.2.1)) ⁻¹' (univ ×ˢ B),
        ⟨univ ×ˢ B, MeasurableSet.univ.prod hB, rfl⟩, ae_of_all _ fun s => ?_⟩
      simp
    have hcis : Continuous cis := by unfold cis; fun_prop
    have ncis : ∀ y, ‖cis y‖ = 1 := fun y => Complex.norm_exp_ofReal_mul_I y
    have hf : Integrable (fun s : J N => cis (s.1 ψ)) ν :=
      (integrable_const (1 : ℝ)).mono'
        (hcis.measurable.comp ((LQGMetric.measurable_distOn_apply ψ).comp
          measurable_fst)).aestronglyMeasurable
        (ae_of_all _ fun _ => (ncis _).le)
    have hg : Integrable (fun ω => cis (h ω ψ)) P :=
      (integrable_const (1 : ℝ)).mono'
        (hcis.measurable.comp ((LQGMetric.measurable_distOn_apply ψ).comp
          hhm)).aestronglyMeasurable
        (ae_of_all _ fun _ => (ncis _).le)
    obtain ⟨κ, hκ, eκ⟩ := (stronglyMeasurable_condExp (μ := ν)
      (f := fun s : J N => cis (s.1 ψ))
      (m := MeasurableSpace.comap V inferInstance)).measurable.exists_eq_measurable_comp
    set κ₀ : Rec2 N × HField → ℂ := fun a =>
      charGaussian (a.2 ψ) (greenCov (rest2Of z ξ a.1) ψ ψ) with hκ₀
    have hκ₀m : Measurable κ₀ := by
      have h1 : Measurable fun a : Rec2 N × HField => a.2 ψ :=
        (LQGMetric.measurable_distOn_apply ψ).comp measurable_snd
      have h2 : Measurable fun a : Rec2 N × HField => greenCov (rest2Of z ξ a.1) ψ ψ :=
        (show Measurable fun r : Rec2 N => greenCov (rest2Of z ξ r) ψ ψ from
          measurable_gc_rest2Of z ξ ψ).comp measurable_fst
      simp only [hκ₀, charGaussian]
      fun_prop
    have H1 := condExp_pull P ν T hT.aemeasurable rfl V hVm (fun ω => V (T ω)) (hVm.comp hT)
      (ae_of_all _ fun _ => rfl) _ hf (fun ω => cis (h ω ψ)) (ae_of_all _ fun _ => rfl) κ hκ
      (EventuallyEq.of_eq eκ)
    have H2 := condExp_readSigma P (fun ω => (rec2 η ζ z γ k θ ξ σ ρ ω, M ω))
      (fun ω => V (T ω)) (hVP.mono fun ω e => e.symm) (hVm.comp hT) _ hg
    have hκκ : ∀ᵐ s ∂ν, κ (V s) = κ₀ (V s) := by
      refine pushν (measurableSet_eq_fun (hκ.comp hVm) (hκ₀m.comp hVm)) ?_
      filter_upwards [H1, H2, hgreen.2.2 ψ, hVP, hrs] with ω h1 h2 h3 h4 h5
      rw [← h1, ← h2, h3, h4]
      simp only [hκ₀]
      rw [h5.2.2.2]
    have e1 := condExp_readSigma ν (fun s => (rec2 η₂ ζ₂ z γ₂ k θ ξ σ₂ ρ₂ s, s.2.1)) V hVae
      hVm _ hf
    filter_upwards [e1, hκκ, hVae, hrs₂] with s h1 h2 h3 h4
    rw [h1, congrFun eκ s, Function.comp_apply, h2]
    simp only [hκ₀]
    rw [← h3]
    dsimp only
    rw [h4.2.2.2]
  obtain ⟨F, hF, hK⟩ := full2_mean_std ν k hk b hb Prod.fst hh₂ hlaw₂ x φ z θ η₂ ζ₂ γ₂ hη₂ hγ₂
    ξ σ₂ ρ₂ (fun j => (hσ₂m j).aemeasurable) (fun j => (hρ₂m j).aemeasurable) hσζ₂
    (fun s => s.2.1) hMm₂.aemeasurable hharm₂ hgreen₂ H₀.hnar χ
  refine ⟨F, hF, ?_⟩
  filter_upwards [pullν hK, hrec, hMe] with ω h1 h2 h3
  rw [h3, ← h2]
  exact h1

end IGBlueprint.PrintedIV
