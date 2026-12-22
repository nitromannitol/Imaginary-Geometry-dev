import IGBlueprint.Lib.N29_7WallsBase
import IGBlueprint.Lib.N29_2FieldIndex
import IGBlueprint.Lib.N25_1LocalExits
import LQGMetric.Field.StandardBorelRange

/-!
# A conic pair on a standard Borel space

Every conic pair has a copy on a standard Borel space: the law of the field, the two rays and
the two sampled plane rays behind them, coded by their paths. A property of the first ground
ray which holds almost surely on the copy holds almost everywhere for the law of the first
ground ray of the original sample. No measurability of the property is assumed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.ConicCanonical

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_7

/-- The sequence of a decoded ray turned by a fixed number of sheets is measurable. -/
theorem measurable_turned (j : ℤ) (n : ℕ) :
    Measurable fun c : PathCode => ((decodeRay c).addIndex j).sequence n := by
  have hgood : ∀ c, (decodeRay c).addIndex j ∈ N24_5.Good := fun c =>
    ⟨(decodeRay_good c).1.add continuous_const, (decodeRay_good c).2.1,
      (decodeRay_good c).2.2⟩
  have hR : Measurable fun c => (decodeRay c).addIndex j := by
    have heval : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
        (F : PathCode → C(ℝ, E)), Measurable F → ∀ t, Measurable fun c => F c t :=
      fun F hF t => (continuous_eval_const t).measurable.comp hF
    refine N29_2Seq.measurable_planeRay_of
      (fun t => (heval _ measurable_fst t).add_const ((j : ℝ) * fullTurn))
      (heval _ (measurable_fst.comp measurable_snd))
      (heval _ (measurable_snd.comp measurable_snd)) ?_ ?_
    · have : (fun c => decide (Continuous ((decodeRay c).addIndex j).U ∧
          Continuous ((decodeRay c).addIndex j).η)) = fun _ => true :=
        funext fun c => decide_eq_true ⟨(hgood c).1, (hgood c).2.1⟩
      rw [this]
      exact measurable_const
    · have : (fun c => decide (Continuous ((decodeRay c).addIndex j).X)) = fun _ => true :=
        funext fun c => decide_eq_true (hgood c).2.2
      rw [this]
      exact measurable_const
  exact (measurable_pi_apply n).comp
    (N29_2Seq.measurable_sequence.comp (hR.subtype_mk (h := hgood)))

theorem turned_good {e : PlaneRay} (he : e ∈ N24_5.Good) (j : ℤ) (n : ℕ) :
    (e.addIndex j).sequence n ∈ N24_5.Good := by
  refine ⟨?_, ?_, ?_⟩
  · exact (he.1.add continuous_const).comp (continuous_const.min continuous_id)
  · exact he.2.1.comp (continuous_const.min continuous_id)
  · exact he.2.2.comp (continuous_const.min continuous_id)

/-- An integral of a function of `h` over an event of `h` depends on the law of `h` alone. -/
theorem setLIntegral_law {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Ω}
    {h : Ω → Y} (hh : AEMeasurable h μ) {g : Y → ℝ≥0∞} (hg : AEMeasurable g (μ.map h))
    {A : Set Y} (hA : MeasurableSet A) :
    ∫⁻ ω in h ⁻¹' A, g (h ω) ∂μ = ∫⁻ y in A, g y ∂μ.map h := by
  have h1 : (μ.restrict (h ⁻¹' A)).map h = (μ.map h).restrict A :=
    (Measure.restrict_map_of_aemeasurable hh hA).symm
  rw [← h1, lintegral_map' (h1.symm ▸ hg.restrict) hh.restrict]

/-- A conic pair has a copy on a standard Borel space which carries the two underlying plane
rays measurably, together with the turn selected for each of them. -/
theorem conicPair_copy {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray} (hp : p.good) (hk : p.q < 4)
    (hg : conicPair p P θ h γ) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (P' : Measure Ω')
      (h' : Ω' → PlaneField) (γ' : Ω' → Fin 2 → Ray), conicPair p P' θ h' γ' ∧
      (∀ Q : Ray → Prop, (∀ᵐ x ∂P', Q (γ' x 0).ground) →
        ∀ᵐ a ∂P.map (fun x => (γ x 0).ground), Q a) ∧
      (∃ c : Ω → Ω', AEMeasurable c P ∧ P' = P.map c ∧
        ∀ᵐ x ∂P, h' (c x) = h x ∧ γ' (c x) = γ x) ∧
      Measurable h' ∧
      ∃ code : Fin 2 → Ω' → PathCode, (∀ i, Measurable (code i)) ∧
        ∀ i, ∃ J : Ω' → ℤ, Measurable J ∧ ∀ᵐ d ∂P',
          γ' d i = ((decodeRay (code i d)).addIndex (J d)).sequence ∧
            TipProps (decodeRay (code i d)):= by
  have hP : IsProbabilityMeasure P := hg.2.1
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  have hh : AEMeasurable h P := hg.2.2.1.1
  obtain ⟨κ, hκ, hdec⟩ := exists_encodeRay
  have hS : ∀ i, AEMeasurable (fun x => γ x i) P ∧ ∃ e : Ω → PlaneRay,
      HasLawOn P (fun x => (e x, reduceField p.r (moveField ⊤ 0 (θ i * p.σ) (h x)))) (entrance p) ∧
      ∀ᵐ x ∂P, ∃ j : ℤ, ((e x).addIndex j).aligned p (moveField ⊤ 0 (θ i * p.σ) (h x)) ∧
        γ x i = ((e x).addIndex j).sequence := by
    intro i
    have hS := hg.2.2.2.1 i
    simp only [RaySample, Background.plane, ↓reduceIte] at hS
    exact ⟨hS.2.1, hS.2.2⟩
  choose hγm e hlaw hal using hS
  have hem : ∀ i, AEMeasurable (e i) P := fun i => measurable_fst.comp_aemeasurable (hlaw i).1
  have hray : ∀ i, P.map (e i) = p.rayLaw := by
    intro i
    have h1 := AEMeasurable.map_map_of_aemeasurable (μ := P)
      (g := Prod.fst) measurable_fst.aemeasurable (hlaw i).1
    rw [(hlaw i).2, N24_5.map_fst_entrance hp] at h1
    exact h1.symm
  -- a measurable set of good canonical rays of full measure
  set bad := toMeasurable p.rayLaw {f | ¬ (f ∈ N24_5.Good ∧ f.generated ∧ LogProps f)} with hbad
  set E : Set PlaneRay := badᶜ with hE
  have hEm : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hEsub : ∀ f ∈ E, f ∈ N24_5.Good ∧ f.generated ∧ LogProps f := by
    intro f hf
    by_contra hne
    exact hf (subset_toMeasurable _ _ hne)
  have hEae : ∀ᵐ f ∂p.rayLaw, f ∈ E := by
    have h1 : ∀ᵐ f ∂p.rayLaw, f ∈ N24_5.Good ∧ f.generated ∧ LogProps f := by
      filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1, ae_logProps hp hk] with f h1 h2
      exact ⟨N27_1.RadCap.good_of_generated h1.1 h1.2.1, h1.1, h2⟩
    have h0 : p.rayLaw bad = 0 := by
      rw [hbad, measure_toMeasurable]
      exact ae_iff.1 h1
    exact measure_eq_zero_iff_ae_notMem.1 h0
  have hEP : ∀ i, ∀ᵐ x ∂P, e i x ∈ E := fun i => ae_of_ae_map (hem i) ((hray i).symm ▸ hEae)
  obtain ⟨J, hJm, hJ⟩ := N29_2.exists_measurable_alignedIndex_on_generated hp
  let J' : PlaneRay × PlaneField → ℤ := fun q =>
    if hq : q.1 ∈ E then J (⟨q.1, (hEsub _ hq).2.1⟩, q.2) else 0
  have hJ'm : Measurable J' := by
    have hS : MeasurableSet (Prod.fst ⁻¹' E : Set (PlaneRay × PlaneField)) := measurable_fst hEm
    refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
    · change Measurable fun q : (Prod.fst ⁻¹' E : Set (PlaneRay × PlaneField)) => J' q.1
      have e : (fun q : (Prod.fst ⁻¹' E : Set (PlaneRay × PlaneField)) => J' q.1)
          = fun q => J (⟨q.1.1, (hEsub _ q.2).2.1⟩, q.1.2) := funext fun q => dif_pos q.2
      rw [e]
      exact hJm.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp measurable_subtype_coe))
    · change Measurable fun q : ((Prod.fst ⁻¹' E)ᶜ : Set (PlaneRay × PlaneField)) => J' q.1
      have e : (fun q : ((Prod.fst ⁻¹' E)ᶜ : Set (PlaneRay × PlaneField)) => J' q.1)
          = fun _ => (0 : ℤ) := funext fun q => dif_neg q.2
      rw [e]
      exact measurable_const
  have hJ' : ∀ (f : PlaneRay) (H : PlaneField) (j : ℤ), f ∈ E → (f.addIndex j).aligned p H →
      J' (f, H) = j := by
    intro f H j hf ha
    show (if hq : f ∈ E then J (⟨f, (hEsub _ hq).2.1⟩, H) else 0) = j
    rw [dif_pos hf]
    exact hJ (⟨f, (hEsub _ hf).2.1⟩, H) j ha
  -- the canonical space
  let Ω' := PlaneField × (Fin 2 → ℕ → PathCode) × (Fin 2 → PathCode)
  let c : Ω → Ω' := fun x => (h x, fun i n => κ (γ x i n), fun i => κ (e i x))
  have hcm : AEMeasurable c P := by
    refine hh.prodMk (AEMeasurable.prodMk ?_ ?_)
    · refine aemeasurable_pi_lambda fun i => aemeasurable_pi_lambda fun n => ?_
      exact hκ.comp_aemeasurable ((measurable_pi_apply n).comp_aemeasurable (hγm i))
    · exact aemeasurable_pi_lambda fun i => hκ.comp_aemeasurable (hem i)
  set P' := P.map c with hP'
  let h' : Ω' → PlaneField := fun d => d.1
  let γ' : Ω' → Fin 2 → Ray := fun d i n => decodeRay (d.2.1 i n)
  let e' : Fin 2 → Ω' → PlaneRay := fun i d => decodeRay (d.2.2 i)
  have hh'm : Measurable h' := measurable_fst
  have hcode : ∀ i n, Measurable fun d : Ω' => d.2.1 i n := fun i n =>
    (measurable_pi_apply n).comp ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_snd))
  have hγ'm : ∀ i, Measurable fun d => γ' d i := fun i =>
    measurable_pi_iff.2 fun n => measurable_decodeRay.comp (hcode i n)
  have he'code : ∀ i, Measurable fun d : Ω' => d.2.2 i := fun i =>
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  have he'm : ∀ i, Measurable (e' i) := fun i => measurable_decodeRay.comp (he'code i)
  have hmove : ∀ s : ℝ, Measurable fun d : Ω' => moveField ⊤ 0 s (h' d) := fun s =>
    (N25_1.measurable_moveField 0 s (fun w _ => by trivial)).comp hh'm
  have hred : Measurable (reduceField (U := ⊤) p.r) := fun _ hs => hs
  have hdece : ∀ i, ∀ᵐ x ∂P, e' i (c x) = e i x := fun i =>
    (hEP i).mono fun x hx => hdec _ (hEsub _ hx).1
  have hdecγ : ∀ᵐ x ∂P, γ' (c x) = γ x := by
    have : ∀ i, ∀ᵐ x ∂P, γ' (c x) i = γ x i := by
      intro i
      filter_upwards [hal i, hEP i] with x ⟨j, _, hj⟩ hx
      funext n
      show decodeRay (κ (γ x i n)) = γ x i n
      refine hdec _ ?_
      rw [hj]
      exact turned_good (hEsub _ hx).1 j n
    filter_upwards [ae_all_iff.2 this] with x hx
    exact funext hx
  have hmap : ∀ {C : Type} [MeasurableSpace C] (F : Ω' → C), Measurable F →
      P'.map F = P.map (fun x => F (c x)) := fun F hF =>
    AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hcm
  have hhlaw : P'.map h' = P.map h := hmap h' hh'm
  have hA : ∀ i, HasLawOn P' (fun d => (e' i d, reduceField p.r (moveField ⊤ 0 (θ i * p.σ) (h' d))))
      (entrance p) := by
    intro i
    have hm : Measurable fun d =>
        (e' i d, reduceField p.r (moveField ⊤ 0 (θ i * p.σ) (h' d))) :=
      (he'm i).prodMk (hred.comp (hmove _))
    refine ⟨hm.aemeasurable, ?_⟩
    rw [hmap _ hm, ← (hlaw i).2]
    refine Measure.map_congr ((hdece i).mono fun x hx => ?_)
    show (e' i (c x), _) = (e i x, _)
    rw [hx]
  -- the sampled ray is the selected turn of its canonical ray
  have hsel : ∀ i, ∀ᵐ d ∂P', e' i d ∈ E ∧ (fun n => d.2.1 i n) =
      fun n => κ (((e' i d).addIndex (J' (e' i d, moveField ⊤ 0 (θ i * p.σ) (h' d)))).sequence n) := by
    intro i
    have hidx : Measurable fun d => J' (e' i d, moveField ⊤ 0 (θ i * p.σ) (h' d)) :=
      hJ'm.comp ((he'm i).prodMk (hmove _))
    have hF : ∀ j n, Measurable fun d : Ω' => κ (((e' i d).addIndex j).sequence n) := fun j n =>
      hκ.comp ((measurable_turned j n).comp (he'code i))
    have hR : Measurable fun d : Ω' => fun n =>
        κ (((e' i d).addIndex (J' (e' i d, moveField ⊤ 0 (θ i * p.σ) (h' d)))).sequence n) := by
      refine measurable_pi_iff.2 fun n => fun s hs => ?_
      have : (fun d : Ω' => κ (((e' i d).addIndex
          (J' (e' i d, moveField ⊤ 0 (θ i * p.σ) (h' d)))).sequence n)) ⁻¹' s
          = ⋃ j : ℤ, (fun d => J' (e' i d, moveField ⊤ 0 (θ i * p.σ) (h' d))) ⁻¹' {j}
            ∩ (fun d : Ω' => κ (((e' i d).addIndex j).sequence n)) ⁻¹' s := by
        ext d
        simp
      rw [this]
      exact MeasurableSet.iUnion fun j =>
        (hidx (measurableSet_singleton j)).inter (hF j n hs)
    have hset : MeasurableSet {d : Ω' | e' i d ∈ E ∧ (fun n => d.2.1 i n) =
        fun n => κ (((e' i d).addIndex
          (J' (e' i d, moveField ⊤ 0 (θ i * p.σ) (h' d)))).sequence n)} :=
      (he'm i hEm).inter (measurableSet_eq_fun (measurable_pi_iff.2 (hcode i)) hR)
    refine (ae_map_iff hcm hset).2 ?_
    filter_upwards [hal i, hEP i, hdece i] with x ⟨j, ha, hj⟩ hx hd
    rw [hd]
    refine ⟨hx, ?_⟩
    have hJj := hJ' _ _ j hx ha
    funext n
    show κ (γ x i n) = κ (((e i x).addIndex (J' (e i x, moveField ⊤ 0 (θ i * p.σ) (h x)))).sequence n)
    rw [hJj, hj]
  have hal' : ∀ i, ∀ᵐ d ∂P', ∃ j : ℤ,
      ((e' i d).addIndex j).aligned p (moveField ⊤ 0 (θ i * p.σ) (h' d)) ∧
        γ' d i = ((e' i d).addIndex j).sequence := by
    intro i
    have h1 : ∀ᵐ d ∂P', ∃ j : ℤ, ((e' i d).addIndex j).aligned p
        (reduceField p.r (moveField ⊤ 0 (θ i * p.σ) (h' d))).rep :=
      ae_of_ae_map (hA i).1 ((hA i).2.symm ▸ N28_3.ae_entrance_aligned hp)
    filter_upwards [h1, hsel i] with d ⟨j, hj⟩ ⟨hdE, hdγ⟩
    have hgen := (hEsub _ hdE).2.1
    have hrep' : reduceField p.r
          (reduceField p.r (moveField ⊤ 0 (θ i * p.σ) (h' d))).rep
        = reduceField p.r (moveField ⊤ 0 (θ i * p.σ) (h' d)) :=
      (N25_2Pin.rep_spec (V := ⊤) Set.univ_nonempty hr
        (reduceField p.r (moveField ⊤ 0 (θ i * p.σ) (h' d)))).1
    obtain ⟨m, hm⟩ := N25_2Pin.reduce_eq_iff.1 hrep'
    have hf := (N24_5Ray.atTip_of_generated hgen 0).1
    have ha := N29_1.aligned_add_int hf hj m
    rw [← hm] at ha
    refine ⟨j + m, ha, ?_⟩
    have hJj := hJ' _ _ (j + m) hdE ha
    funext n
    show decodeRay (d.2.1 i n) = ((e' i d).addIndex (j + m)).sequence n
    have h2 := congrFun hdγ n
    rw [hJj] at h2
    rw [h2]
    exact hdec _ (turned_good (hEsub _ hdE).1 (j + m) n)
  have hb1 : StandardBorelSpace PlaneField :=
    inferInstanceAs (StandardBorelSpace (LQGMetric.DistOn ⊤))
  have hb2 : StandardBorelSpace PathCode := inferInstance
  have hb3 : StandardBorelSpace Ω' := inferInstanceAs
    (StandardBorelSpace (PlaneField × (Fin 2 → ℕ → PathCode) × (Fin 2 → PathCode)))
  refine ⟨Ω', inferInstance, hb3, P', h', γ', ?_, ?_, ⟨c, hcm, hP', hdecγ.mono fun x hx =>
    ⟨rfl, hx⟩⟩, hh'm, fun i d => d.2.2 i, he'code, fun i =>
    ⟨fun d => J' (e' i d, moveField ⊤ 0 (θ i * p.σ) (h' d)),
      hJ'm.comp ((he'm i).prodMk (hmove _)), (hsel i).mono fun d hd => ⟨?_, ?_⟩⟩⟩
  · refine ⟨hg.1, ⟨by rw [hP', Measure.map_apply_of_aemeasurable hcm MeasurableSet.univ, preimage_univ,
      measure_univ]⟩, ⟨hh'm.aemeasurable, ?_⟩, fun i => ?_, ?_⟩
    · exact hhlaw.trans hg.2.2.1.2
    · simp only [RaySample, Background.plane, ↓reduceIte]
      exact ⟨(hg.2.2.2.1 i).1, (hγ'm i).aemeasurable, e' i, hA i, hal' i⟩
    · obtain ⟨K, ⟨-, -, hKm, hKp, hKj⟩, hKi⟩ := hg.2.2.2.2
      have hγm' : Measurable γ' := measurable_pi_iff.2 hγ'm
      refine ⟨K, ⟨hh'm.aemeasurable, hγm'.aemeasurable, hhlaw.symm ▸ hKm, hhlaw.symm ▸ hKp,
        fun A B hA' hB => ?_⟩, hhlaw.symm ▸ hKi⟩
      have hKB : AEMeasurable (fun y => K y B) (P.map h) :=
        (Measure.measurable_coe hB).comp_aemeasurable hKm
      have e1 : P' {d | h' d ∈ A ∧ γ' d ∈ B} = P {x | h x ∈ A ∧ γ x ∈ B} := by
        have hs : MeasurableSet {d : Ω' | h' d ∈ A ∧ γ' d ∈ B} := (hh'm hA').inter (hγm' hB)
        rw [hP', Measure.map_apply_of_aemeasurable hcm hs]
        refine measure_congr ?_
        filter_upwards [hdecγ] with x hx
        show (h x ∈ A ∧ γ' (c x) ∈ B) = (h x ∈ A ∧ γ x ∈ B)
        rw [hx]
      refine e1.trans ((hKj A B hA' hB).trans ?_)
      refine (setLIntegral_law (g := fun y => K y B) hh hKB hA').trans ?_
      refine Eq.trans ?_ (setLIntegral_law (g := fun y => K y B) hh'm.aemeasurable
        (hhlaw.symm ▸ hKB) hA').symm
      rw [hhlaw]
  · intro Q hQ
    have h1 : ∀ᵐ d ∂P', Q (groundOf (decodeRay (d.2.2 0))) := by
      filter_upwards [hQ, hal' 0, hsel 0] with d hd ⟨j, _, hj⟩ ⟨hdE, _⟩
      have := ground_of_sample (hEsub _ hdE).2.2.toTipProps hj
      rwa [this] at hd
    have hfin : IsFiniteMeasure P' := by rw [hP']; infer_instance
    have h2 : ∀ᵐ z ∂P'.map (fun d => d.2.2 0), Q (groundOf (decodeRay z)) :=
      AeFactor.ae_map_of_ae (p := fun z => Q (groundOf (decodeRay z))) (he'code 0) h1
    have h3 : P'.map (fun d => d.2.2 0) = p.rayLaw.map κ := by
      rw [hmap _ (he'code 0), ← hray 0, AEMeasurable.map_map_of_aemeasurable hκ.aemeasurable (hem 0)]
      rfl
    rw [h3] at h2
    have h4 : ∀ᵐ f ∂p.rayLaw, Q (groundOf (decodeRay (κ f))) := ae_of_ae_map hκ.aemeasurable h2
    refine ae_ground_of_canonical hp hk hg ?_
    filter_upwards [h4, hEae] with f hf hfE
    rwa [hdec _ (hEsub _ hfE).1] at hf

  · funext n
    show decodeRay (d.2.1 i n) =
      ((e' i d).addIndex (J' (e' i d, moveField ⊤ 0 (θ i * p.σ) (h' d)))).sequence n
    have h2 := congrFun hd.2 n
    rw [h2]
    exact hdec _ (turned_good (hEsub _ hd.1).1 _ n)
  · exact (hEsub _ hd.1).2.2.toTipProps

/-- **A conic pair has a copy on a standard Borel space**, and an almost sure property of the
first ground ray on the copy holds for the law of the first ground ray of the sample. -/
theorem conicPair_canonical {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray} (hp : p.good) (hk : p.q < 4)
    (hg : conicPair p P θ h γ) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (h' : Ω' → PlaneField)
      (γ' : Ω' → Fin 2 → Ray), conicPair p P' θ h' γ' ∧
      ∀ Q : Ray → Prop, (∀ᵐ x ∂P', Q (γ' x 0).ground) →
        ∀ᵐ a ∂P.map (fun x => (γ x 0).ground), Q a := by
  obtain ⟨Ω', m, -, P', h', γ', hc, hQ, -⟩ := conicPair_copy hp hk hg
  exact ⟨Ω', m, P', h', γ', hc, hQ⟩

end IGBlueprint.Lib.ConicCanonical
