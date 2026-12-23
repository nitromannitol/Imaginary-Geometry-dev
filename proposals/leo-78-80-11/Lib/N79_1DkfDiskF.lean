import IGBlueprint.Lib.N79_1DkfDiskE
import IGBlueprint.Lib.N79_2LiftRead

/-! Taken over from the other group: `IGBlueprint/Lib/N79_1DiskFollowed.lean`, branch `group-a/open-pieces`, commit a7d34a9e, text and names unchanged (lines 3021 to 3818); the last theorem `disk_followed` is `N79_1Dkf.diskFollowStep`. -/

set_option autoImplicit false


section File_GapLaw

/-!
# The gap of a typical stub (part `StubGapAC` of the root of `followed_gap`)

A property of the gap at the capacity time `1` which holds for almost every configuration of the entrance pair holds for
Lebesgue almost every gap. No measurability of the property is asked.

This module is compiled alone: it reaches the tree's `S77OrderedData`, which the text of the definitions inlines.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.FollowedGap
open IGBlueprint IGBlueprint.Lib

/- copy of `gap_law_at`: its module reaches the tree's `S77SupportData`, inlined here -/
open InteractingSLE in
/-- The law of the gap at the cut `s`. -/
theorem gap_law_at {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (s : ℝ) : (wpLaw q ρ μ).map (fun a => a.X s) = gapLaw q ρ μ := by
  have hst0 : Measurable fun a : PlaneRay => IGBlueprint.Lib.N73_1Fin.st s a := IGBlueprint.Lib.N73_1Fin.measurable_st s
  have := (IGBlueprint.Lib.N73_1Fin.wp_law μ hq hρ).1
  have h6 := IGBlueprint.Lib.N73_1Fin.wp_state (μ := μ) hq hρ s
  have hg1 := (IGBlueprint.Lib.N20_0.gapLaw_probability (μ := μ) hq hρ).1
  have hU : uniformPhase univ = 1 := by
    have h7 : (wpLaw q ρ μ).map (IGBlueprint.Lib.N73_1Fin.st s) univ = 1 := by
      rw [Measure.map_apply hst0 MeasurableSet.univ, preimage_univ]; exact measure_univ
    rw [h6, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := gapLaw q ρ μ), mul_one] at h7
    exact h7
  have h9 := congrArg (fun Q : Measure (ℂ × ℝ) => Q.map Prod.snd) h6
  change ((wpLaw q ρ μ).map (IGBlueprint.Lib.N73_1Fin.st s)).map Prod.snd = (uniformPhase.prod (gapLaw q ρ μ)).map Prod.snd at h9
  rw [Measure.map_map measurable_snd hst0, Measure.map_snd_prod, hU, one_smul] at h9
  exact h9

/-- **Images of null sets on a standard space.** -/
theorem ae_map_of_ae_standard {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (h : Ω → ℝ) (hh : Measurable h) (S : Set ℝ) (hS : ∀ᵐ ω ∂ν, h ω ∈ S) :
    ∀ᵐ g ∂ν.map h, g ∈ S := by
  set M := toMeasurable ν {ω | h ω ∉ S} with hM
  have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM0 : ν M = 0 := by
    rw [hM, measure_toMeasurable]
    exact ae_iff.1 hS
  have hc : (ν.map h) ⊗ₘ condDistrib id h ν = ν.map fun ω => (h ω, ω) :=
    compProd_map_condDistrib hh.aemeasurable aemeasurable_id
  have hpair : Measurable fun ω => (h ω, ω) := hh.prodMk measurable_id
  have h1 : ∀ᵐ z ∂(ν.map h) ⊗ₘ condDistrib id h ν, z.2 ∉ M ∧ h z.2 = z.1 := by
    rw [hc]
    have hm : MeasurableSet {z : ℝ × Ω | z.2 ∉ M ∧ h z.2 = z.1} :=
      (hMm.compl.preimage measurable_snd).inter (measurableSet_eq_fun (hh.comp measurable_snd) measurable_fst)
    rw [ae_map_iff hpair.aemeasurable hm]
    have h2 : ∀ᵐ ω ∂ν, ω ∉ M := measure_eq_zero_iff_ae_notMem.1 hM0
    exact h2.mono fun ω hω => ⟨hω, rfl⟩
  have h3 := Measure.ae_ae_of_ae_compProd h1
  have : IsProbabilityMeasure ((condDistrib id h ν) 0) := inferInstance
  filter_upwards [h3] with g hg
  obtain ⟨ω, hω, he⟩ := hg.exists
  have hmem : h ω ∈ S := by
    by_contra hn
    exact hω (subset_toMeasurable _ _ hn)
  exact he ▸ hmem

/-- The same through a measurable code of the configurations. -/
theorem ae_map_of_ae_coded {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (P : Measure X) [IsFiniteMeasure P] (ψ : X → Ω) (hψ : Measurable ψ) (Φ : Ω → X) (hΦ : Measurable Φ)
    (hid : ∀ᵐ x ∂P, Φ (ψ x) = x) (f : X → ℝ) (hf : Measurable f) (S : Set ℝ) (hS : ∀ᵐ x ∂P, f x ∈ S) :
    ∀ᵐ g ∂P.map f, g ∈ S := by
  set B := {x | f x ∉ S} ∪ {x | Φ (ψ x) ≠ x} with hB
  have hB0 : P B = 0 := measure_union_null (ae_iff.1 hS) (ae_iff.1 hid)
  set M := toMeasurable P B with hM
  have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM0 : P M = 0 := by rw [hM, measure_toMeasurable, hB0]
  have hsub : B ⊆ M := subset_toMeasurable _ _
  have h1 : (P.map ψ) (Φ ⁻¹' M) = 0 := by
    rw [Measure.map_apply hψ (hMm.preimage hΦ)]
    have h2 : ψ ⁻¹' (Φ ⁻¹' M) ⊆ M := by
      intro x hx
      by_cases h : Φ (ψ x) = x
      · have hx' : Φ (ψ x) ∈ M := hx
        rwa [h] at hx'
      · exact hsub (Or.inr h)
    exact measure_mono_null h2 hM0
  have h3 : ∀ᵐ ω ∂P.map ψ, f (Φ ω) ∈ S := by
    refine ae_iff.2 (measure_mono_null ?_ h1)
    intro ω hω
    exact hsub (Or.inl hω)
  have h4 := ae_map_of_ae_standard (P.map ψ) (fun ω => f (Φ ω)) (hf.comp hΦ) S h3
  have h5 : (P.map ψ).map (fun ω => f (Φ ω)) = P.map f := by
    have h6 : (fun ω => f (Φ ω)) = f ∘ Φ := rfl
    rw [h6, Measure.map_map (hf.comp hΦ) hψ]
    exact Measure.map_congr (hid.mono fun x hx => by simp only [Function.comp, hx])
  rwa [h5] at h4

/-! ### The entrance pair -/

/-- the code of a plane ray with continuous paths -/
abbrev RayCode := C(ℝ, ℝ) × C(ℝ, ℝ) × C(ℝ, ℂ)

def contOr {E : Type} [TopologicalSpace E] [Zero E] (f : ℝ → E) : C(ℝ, E) :=
  if h : Continuous f then ⟨f, h⟩ else ContinuousMap.const ℝ 0

def decodeRay (c : RayCode) : PlaneRay := ⟨c.1, c.2.1, c.2.2⟩

theorem measurable_coords : Measurable fun a : PlaneRay => (a.U, a.X, a.η,
    decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
  comap_measurable _

theorem measurable_U (t : ℝ) : Measurable fun a : PlaneRay => a.U t :=
  (measurable_pi_apply t).comp measurable_coords.fst

theorem measurable_X (t : ℝ) : Measurable fun a : PlaneRay => a.X t :=
  (measurable_pi_apply t).comp measurable_coords.snd.fst

theorem measurable_eta (t : ℝ) : Measurable fun a : PlaneRay => a.η t :=
  (measurable_pi_apply t).comp measurable_coords.snd.snd.fst

theorem measurableSet_cont :
    MeasurableSet {a : PlaneRay | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X} := by
  have h1 : MeasurableSet {a : PlaneRay | decide (Continuous a.U ∧ Continuous a.η) = true} :=
    measurable_coords.snd.snd.snd.fst (measurableSet_singleton true)
  have h2 : MeasurableSet {a : PlaneRay | decide (Continuous a.X) = true} :=
    measurable_coords.snd.snd.snd.snd (measurableSet_singleton true)
  simp only [decide_eq_true_eq] at h1 h2
  exact h1.inter h2

theorem measurable_decodeRay : Measurable decodeRay := by
  have hb : ∀ c : RayCode, (Continuous (decodeRay c).U ∧ Continuous (decodeRay c).η) ∧ Continuous (decodeRay c).X :=
    fun c => ⟨⟨c.1.continuous, c.2.2.continuous⟩, c.2.1.continuous⟩
  refine measurable_comap_iff.2 ?_
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)))
  · exact Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp measurable_fst
  · exact Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp measurable_snd.fst
  · exact Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp measurable_snd.snd
  · have e : (fun c : RayCode => decide (Continuous (decodeRay c).U ∧ Continuous (decodeRay c).η)) = fun _ => true :=
      funext fun c => decide_eq_true (hb c).1
    change Measurable fun c : RayCode => decide (Continuous (decodeRay c).U ∧ Continuous (decodeRay c).η)
    rw [e]; exact measurable_const
  · have e : (fun c : RayCode => decide (Continuous (decodeRay c).X)) = fun _ => true :=
      funext fun c => decide_eq_true (hb c).2
    change Measurable fun c : RayCode => decide (Continuous (decodeRay c).X)
    rw [e]; exact measurable_const

theorem measurable_contOr {E : Type} [TopologicalSpace E] [Zero E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [TopologicalSpace.IsCompletelyMetrizableSpace E]
    (F : PlaneRay → ℝ → E) (hF : ∀ t, Measurable fun a => F a t) (hs : MeasurableSet {a | Continuous (F a)}) :
    Measurable fun a => contOr (F a) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have e : (fun a => contOr (F a) t) = fun a => if Continuous (F a) then F a t else 0 := by
    funext a
    unfold contOr
    by_cases h : Continuous (F a)
    · rw [dif_pos h, if_pos h]; rfl
    · rw [dif_neg h, if_neg h]; rfl
  rw [e]
  exact Measurable.ite hs (hF t) measurable_const

/-- the law of the gap at the capacity time one -/
theorem map_gap (p : Seed) (hp : p.good) :
    (entrance p).map (fun x => x.1.X 1) = gapLaw p.q p.ρ p.μ := by
  have e : (fun x : PlaneRay × WPField p.r => x.1.X 1) = (fun a : PlaneRay => a.X 1) ∘ Prod.fst := rfl
  rw [e, ← Measure.map_map (measurable_X 1) measurable_fst, N24_5.Closed.map_fst_entrance hp]
  exact gap_law_at hp.1 hp.2 1

/-- **`StubGapInside`.** -/
theorem stub_gap_inside (p : Seed) (hp : p.good) : ∀ᵐ x ∂entrance p, x.1.X 1 ∈ Ioo 0 (2 * π) := by
  have hf : Measurable fun x : PlaneRay × WPField p.r => x.1.X 1 := (measurable_X 1).comp measurable_fst
  have h : ∀ᵐ g ∂gapLaw p.q p.ρ p.μ, g ∈ Ioo 0 (2 * π) :=
    ae_iff.2 (IGBlueprint.Lib.N20_0.gapLaw_probability (μ := p.μ) hp.1 hp.2).2
  rw [← map_gap p hp] at h
  exact ae_of_ae_map hf.aemeasurable h

/-- **`StubGapAC`.** -/
theorem stub_gap_ac (p : Seed) (hp : p.good) (S : Set ℝ) (hS : ∀ᵐ x ∂entrance p, x.1.X 1 ∈ S) :
    ∀ᵐ g ∂volume.restrict (Ioo 0 (2 * π)), g ∈ S := by
  have hq : 0 < p.q := hp.1
  have hρ : -2 < p.ρ := hp.2
  have hr : 0 < p.r := IGBlueprint.Lib.N21_2.seed_r_pos hp
  have := N24_5.Closed.isProb_entrance hp
  have hfst := N24_5.Closed.map_fst_entrance hp
  have hgen := (N24_5.Closed.isEntrance hp).2.2.1
  have hwp : ∀ᵐ a ∂p.rayLaw, Continuous a.X :=
    ((IGBlueprint.Lib.N73_1Fin.wp_law p.μ hq hρ).2.1).mono fun a ha => ha.2.1
  have hXc : ∀ᵐ x ∂entrance p, Continuous x.1.X := by
    rw [← hfst] at hwp
    exact ae_of_ae_map measurable_fst.aemeasurable hwp
  have hcont : ∀ᵐ x ∂entrance p, Continuous x.1.U ∧ Continuous x.1.X ∧ Continuous x.1.η := by
    filter_upwards [hgen, hXc] with x hx hX
    have hU : Continuous x.1.U := continuous_iff_continuousAt.2 fun t =>
      ((hx.2 (t + 1)).1.2.1 : ContinuousOn x.1.U (Iic (t + 1))).continuousAt (Iic_mem_nhds (by linarith))
    have he : Continuous x.1.η := continuous_iff_continuousAt.2 fun t =>
      ((hx.2 (t + 1)).1.2.2.1 : ContinuousOn x.1.η (Iic (t + 1))).continuousAt (Iic_mem_nhds (by linarith))
    exact ⟨hU, hX, he⟩
  have hc := measurableSet_cont
  -- the code
  set ψ : PlaneRay × WPField p.r → RayCode × Fld ⊤ := fun x =>
    (if (Continuous x.1.U ∧ Continuous x.1.η) ∧ Continuous x.1.X then
      (contOr x.1.U, contOr x.1.X, contOr x.1.η) else 0, x.2.rep) with hψdef
  set Φ : RayCode × Fld ⊤ → PlaneRay × WPField p.r := fun c => (decodeRay c.1, reduceField p.r c.2) with hΦdef
  have : StandardBorelSpace (Fld ⊤) := LQGMetric.standardBorelSpace_distOn _
  have hψ : Measurable ψ := by
    refine Measurable.prodMk ?_ ((IGBlueprint.Lib.N21_2.measurable_rep hr).comp measurable_snd)
    have hgood : Measurable fun a : PlaneRay => if (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X then
        (contOr a.U, contOr a.X, contOr a.η) else (0 : RayCode) := by
      classical
      have hsub : Measurable fun a : {a : PlaneRay | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X} =>
          ((contOr a.1.U, contOr a.1.X, contOr a.1.η) : RayCode) := by
        have key : ∀ {E : Type} [TopologicalSpace E] [Zero E] [MeasurableSpace E] [BorelSpace E]
            [SecondCountableTopology E] [TopologicalSpace.IsCompletelyMetrizableSpace E] (F : PlaneRay → ℝ → E),
            (∀ t, Measurable fun a => F a t) →
            (∀ a : PlaneRay, ((Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X) → Continuous (F a)) →
            Measurable fun a : {a : PlaneRay | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X} =>
              contOr (F a.1) := by
          intro E _ _ _ _ _ _ F hF hFc
          refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
          have e : (fun a : {a : PlaneRay | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X} => contOr (F a.1) t)
              = fun a => F a.1 t := by
            funext a
            unfold contOr
            rw [dif_pos (hFc a.1 a.2)]
            rfl
          rw [e]
          exact (hF t).comp measurable_subtype_coe
        exact (key (fun a => a.U) measurable_U fun a h => h.1.1).prodMk
          ((key (fun a => a.X) measurable_X fun a h => h.2).prodMk
            (key (fun a => a.η) measurable_eta fun a h => h.1.2))
      exact Measurable.dite (s := {a : PlaneRay | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X}) hsub
        (measurable_const (a := (0 : RayCode))) hc
    exact hgood.comp measurable_fst
  have hΦ : Measurable Φ :=
    (measurable_decodeRay.comp measurable_fst).prodMk
      ((show Measurable (reduceField (U := ⊤) p.r) from fun _ h => h).comp measurable_snd)
  have hid : ∀ᵐ x ∂entrance p, Φ (ψ x) = x := by
    filter_upwards [hcont] with x hx
    have h : (Continuous x.1.U ∧ Continuous x.1.η) ∧ Continuous x.1.X := ⟨⟨hx.1, hx.2.2⟩, hx.2.1⟩
    refine Prod.ext ?_ ?_
    · change decodeRay (ψ x).1 = x.1
      have e : (ψ x).1 = (contOr x.1.U, contOr x.1.X, contOr x.1.η) := by
        simp only [hψdef, if_pos h]
      rw [e]
      unfold decodeRay contOr
      simp only [dif_pos hx.1, dif_pos hx.2.1, dif_pos hx.2.2]
      rfl
    · exact IGBlueprint.Lib.N21_2.reduce_rep hr x.2
  have hf : Measurable fun x : PlaneRay × WPField p.r => x.1.X 1 := (measurable_X 1).comp measurable_fst
  have h1 := ae_map_of_ae_coded (entrance p) ψ hψ Φ hΦ hid (fun x => x.1.X 1) hf S hS
  rw [map_gap p hp] at h1
  exact (IGBlueprint.Lib.N38_6Fin.restrict_ac_gapLaw p.μ hq hρ).ae_le h1

end IGBlueprint.FollowedGap


end
end File_GapLaw

/- The section `File_LiftRead` of the source is word for word the module `N79_2LiftRead`, which is imported. -/

section File_Join

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines

/-- `StubEvent`. -/
theorem stubEvent (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (hpg : PlaneGraph (.flow p.q 0 0))
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (hℓ : LiftRead p L ℓ) : StubEvent p L := by
  have hAlong : StubAlong p ℓ (TopologicalSpace.denseSeq ℂ) :=
    stubAlong_of p ℓ _ (partLine p hp) (partField p hp L hL ℓ hℓ)
      (partFollow_all p _ hp hpg (TopologicalSpace.denseRange_denseSeq ℂ))
  have hgood : (planeSeed p).good := ⟨hp.1.1, neg_two_lt_rho hp⟩
  have hcan : ∀ᵐ x ∂entrance (planeSeed p), x.1.canonical := (Classical.epsilon_spec (n21_2 _ hgood).2).2.2.1
  obtain ⟨Φ, hΦ⟩ := stub_chartMeas p hp
  exact stubEvent_of_parts p hp L hL ℓ hℓ (hcan.mono fun x hx => recConf_record p.ρ hx)
    (TopologicalSpace.denseSeq ℂ) (TopologicalSpace.denseRange_denseSeq ℂ)
    (stub_rel p hp L hL ℓ hℓ) (stub_charts p hp L hL hpg ℓ hℓ) hAlong Φ hΦ
    (stub_goodNull p hp L hL hpg ℓ hℓ Φ hΦ)

/-- `followed_gap`: for almost every gap, every coupling started at that gap follows the rays. -/
theorem followed_gap (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    (hpg : PlaneGraph (.flow p.q 0 0)) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 (2 * π)), ∀ w : ℝ,
      FollowedFor p L (CircleWord.reciprocal w (w + x - 2 * π) p.ρ) := by
  have hgood : (planeSeed p).good := ⟨hp.1.1, neg_two_lt_rho hp⟩
  obtain ⟨ℓ, hℓm, hℓae⟩ := IGBlueprint.Lib.N79_2LiftRead.lift_read p hp L hL
  have hℓ : LiftRead p L ℓ := ⟨hℓm, hℓae⟩
  have hstub : StubFollowed p L :=
    stubFollowed_of_event p hp L hL (stubEvent p hp L hL hpg ℓ hℓ)
  have hmerge : MergeFamilies p L :=
    merge_of_field p hp L hL (fieldRaysMerge_of_parts p hp (shortHelpersAll p.q hp.1) familyExists (rayBasics p hp)
      (rayStops p hp hpg) (freshDense p hp) (staysMerged p hp))
  exact followed_gap_of_parts p hp L hL hstub hmerge (ray_turn p hp hpg L hL)
    (IGBlueprint.FollowedGap.stub_gap_ac (planeSeed p) hgood) (IGBlueprint.FollowedGap.stub_gap_inside (planeSeed p) hgood)

/-- **Piece: restart at the first time of gap `x`.** `τ` is the first time the gap is `x` (a stopping time,
`recordStop_levelStop`), where the restart clause of 21.1 applies and the word cut there has gap `x`. If the coupling
started at the gap `x` follows the rays, then every coupling follows them after `τ`, at the points not on the line at
`τ` (the rays move with the chart; q-lines.md MERGE (e)). -/
theorem followed_at_hit (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (x : ℝ) (hx : x ∈ Ioo 0 (2 * π))
    (hG : ∀ w : ℝ, FollowedFor p L (CircleWord.reciprocal w (w + x - 2 * π) p.ρ)) (w v : ℝ)
    (ho : (CircleWord.reciprocal w v p.ρ).ordered) (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0})
    (Z : ℕ → ℂ) (hZ : Ω ⊆ closure (range Z ∩ Ω)) (T : ℝ≥0) (hpg : PlaneGraph (.flow p.q 0 0)) :
    ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ), ∀ t : ℝ≥0,
      y.1.oneGap (IGBlueprint.Lib.N20_1.levelStop (x - 2 * π) 0 T y.1) = x - 2 * π →
      IGBlueprint.Lib.N20_1.levelStop (x - 2 * π) 0 T y.1 < t → radialTip y.1.W t ∈ Ω →
      radialTip y.1.W t ∉ y.1.trace (IGBlueprint.Lib.N20_1.levelStop (x - 2 * π) 0 T y.1) →
      FollowedAt p ((CircleWord.reciprocal w v p.ρ).strength p.q) Ω Z y.1 y.2 t := by
  have hq : flowing p.q := hp.1
  have hρ : -2 < p.ρ := by
    have h1 := hp.2.1
    have h2 := hp.2.2
    have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hq.1)
    have h3 : 0 < p.r / lam p.q := div_pos (h1.trans h2) hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right
      rw [sub_div]; ring
    rw [e]; linarith
  exact IGBlueprint.Lib.N79_1FollowedRestart.ae_follows_after (C := refC p) hq hpg hρ hL hx hΩ hΩD Z T
    (fun w' Ω' hΩ' hΩ'D Z' hZ' => hG w' Ω' hΩ' hΩ'D Z' hZ') hZ w v ho

/-- **Restart at the gap `x`**: after every time at which the gap is `x`, from the first such time. -/
theorem followed_after (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (x : ℝ) (hx : x ∈ Ioo 0 (2 * π))
    (hG : ∀ w : ℝ, FollowedFor p L (CircleWord.reciprocal w (w + x - 2 * π) p.ρ)) (w v : ℝ)
    (ho : (CircleWord.reciprocal w v p.ρ).ordered) (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0})
    (Z : ℕ → ℂ) (hZ : Ω ⊆ closure (range Z ∩ Ω)) (hpg : PlaneGraph (.flow p.q 0 0)) :
    ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ), ∀ t₀ t : ℝ≥0, y.1.V 0 t₀ + 2 * π - y.1.W t₀ = x → t₀ < t →
      radialTip y.1.W t ∈ Ω → radialTip y.1.W t ∉ y.1.trace t₀ →
      FollowedAt p ((CircleWord.reciprocal w v p.ρ).strength p.q) Ω Z y.1 y.2 t := by
  have hq : 0 < p.q := hp.1.1
  have hρ : -2 < p.ρ := by
    have h1 := hp.2.1
    have h2 := hp.2.2
    have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
    have h3 : 0 < p.r / lam p.q := div_pos (h1.trans h2) hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right
      rw [sub_div]; ring
    rw [e]; linarith
  have hk : ¬(CircleWord.reciprocal w v p.ρ).killed := by
    set a : CircleWord := CircleWord.reciprocal w v p.ρ with had
    have hk : ¬ a.killed := by
      have hle : ∀ x : ℝ, -2 < a.atGap x := by
        intro x
        have hsub : Subsingleton a.Idx := by
          show Subsingleton (Fin 1)
          infer_instance
        have hu : (Finset.univ : Finset a.Idx) = {⟨0, Nat.one_pos⟩} :=
          Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun j _ => Subsingleton.elim _ _⟩
        unfold CircleWord.atGap
        rw [hu, Finset.sum_singleton]
        split
        · exact hρ
        · norm_num
      rintro (h | h)
      · exact absurd h (not_le.2 (hle _))
      · exact absurd h (not_le.2 (hle _))
    exact hk
  have hcont : ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ), Continuous y.1.oneGap := by
    have h : ∀ᵐ r ∂radial p.q (0 / Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ), Continuous r.oneGap := by
      filter_upwards [IGBlueprint.Lib.N21_1Pair.ae_radial_live_cuts (μ := 0 / Real.sqrt p.q) hq ho hk] with r hr
      exact (hr.1.2 0).sub hr.1.1
    have e := ((hL.2 _ ho).1).1
    rw [← e] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hT := ae_all_iff.2 fun n : ℕ =>
    followed_at_hit p hp L hL x hx hG w v ho Ω hΩ hΩD Z hZ (n : ℝ≥0) hpg
  filter_upwards [hT, hcont] with y hy hc t₀ t hgap ht htΩ hoff
  obtain ⟨n, hn⟩ := exists_nat_gt t₀
  set τ := IGBlueprint.Lib.N20_1.levelStop (x - 2 * π) 0 (n : ℝ≥0) y.1 with hτ
  have hb : y.1.oneGap t₀ = x - 2 * π := by
    unfold Radial.oneGap; linarith
  have hle : τ ≤ t₀ :=
    (IGBlueprint.Lib.N20_1.levelStop_le_iff hc hn).2 ⟨t₀, ⟨zero_le, le_rfl⟩, hb⟩
  have hval : y.1.oneGap τ = x - 2 * π := by
    have hcl : IsClosed (insert (n : ℝ≥0) (Icc 0 (n : ℝ≥0) ∩ y.1.oneGap ⁻¹' {x - 2 * π})) :=
      singleton_union ▸ isClosed_singleton.union (isClosed_Icc.inter (isClosed_singleton.preimage hc))
    have hm : τ ∈ insert (n : ℝ≥0) (Icc 0 (n : ℝ≥0) ∩ y.1.oneGap ⁻¹' {x - 2 * π}) :=
      hcl.csInf_mem (insert_nonempty _ _) (OrderBot.bddBelow _)
    rcases mem_insert_iff.1 hm with h | h
    · exact absurd (h ▸ hle) (not_le.2 hn)
    · exact h.2
  exact hy n t hval (hle.trans_lt ht) htΩ
    (fun h => hoff (image_mono (Icc_subset_Icc_right hle) h))

/-- `disk_followed` with the plane graph property as a hypothesis. -/
theorem disk_followed_of_graph (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (w v : ℝ)
    (ho : (CircleWord.reciprocal w v p.ρ).ordered) (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0})
    (Z : ℕ → ℂ) (hZ : Ω ⊆ closure (range Z ∩ Ω))
    (hpg : PlaneGraph (.flow p.q 0 0)) :
    ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ),
      DiskFollowed p ((CircleWord.reciprocal w v p.ρ).strength p.q) Ω Z y.1 y.2 := by
  have hq : 0 < p.q := hp.1.1
  have hρ : -2 < p.ρ := by
    have h1 := hp.2.1
    have h2 := hp.2.2
    have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
    have h3 : 0 < p.r / lam p.q := div_pos (h1.trans h2) hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right
      rw [sub_div]; ring
    rw [e]; linarith
  -- the good gaps, and a countable dense set of them
  set G : Set ℝ := {x | x ∈ Ioo 0 (2 * π) ∧
    ∀ w : ℝ, FollowedFor p L (CircleWord.reciprocal w (w + x - 2 * π) p.ρ)} with hG
  have hdense : Ioo 0 (2 * π) ⊆ closure G := by
    intro x hx
    rw [mem_closure_iff]
    intro U hU hxU
    by_contra hne
    have h0 : volume (U ∩ Ioo 0 (2 * π)) ≠ 0 :=
      ((hU.inter isOpen_Ioo).measure_pos volume ⟨x, hxU, hx⟩).ne'
    have h1 := (ae_restrict_iff' measurableSet_Ioo).1 (followed_gap p hp L hL hpg)
    refine h0 (measure_mono_null ?_ (ae_iff.1 h1))
    intro y hy h
    exact hne ⟨y, hy.1, hy.2, h hy.2⟩
  obtain ⟨S, hSG, hSc, hGS⟩ : ∃ S : Set ℝ, S ⊆ G ∧ S.Countable ∧ G ⊆ closure S :=
    (TopologicalSpace.IsSeparable.of_separableSpace G).exists_countable_dense_subset
  have hSd : Ioo 0 (2 * π) ⊆ closure S := hdense.trans (closure_minimal hGS isClosed_closure)
  have hafter : ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ), ∀ x ∈ S, ∀ t₀ t : ℝ≥0,
      y.1.V 0 t₀ + 2 * π - y.1.W t₀ = x → t₀ < t → radialTip y.1.W t ∈ Ω → radialTip y.1.W t ∉ y.1.trace t₀ →
      FollowedAt p ((CircleWord.reciprocal w v p.ρ).strength p.q) Ω Z y.1 y.2 t :=
    (ae_ball_iff hSc).2 fun x hx =>
      followed_after p hp L hL x (hSG hx).1 (hSG hx).2 w v ho Ω hΩ hΩD Z hZ hpg
  have hmove : ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ), y.1.valid ∧ y.1.life ≠ 0 ∧
      ∀ t : ℝ≥0, 0 < t → ∀ D' : Set ℝ, Ioo 0 (2 * π) ⊆ closure D' →
        ∃ s < t, y.1.V 0 s + 2 * π - y.1.W s ∈ D' := by
    have h := IGBlueprint.Lib.N79_1GapMoves.ae_gap_moves (μ := 0 / Real.sqrt p.q) hq hρ ho
    have e := ((hL.2 _ ho).1).1
    rw [← e] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  filter_upwards [hafter, hmove] with y hy hm t ht htΩ N hN e he
  have hnorm : ‖radialTip y.1.W t‖ < 1 := by
    have h := (hΩD htΩ).1
    rwa [IGBlueprint.D, mem_ball_zero_iff] at h
  obtain ⟨s, hs, hoff⟩ := IGBlueprint.Lib.N79_1GapMoves.exists_notMem_trace hm.1 hm.2.1 hnorm
  obtain ⟨t₀, ht₀, hS⟩ := hm.2.2 (min s t) (lt_min hs ht) S hSd
  exact hy _ hS t₀ t rfl (ht₀.trans_le (min_le_right _ _)) htΩ
    (hoff t₀ (ht₀.le.trans (min_le_left _ _))) N hN e he


end IGBlueprint.QLines
end
end File_Join
