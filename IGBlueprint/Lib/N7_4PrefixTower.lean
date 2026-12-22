import IGBlueprint.Lib.N7_4RandomLocality
import IGBlueprint.Lib.N7_4OppFactor
import IGBlueprint.Lib.N7_4DownFiber
import IGBlueprint.Lib.N7_4TwoWallOrderB
import IGBlueprint.Lib.N7_4ZipConj
import IGBlueprint.Lib.N7_4SampleStage
import IGBlueprint.Lib.N7_4PocketReader
import IGBlueprint.Lib.N42_1StrandGeometry
import IGBlueprint.Lib.N42_1OutwardCode
import IGBlueprint.Lib.N4_5CapacityRead
import IGBlueprint.Lib.N6_1Thr
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N30_1Subparts
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N14_3Strict
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N5_3FieldShift
import IGBlueprint.Lib.N6_4Bank
import IGBlueprint.Lib.N42_1UpdateExact
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N42_1StageCurve
import IGBlueprint.Lib.LiftedFuture
import IGBlueprint.Lib.N4_5E
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N6_4Tip
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1PhysicalMarks
import IGBlueprint.Lib.N42_1SurvivingMarks
import InteractingSLE.Spec.Supplement.GB7aB
import IGBlueprint.S05
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import IGBlueprint.Lib.N7_4CurveTools

/-!
# Node 7.4: Prefixes read from traces, and transfer through conditional laws
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open QuantumZipper (H Hbar)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-- **Borel trace-inclusion prefix lemma**: for simple curves `X, Y` starting at `pt 0` with
`X.finish ≠ pt 0`, `X.finish ≠ Y.finish`, and `∀ q : ℚ ∈ [0, 1], X.run q ∈ Y.trace`,
`X` is a genuine nontrivial proper prefix `Y.part 0 s` (`s ∈ Ioo 0 1`). -/
theorem prefix_of_trace_sub {X Y : Curve} (hXs : X.Simple) (hYs : Y.Simple)
    (hX0 : X.start = pt 0) (hY0 : Y.start = pt 0)
    (hXfn0 : X.finish ≠ pt 0) (hXfnY : X.finish ≠ Y.finish)
    (hsub_q : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ 1 → X.run q ∈ Y.trace) :
    ∃ s ∈ Ioo (0 : ℝ) 1, X = Y.part 0 s := by
  have htr_sub : X.trace ⊆ Y.trace := by
    rintro _ ⟨t, ht, rfl⟩
    have hcl : IsClosed Y.trace := N9_8.isClosed_trace Y
    have hcont : ContinuousOn X.run (Icc 0 1) := N1_2.continuousOn_run X
    -- Approximate `t ∈ [0, 1]` by rationals in `[0, 1]`!
    have hmem_cl : t ∈ closure {r : ℝ | ∃ q : ℚ, (q : ℝ) = r ∧ 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      rcases lt_or_eq_of_le ht.2 with hlt1 | rfl
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right t hε) (show t < 1 from hlt1))
        exact ⟨(q : ℝ), ⟨q, rfl, ht.1.trans hq1.le, (hq2.trans_le (min_le_right _ _)).le⟩,
          by rw [Real.dist_eq, abs_of_neg (sub_neg.2 hq1)]; linarith [min_le_left (t + ε) 1]⟩
      · exact ⟨1, ⟨1, by norm_num, by norm_num, by norm_num⟩, by simp [hε]⟩
    have hsub_Icc : {r : ℝ | ∃ q : ℚ, (q : ℝ) = r ∧ 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1} ⊆ Icc (0 : ℝ) 1 := by
      rintro _ ⟨q, rfl, h1, h2⟩; exact ⟨h1, h2⟩
    have h1 : X.run t ∈ closure (X.run '' {r : ℝ | ∃ q : ℚ, (q : ℝ) = r ∧ 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}) :=
      (hcont.image_closure_subset_closure_image (by exact subset_closure))
        ⟨t, ⟨ht, hmem_cl⟩, rfl⟩
    refine hcl.closure_subset_iff.2 ?_ h1
    rintro _ ⟨_, ⟨q, rfl, h1, h2⟩, rfl⟩; exact hsub_q q h1 h2
  -- Extract the unique parameter `s ∈ (0, 1)` with `Y.run s = X.finish`!
  obtain ⟨s, hs, hYs_eq⟩ := htr_sub ⟨1, unitInterval.one_mem, rfl⟩
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h0 => hXfn0 (by rw [← curve_finish_eq_run_one, ← hYs_eq, ← h0, ← curve_start_eq_run_zero, hY0])
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h1 => hXfnY (by rw [← curve_finish_eq_run_one, ← hYs_eq, h1, curve_finish_eq_run_one])
  refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
  -- For simple curves `X, Y`, `X.start = Y.start`, `X.finish = Y.run s`, `X.trace ⊆ Y.trace` implies `X = Y.part 0 s`!
  have hYpart_s : (Y.part 0 s).Simple := N4_5B.simple_part hYs le_rfl hs0 hs.2
  have htr_part : X.trace = (Y.part 0 s).trace := by
    -- By connectedness of `X.trace` inside `Y.trace` (`Y.rep` is a homeomorphism `I ≃ₜ Y.trace`!):
    have hY_homeo := homeo_of_simple hYs
    let g : unitInterval → unitInterval := fun u => hY_homeo.symm ⟨X.run u, htr_sub ⟨u, u.2, rfl⟩⟩
    have hg_cont : Continuous g :=
      hY_homeo.symm.continuous.comp ((N1_2.continuousOn_run X).restrict.subtype_mk _)
    have hg0 : (g 0 : ℝ) = 0 := by
      have h1 : Y.rep (g 0) = Y.rep 0 := by
        have := congrArg Subtype.val (hY_homeo.apply_symm_apply ⟨X.run 0, htr_sub ⟨0, unitInterval.zero_mem, rfl⟩⟩)
        simpa [g, curve_start_eq_run_zero, curve_start_eq_rep_zero, hX0, hY0] using this
      exact congrArg Subtype.val (N7_1C.injective_rep hYs h1)
    have hg1 : (g 1 : ℝ) = s := by
      have h1 : Y.rep (g 1) = Y.rep ⟨s, hs⟩ := by
        have := congrArg Subtype.val (hY_homeo.apply_symm_apply ⟨X.run 1, htr_sub ⟨1, unitInterval.one_mem, rfl⟩⟩)
        simpa [g, curve_finish_eq_run_one, hYs_eq] using this
      exact congrArg Subtype.val (N7_1C.injective_rep hYs h1)
    have hg_inj : Function.Injective g := fun u₁ u₂ heq => by
      have h1 := congrArg (fun v => (hY_homeo v).1) heq
      simp only [g, Homeomorph.apply_symm_apply] at h1
      exact Subtype.ext (hXs u₁.2 u₂.2 h1)
    have hg_mono : StrictMono (fun u : unitInterval => (g u : ℝ)) := by
      have hsm : StrictMonoOn (fun t : ℝ => (g ⟨t, by
          exact if ht : t ∈ Icc 0 1 then ht else unitInterval.zero_mem⟩ : ℝ)) (Icc 0 1) ∨
        StrictAntiOn (fun t : ℝ => (g ⟨t, by
          exact if ht : t ∈ Icc 0 1 then ht else unitInterval.zero_mem⟩ : ℝ)) (Icc 0 1) := by
        have hcont_r : ContinuousOn (fun u : unitInterval => (g u : ℝ)) univ :=
          (continuous_subtype_val.comp hg_cont).continuousOn
        -- Directly: `Continuous.strictMono_of_inj` on `Icc 0 1`!
        let fR : ℝ → ℝ := fun t => (g (Set.projIcc 0 1 zero_le_one t) : ℝ)
        have hfRc : ContinuousOn fR (Icc 0 1) :=
          (continuous_subtype_val.comp (hg_cont.comp continuous_projIcc)).continuousOn
        have hfRi : InjOn fR (Icc 0 1) := fun t₁ ht₁ t₂ ht₂ he => by
          have he' : g ⟨t₁, ht₁⟩ = g ⟨t₂, ht₂⟩ := Subtype.ext (by simpa [fR, Set.projIcc_of_mem zero_le_one ht₁, Set.projIcc_of_mem zero_le_one ht₂] using he)
          exact congrArg Subtype.val (hg_inj he')
        rcases hfRc.strictMonoOn_of_injOn_Icc zero_le_one hfRi with hm | ha
        · left; intro a ha b hb hab; simpa [fR, Set.projIcc_of_mem zero_le_one ha, Set.projIcc_of_mem zero_le_one hb, ha, hb] using hm ha hb hab
        · right; intro a ha b hb hab; simpa [fR, Set.projIcc_of_mem zero_le_one ha, Set.projIcc_of_mem zero_le_one hb, ha, hb] using ha ha hb hab
      rcases hsm with hm | ha
      · intro u v huv; simpa [u.2, v.2] using hm u.2 v.2 huv
      · exfalso; have := ha unitInterval.zero_mem unitInterval.one_mem zero_lt_one
        simp only [unitInterval.zero_mem, unitInterval.one_mem, ↓reduceDIte] at this
        change (g 1 : ℝ) < (g 0 : ℝ) at this; linarith [hg0, hg1, hs0]
    ext p; constructor
    · rintro ⟨t, ht, rfl⟩
      rw [N15_1.trace_part Y le_rfl hs0.le hs.2]
      have hgle0 : (0 : ℝ) ≤ (g ⟨t, ht⟩ : ℝ) := by rw [← hg0]; exact hg_mono.monotone (show (0 : unitInterval) ≤ ⟨t, ht⟩ from ht.1)
      have hgle1 : (g ⟨t, ht⟩ : ℝ) ≤ s := by rw [← hg1]; exact hg_mono.monotone (show ⟨t, ht⟩ ≤ (1 : unitInterval) from ht.2)
      refine ⟨(g ⟨t, ht⟩ : ℝ), ⟨hgle0, hgle1⟩, ?_⟩
      have := congrArg Subtype.val (hY_homeo.apply_symm_apply ⟨X.run t, htr_sub ⟨t, ht, rfl⟩⟩)
      simpa [g] using this
    · rw [N15_1.trace_part Y le_rfl hs0.le hs.2]
      rintro ⟨r, hr, rfl⟩
      have hcr : ContinuousOn (fun t : ℝ => (g (Set.projIcc 0 1 zero_le_one t) : ℝ)) (Icc 0 1) :=
        (continuous_subtype_val.comp (hg_cont.comp continuous_projIcc)).continuousOn
      have hr_in : r ∈ Icc ((g (Set.projIcc 0 1 zero_le_one 0) : ℝ)) ((g (Set.projIcc 0 1 zero_le_one 1) : ℝ)) := by
        simpa [Set.projIcc_of_mem zero_le_one unitInterval.zero_mem, Set.projIcc_of_mem zero_le_one unitInterval.one_mem, hg0, hg1] using hr
      obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hcr hr_in
      refine ⟨t, ht, ?_⟩
      have h1 : (g ⟨t, ht⟩ : ℝ) = r := by simpa [Set.projIcc_of_mem zero_le_one ht] using hgt
      have h2 := congrArg Subtype.val (hY_homeo.apply_symm_apply ⟨X.run t, htr_sub ⟨t, ht, rfl⟩⟩)
      have h3 : Y.run (g ⟨t, ht⟩ : ℝ) = X.run t := by simpa [g] using h2
      rw [← h3, h1]
  exact eq_of_simple_trace_ends hXs hYpart_s htr_part
    (by rw [hX0, N31_6.start_part Y le_rfl hs0.le hs.2, hY0])
    (by rw [N31_6.finish_part Y le_rfl hs0.le hs.2, hYs_eq])

/-- **Blackwell–Mackey / Doob–Dynkin Borel factorization on Standard Borel spaces**:
if `X : Ω → β` and `Z : Ω → α` are measurable into `StandardBorelSpace`s (`Nonempty α`),
and on a full-measure set `G` (`μ G = 1`), `X ω₁ = X ω₂ → Z ω₁ = Z ω₂`, then there exists a
Borel measurable `Φ : β → α` with `Z =ᵐ[μ] Φ ∘ X`! -/
theorem exists_measurable_factor_of_ae_det {Ω α β : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} {Z : Ω → α} (hXm : Measurable X) (hZm : Measurable Z)
    {G : Set Ω} (hGm : MeasurableSet G) (hG1 : μ Gᶜ = 0)
    (hdet : ∀ ω₁ ∈ G, ∀ ω₂ ∈ G, X ω₁ = X ω₂ → Z ω₁ = Z ω₂) :
    ∃ Φ : β → α, Measurable Φ ∧ Z =ᵐ[μ] Φ ∘ X := by
  -- Disintegrate `μ.map (fun ω => (X ω, ω))` into `(μ.map X) ⊗ₘ λ` via `condKernel`!
  let π : Measure (β × Ω) := μ.map (fun ω => (X ω, ω))
  haveI : IsProbabilityMeasure π := (Measure.isProbabilityMeasure_map_iff (hXm.prodMk measurable_id).aemeasurable).2 inferInstance
  let κ : Kernel β Ω := π.condKernel
  have hfst : π.fst = μ.map X := by
    rw [Measure.fst, Measure.map_map measurable_fst (hXm.prodMk measurable_id)]; rfl
  -- On `π.fst`-a.e. `x`, `κ x` concentrates on `G ∩ X ⁻¹' {x}`!
  have hGX_ae : ∀ᵐ x ∂π.fst, ∀ᵐ ω ∂κ x, ω ∈ G ∧ X ω = x := by
    have hset_m : MeasurableSet {p : β × Ω | p.2 ∈ G ∧ X p.2 = p.1} :=
      (measurable_snd hGm).inter (measurableSet_eq_fun (hXm.comp measurable_snd) measurable_fst)
    have hπ_ae : ∀ᵐ p ∂π, p.2 ∈ G ∧ X p.2 = p.1 := by
      refine (ae_map_iff (hXm.prodMk measurable_id).aemeasurable hset_m).2 ?_
      have hG_ae : ∀ᵐ ω ∂μ, ω ∈ G := by rw [ae_iff]; exact hG1
      filter_upwards [hG_ae] with ω hω; exact ⟨hω, rfl⟩
    rw [← π.disintegrate κ] at hπ_ae
    exact Measure.ae_ae_of_ae_compProd hπ_ae
  -- Embed `α` into `ℝ` via `embeddingReal α` and average `Real.arctan (e (Z ω))` against `κ x`!
  let e := embeddingReal α
  have he := measurableEmbedding_embeddingReal α
  let c : β → ℝ := fun x => ∫ ω, Real.arctan (e (Z ω)) ∂κ x
  have hcm : Measurable c := by
    have hf : StronglyMeasurable (fun p : β × Ω => Real.arctan (e (Z p.2))) :=
      (Real.continuous_arctan.measurable.comp (he.measurable.comp (hZm.comp measurable_snd))).stronglyMeasurable
    exact hf.integral_kernel_prod_right
  have htan : Measurable Real.tan := by
    rw [show Real.tan = fun x => Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  let Φ : β → α := fun x => he.invFun (Real.tan (c x))
  have hΦm : Measurable Φ := he.measurable_invFun.comp (htan.comp hcm)
  refine ⟨Φ, hΦm, ?_⟩
  have hZ_eq_pi : ∀ᵐ p : β × Ω ∂π, Z p.2 = Φ p.1 := by
    rw [← π.disintegrate κ]
    have hE_m : MeasurableSet {p : β × Ω | Z p.2 = Φ p.1} :=
      measurableSet_eq_fun (hZm.comp measurable_snd) (hΦm.comp measurable_fst)
    rw [Measure.ae_compProd_iff hE_m]
    filter_upwards [hGX_ae] with x hx
    have hne : (G ∩ X ⁻¹' {x}).Nonempty := by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
      have h0 : κ x univ = 0 := by
        have : ∀ᵐ ω ∂κ x, False := hx.mono fun ω hω => by
          have : ω ∈ (∅ : Set Ω) := hem ▸ hω; exact this
        rw [ae_iff] at this; simpa using this
      exact one_ne_zero (measure_univ (μ := κ x) ▸ h0).symm
    obtain ⟨ω₀, hω₀G, hω₀X⟩ := hne
    have hZ_const : ∀ᵐ ω ∂κ x, Z ω = Z ω₀ :=
      hx.mono fun ω ⟨hωG, hωX⟩ => hdet ω hωG ω₀ hω₀G (hωX.trans hω₀X.symm)
    have hc_eq : c x = Real.arctan (e (Z ω₀)) := by
      dsimp [c]
      rw [integral_congr_ae (hZ_const.mono fun ω h => by rw [h]), integral_const, probReal_univ, one_smul]
    have hΦ_eq : Φ x = Z ω₀ := by
      dsimp [Φ]; rw [hc_eq, Real.tan_arctan, he.leftInverse_invFun]
    filter_upwards [hZ_const] with ω hω
    exact hω.trans hΦ_eq.symm
  exact ae_of_ae_map (hXm.prodMk measurable_id).aemeasurable hZ_eq_pi

/-- **Tower-disintegration transfer (`ae_of_tower_disintegrate`)**:
eliminates ALL joint-measurability requirements on `FixedPolySamples` (`P_Z`) and
`PocketPolySamples` (`P_X`) when proving a Borel event `E` on a Standard Borel space `Ω`!
If `Z =ᵐ[μ] Φ ∘ X`, `P_Z(z, ·)` holds `κ_Z z`-a.s. for `μ.map Z`-a.e. `z`, `P_X(x, ·)` holds
`κ_X x`-a.s. for `μ.map X`-a.e. `x`, and `Z ω = z → X ω = x → P_Z z ω → P_X x ω → ω ∈ E`,
then `∀ᵐ ω ∂μ, ω ∈ E`! -/
theorem ae_of_tower_disintegrate {Ω α β : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} {Z : Ω → α} {Φ : β → α}
    (hXm : Measurable X) (hZm : Measurable Z) (hΦm : Measurable Φ)
    (hZ_eq : Z =ᵐ[μ] Φ ∘ X)
    {E : Set Ω} (hEm : MeasurableSet E)
    {P_Z : α → Ω → Prop} {P_X : β → Ω → Prop}
    (hPZ : ∀ᵐ z ∂μ.map Z, ∀ᵐ ω ∂(μ.map (fun ω => (Z ω, ω))).condKernel z, P_Z z ω)
    (hPX : ∀ᵐ x ∂μ.map X, ∀ᵐ ω ∂(μ.map (fun ω => (X ω, ω))).condKernel x, P_X x ω)
    (hdet : ∀ z x ω, Z ω = z → X ω = x → P_Z z ω → P_X x ω → ω ∈ E) :
    ∀ᵐ ω ∂μ, ω ∈ E := by
  let π_Z : Measure (α × Ω) := μ.map (fun ω => (Z ω, ω))
  let π_X : Measure (β × Ω) := μ.map (fun ω => (X ω, ω))
  haveI : IsProbabilityMeasure π_Z := (Measure.isProbabilityMeasure_map_iff (hZm.prodMk measurable_id).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure π_X := (Measure.isProbabilityMeasure_map_iff (hXm.prodMk measurable_id).aemeasurable).2 inferInstance
  let κ_Z : Kernel α Ω := π_Z.condKernel
  let κ_X : Kernel β Ω := π_X.condKernel
  have hfst_Z : π_Z.fst = μ.map Z := by
    rw [Measure.fst, Measure.map_map measurable_fst (hZm.prodMk measurable_id)]; rfl
  have hfst_X : π_X.fst = μ.map X := by
    rw [Measure.fst, Measure.map_map measurable_fst (hXm.prodMk measurable_id)]; rfl
  -- Disintegrate `μ.map X` along `Φ : β → α` into `(μ.map Z) ⊗ₘ ν`!
  let π_Φ : Measure (α × β) := (μ.map X).map (fun x => (Φ x, x))
  haveI : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure π_Φ := (Measure.isProbabilityMeasure_map_iff (hΦm.prodMk measurable_id).aemeasurable).2 inferInstance
  let ν : Kernel α β := π_Φ.condKernel
  have hfst_Φ : π_Φ.fst = μ.map Z := by
    rw [Measure.fst, Measure.map_map measurable_fst (hΦm.prodMk measurable_id),
      Measure.map_map hΦm hXm]
    exact (Measure.map_congr hZ_eq).symm
  -- Tower identity: `κ_Z z = (κ_X ∘ₖ ν) z` for `μ.map Z`-a.e. `z`!
  let K_Z : Kernel α Ω := κ_X ∘ₖ ν
  have hG_KZ : Given μ Z id (fun z => K_Z z) := by
    refine ⟨hZm.aemeasurable, measurable_id.aemeasurable, K_Z.measurable.aemeasurable,
      Eventually.of_forall fun z => inferInstance, fun A B hA hB => ?_⟩
    have h1 : μ {ω | Z ω ∈ A ∧ ω ∈ B} = μ {ω | Φ (X ω) ∈ A ∧ ω ∈ B} := by
      refine measure_congr ?_
      filter_upwards [hZ_eq] with ω hω
      exact propext ⟨fun h => ⟨hω ▸ h.1, h.2⟩, fun h => ⟨hω.symm ▸ h.1, h.2⟩⟩
    rw [h1]
    have h2 : μ {ω | Φ (X ω) ∈ A ∧ ω ∈ B} = π_X ((Φ ⁻¹' A) ×ˢ B) := by
      rw [Measure.map_apply (hXm.prodMk measurable_id) ((hΦm hA).prod hB)]; rfl
    rw [h2, ← π_X.disintegrate κ_X, Measure.compProd_apply_prod (hΦm hA) hB, hfst_X]
    have h3 : ∫⁻ x in Φ ⁻¹' A, κ_X x B ∂μ.map X = ∫⁻ p in A ×ˢ univ, κ_X p.2 B ∂π_Φ := by
      rw [setLIntegral_map (hA.prod MeasurableSet.univ) ((κ_X.measurable_coe hB).comp measurable_snd)
        (hΦm.prodMk measurable_id)]
      rfl
    rw [h3, ← π_Φ.disintegrate ν, ← lintegral_indicator (hA.prod MeasurableSet.univ),
      Measure.lintegral_compProd (((κ_X.measurable_coe hB).comp measurable_snd).indicator (hA.prod MeasurableSet.univ)),
      hfst_Φ]
    rw [← setLIntegral_map hA (K_Z.measurable_coe hB) hZm, ← lintegral_indicator hA]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz]
      have : (fun x => (A ×ˢ (univ : Set β)).indicator (fun p : α × β => κ_X p.2 B) (z, x)) =
          fun x => κ_X x B := funext fun x => by simp [Set.indicator, hz]
      rw [this, Kernel.comp_apply' _ _ _ hB]
    · rw [Set.indicator_of_notMem hz]
      have : (fun x => (A ×ˢ (univ : Set β)).indicator (fun p : α × β => κ_X p.2 B) (z, x)) =
          fun _ => 0 := funext fun x => by simp [Set.indicator, hz]
      rw [this, lintegral_zero]
  have hG_κZ : Given μ Z id (fun z => κ_Z z) := by
    refine ⟨hZm.aemeasurable, measurable_id.aemeasurable, κ_Z.measurable.aemeasurable,
      Eventually.of_forall fun z => inferInstance, fun A B hA hB => ?_⟩
    have h1 : μ {ω | Z ω ∈ A ∧ ω ∈ B} = π_Z (A ×ˢ B) := by
      rw [Measure.map_apply (hZm.prodMk measurable_id) (hA.prod hB)]; rfl
    rw [h1, ← π_Z.disintegrate κ_Z, Measure.compProd_apply_prod hA hB, hfst_Z,
      ← setLIntegral_map hA (κ_Z.measurable_coe hB) hZm]
  have hK_eq_ae : ∀ᵐ z ∂μ.map Z, K_Z z = κ_Z z :=
    given_unique_of_fst_eq hG_KZ hG_κZ
  -- Lift the `μ.map X`-a.e. property `Q_X x := ∀ᵐ ω ∂κ_X x, P_X x ω ∧ X ω = x ∧ Z ω = Φ x` onto `ν z` via Borel null superset!
  have hXZ_ae : ∀ᵐ x ∂μ.map X, ∀ᵐ ω ∂κ_X x, X ω = x ∧ Z ω = Φ x := by
    have hm : MeasurableSet {p : β × Ω | X p.2 = p.1 ∧ Z p.2 = Φ p.1} :=
      (measurableSet_eq_fun (hXm.comp measurable_snd) measurable_fst).inter
        (measurableSet_eq_fun (hZm.comp measurable_snd) (hΦm.comp measurable_fst))
    have h1 : ∀ᵐ p ∂π_X, X p.2 = p.1 ∧ Z p.2 = Φ p.1 := by
      refine (ae_map_iff (hXm.prodMk measurable_id).aemeasurable hm).2 ?_
      filter_upwards [hZ_eq] with ω hω; exact ⟨rfl, hω⟩
    rw [← π_X.disintegrate κ_X] at h1
    simpa [hfst_X] using Measure.ae_ae_of_ae_compProd h1
  let Q_X : β → Prop := fun x => ∀ᵐ ω ∂κ_X x, P_X x ω ∧ X ω = x ∧ Z ω = Φ x
  have hQX_ae : ∀ᵐ x ∂μ.map X, Q_X x := by
    filter_upwards [hPX, hXZ_ae] with x h1 h2
    filter_upwards [h1, h2] with ω hω1 hω2; exact ⟨hω1, hω2⟩
  obtain ⟨M₀, hM₀_sub, hM₀_m, hM₀_0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQX_ae)
  have hν_M₀ : ∀ᵐ z ∂μ.map Z, ν z M₀ = 0 := by
    have hint : ∫⁻ z, ν z M₀ ∂μ.map Z = 0 := by
      rw [← hfst_Φ]
      have h1 : ∫⁻ z, ν z M₀ ∂π_Φ.fst = π_Φ (univ ×ˢ M₀) := by
        rw [← π_Φ.disintegrate ν, Measure.compProd_apply_prod MeasurableSet.univ hM₀_m, setLIntegral_univ]
      rw [h1, Measure.map_apply (hΦm.prodMk measurable_id) (MeasurableSet.univ.prod hM₀_m)]
      exact hM₀_0
    exact (lintegral_eq_zero_iff (ν.measurable_coe hM₀_m)).1 hint
  have hν_Φ : ∀ᵐ z ∂μ.map Z, ∀ᵐ x ∂ν z, Φ x = z := by
    have hm : MeasurableSet {p : α × β | Φ p.2 = p.1} :=
      measurableSet_eq_fun (hΦm.comp measurable_snd) measurable_fst
    have h1 : ∀ᵐ p ∂π_Φ, Φ p.2 = p.1 := (ae_map_iff (hΦm.prodMk measurable_id).aemeasurable hm).2
      (Eventually.of_forall fun _ => rfl)
    rw [← π_Φ.disintegrate ν] at h1
    simpa [hfst_Φ] using Measure.ae_ae_of_ae_compProd h1
  -- Conclude `μ Eᶜ = 0` by integrating `K_Z z Eᶜ = 0` over `μ.map Z`!
  rw [ae_iff]
  have hμ_eq : μ Eᶜ = ∫⁻ z, K_Z z Eᶜ ∂μ.map Z := by
    have h := hG_KZ.2.2.2.2 univ Eᶜ MeasurableSet.univ hEm.compl
    simpa [setLIntegral_univ, lintegral_map (K_Z.measurable_coe hEm.compl) hZm] using h
  rw [hμ_eq]
  refine lintegral_eq_zero_iff (K_Z.measurable_coe hEm.compl) |>.2 ?_
  filter_upwards [hK_eq_ae, hPZ, hν_M₀, hν_Φ] with z hKz hPZz hM0z hΦz
  obtain ⟨N_z, hNz_sub, hNz_m, hNz_0⟩ := exists_measurable_superset_of_null (ae_iff.1 hPZz)
  have hκX_Nz : ∀ᵐ x ∂ν z, κ_X x N_z = 0 := by
    have hint : ∫⁻ x, κ_X x N_z ∂ν z = 0 := by
      rw [← Kernel.comp_apply' _ _ _ hNz_m]; exact hKz.symm ▸ hNz_0
    exact (lintegral_eq_zero_iff (κ_X.measurable_coe hNz_m)).1 hint
  rw [Kernel.comp_apply' _ _ _ hEm.compl]
  refine (lintegral_eq_zero_iff (κ_X.measurable_coe hEm.compl)).2 ?_
  filter_upwards [hκX_Nz, (ae_iff.2 hM0z), hΦz] with x hNx hxM hΦx
  have hQX : Q_X x := by by_contra hn; exact hxM (hM₀_sub hn)
  have hPZz_x : ∀ᵐ ω ∂κ_X x, P_Z z ω := by
    rw [ae_iff]; exact measure_mono_null hNz_sub hNx
  have hE_x : ∀ᵐ ω ∂κ_X x, ω ∈ E := by
    filter_upwards [hQX, hPZz_x] with ω ⟨hPXω, hXω, hZω⟩ hPZω
    exact hdet z x ω (hZω.trans hΦx) hXω hPZω hPXω
  exact ae_iff.1 hE_x

/-! ### 3. Comparison 2: Step-by-step ambient-to-pocket cursor coupling on `restrictedPaired p k` -/

/-- **Fiberwise absolute continuity of `condKernel` (`ae_condKernel_ac_of_ac`)**:
if `μ ≪ ν` are finite measures on a Standard Borel space `Ω` and `Z : Ω → α` is measurable,
then `μ.map Z ≪ ν.map Z` AND for `(μ.map Z)`-a.e. `z`, the conditional kernel of `μ` given `Z = z`
is absolutely continuous with respect to the conditional kernel of `ν` given `Z = z`. -/
theorem ae_condKernel_ac_of_ac {Ω α : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace α]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hac : μ ≪ ν) {Z : Ω → α} (hZm : Measurable Z) :
    let π_μ := μ.map (fun ω => (Z ω, ω))
    let π_ν := ν.map (fun ω => (Z ω, ω))
    μ.map Z ≪ ν.map Z ∧
    ∀ᵐ z ∂μ.map Z, π_μ.condKernel z ≪ π_ν.condKernel z := by
  intro π_μ π_ν
  haveI : IsFiniteMeasure π_μ := Measure.isFiniteMeasure_map μ _
  haveI : IsFiniteMeasure π_ν := Measure.isFiniteMeasure_map ν _
  have hfst_μ : π_μ.fst = μ.map Z := by
    rw [Measure.fst, Measure.map_map measurable_fst (hZm.prodMk measurable_id)]; rfl
  have hfst_ν : π_ν.fst = ν.map Z := by
    rw [Measure.fst, Measure.map_map measurable_fst (hZm.prodMk measurable_id)]; rfl
  have hmap_ac : μ.map Z ≪ ν.map Z := hac.map hZm
  refine ⟨hmap_ac, ?_⟩
  let f : Ω → ℝ≥0∞ := μ.rnDeriv ν
  have hfm : Measurable f := μ.measurable_rnDeriv ν
  have hμ_eq : ν.withDensity f = μ := Measure.withDensity_rnDeriv_eq μ ν hac
  let g : α → ℝ≥0∞ := fun z => ∫⁻ ω, f ω ∂π_ν.condKernel z
  have hgm : Measurable g := hfm.lintegral_kernel_prod_right
  -- Express `π_μ` as `(ν.map Z) ⊗ₘ (fun z => (π_ν.condKernel z).withDensity f)`:
  have hπ_prod : ∀ A B, MeasurableSet A → MeasurableSet B →
      π_μ (A ×ˢ B) = ∫⁻ z in A, (∫⁻ ω in B, f ω ∂π_ν.condKernel z) ∂ν.map Z := fun A B hA hB => by
    rw [Measure.map_apply (hZm.prodMk measurable_id) (hA.prod hB), ← hμ_eq,
      withDensity_apply _ ((hZm hA).inter hB)]
    have hpre : (fun ω => (Z ω, ω)) ⁻¹' (A ×ˢ B) = Z ⁻¹' A ∩ B := rfl
    rw [hpre]
    have h1 : ∫⁻ ω in Z ⁻¹' A ∩ B, f ω ∂ν = ∫⁻ p in A ×ˢ B, f p.2 ∂π_ν := by
      rw [setLIntegral_map (hA.prod hB) (hfm.comp measurable_snd) (hZm.prodMk measurable_id)]; rfl
    rw [h1, ← π_ν.disintegrate π_ν.condKernel,
      ← lintegral_indicator (hA.prod hB),
      Measure.lintegral_compProd ((hfm.comp measurable_snd).indicator (hA.prod hB)),
      hfst_ν, ← lintegral_indicator hA]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz, ← lintegral_indicator hB]
      refine lintegral_congr fun ω => ?_
      by_cases hω : ω ∈ B <;> simp [Set.indicator, hz, hω]
    · rw [Set.indicator_of_notMem hz]
      have : ∀ ω, (A ×ˢ B).indicator (fun p : α × Ω => f p.2) (z, ω) = 0 := fun ω => by simp [Set.indicator, hz]
      simp [this]
  have hmapZ_eq : μ.map Z = (ν.map Z).withDensity g := by
    ext A hA
    rw [Measure.map_apply hZm hA, withDensity_apply _ hA]
    have h1 : π_μ (A ×ˢ univ) = μ (Z ⁻¹' A) := by
      rw [Measure.map_apply (hZm.prodMk measurable_id) (hA.prod MeasurableSet.univ)]; rfl
    rw [← h1, hπ_prod A univ hA MeasurableSet.univ]
    refine setLIntegral_congr_fun hA (Eventually.of_forall fun z _ => by simp [g])
  -- On `S_good := {z | 0 < g z ∧ g z ≠ ⊤}` (full `μ.map Z`-measure), `π_μ.condKernel z = (g z)⁻¹ • (π_ν.condKernel z).withDensity f`!
  have hg_pos : ∀ᵐ z ∂μ.map Z, 0 < g z ∧ g z ≠ ⊤ := by
    have h1 : μ.map Z {z | g z = 0} = 0 := by
      rw [hmapZ_eq, withDensity_apply _ (hgm (MeasurableSet.singleton 0))]
      exact setLIntegral_eq_zero (hgm (MeasurableSet.singleton 0)) fun z hz => hz
    have h2 : μ.map Z {z | g z = ⊤} = 0 := by
      have hν0 : ν.map Z {z | g z = ⊤} = 0 := by
        have hlt : ∫⁻ z, g z ∂ν.map Z < ⊤ := by
          have : ∫⁻ z, g z ∂ν.map Z = (μ.map Z) univ := by rw [hmapZ_eq, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
          rw [this]; exact measure_lt_top _ _
        exact ae_iff.1 (ae_lt_top hgm hlt.ne) |> fun h => by
          simpa [lt_top_iff_ne_top] using h
      exact hmap_ac hν0
    filter_upwards [ae_iff.2 (by simpa [pos_iff_ne_zero] using h1), ae_iff.2 (by simpa using h2)] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  -- Build a measurable kernel `κ' : Kernel α Ω` with `κ' z = (g z)⁻¹ • (π_ν.condKernel z).withDensity f` on `0 < g z < ⊤`!
  let κ' : Kernel α Ω :=
    { toFun := fun z => if 0 < g z ∧ g z ≠ ⊤ then (g z)⁻¹ • (π_ν.condKernel z).withDensity f else π_μ.condKernel z
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
        have hS : MeasurableSet {z : α | 0 < g z ∧ g z ≠ ⊤} :=
          (hgm measurableSet_Ioi).inter (hgm (MeasurableSet.singleton ⊤)).compl
        have h1 : Measurable (fun z : α => (g z)⁻¹ * ∫⁻ ω in B, f ω ∂π_ν.condKernel z) :=
          (hgm.inv).mul (by
            have : (fun z => ∫⁻ ω in B, f ω ∂π_ν.condKernel z) =
                fun z => ∫⁻ ω, B.indicator f ω ∂π_ν.condKernel z := funext fun z => (lintegral_indicator hB f).symm
            rw [this]; exact (hfm.indicator hB).lintegral_kernel_prod_right)
        have heq : (fun z => (if 0 < g z ∧ g z ≠ ⊤ then (g z)⁻¹ • (π_ν.condKernel z).withDensity f else π_μ.condKernel z) B) =
            fun z => if 0 < g z ∧ g z ≠ ⊤ then (g z)⁻¹ * ∫⁻ ω in B, f ω ∂π_ν.condKernel z else π_μ.condKernel z B := by
          funext z; split_ifs with h <;> simp [withDensity_apply _ hB]
        rw [heq]; exact Measurable.ite hS h1 (π_μ.condKernel.measurable_coe hB) }
  haveI : IsMarkovKernel κ' := ⟨fun z => by
    change IsProbabilityMeasure (if 0 < g z ∧ g z ≠ ⊤ then (g z)⁻¹ • (π_ν.condKernel z).withDensity f else π_μ.condKernel z)
    split_ifs with h
    · refine ⟨by simp [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, g, ENNReal.inv_mul_cancel h.1.ne' h.2]⟩
    · infer_instance⟩
  have hcomp_eq : π_μ = π_μ.fst ⊗ₘ κ' := by
    apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.compProd_apply_prod hA hB, hfst_μ, hπ_prod A B hA hB]
    have hcongr : ∀ᵐ z ∂μ.map Z, (if z ∈ A then κ' z B else 0) =
        if z ∈ A then (g z)⁻¹ * ∫⁻ ω in B, f ω ∂π_ν.condKernel z else 0 := by
      filter_upwards [hg_pos] with z hz
      split_ifs with hA' <;> simp [κ', hz, withDensity_apply _ hB]
    rw [← lintegral_indicator hA]
    have h2 : ∫⁻ z, A.indicator (fun z => κ' z B) z ∂μ.map Z =
        ∫⁻ z in A, (g z)⁻¹ * ∫⁻ ω in B, f ω ∂π_ν.condKernel z ∂μ.map Z := by
      rw [← lintegral_indicator hA]
      refine lintegral_congr_ae ?_
      filter_upwards [hg_pos] with z hz
      by_cases hA' : z ∈ A <;> simp [Set.indicator, hA', κ', hz, withDensity_apply _ hB]
    rw [h2, hmapZ_eq, setLIntegral_withDensity_eq_setLIntegral_mul _ hgm
      (hgm.inv.mul (by
        have : (fun z => ∫⁻ ω in B, f ω ∂π_ν.condKernel z) =
            fun z => ∫⁻ ω, B.indicator f ω ∂π_ν.condKernel z := funext fun z => (lintegral_indicator hB f).symm
        rw [this]; exact (hfm.indicator hB).lintegral_kernel_prod_right)) hA]
    refine setLIntegral_congr_fun_ae hA ?_
    have hν_fin : ∀ᵐ z ∂ν.map Z, g z ≠ ⊤ := by
      have hlt : ∫⁻ z, g z ∂ν.map Z < ⊤ := by
        have : ∫⁻ z, g z ∂ν.map Z = (μ.map Z) univ := by rw [hmapZ_eq, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        rw [this]; exact measure_lt_top _ _
      filter_upwards [ae_lt_top hgm hlt.ne] with z hz; exact hz.ne
    filter_upwards [hν_fin] with z hzt _
    by_cases hz0 : g z = 0
    · have hB0 : ∫⁻ ω in B, f ω ∂π_ν.condKernel z = 0 :=
        le_antisymm ((setLIntegral_le_lintegral B f).trans hz0.le) (zero_le _)
      simp [hz0, hB0]
    · rw [← mul_assoc, ENNReal.mul_inv_cancel hz0 hzt, one_mul]
  have hae_eq : κ' =ᵐ[π_μ.fst] π_μ.condKernel := π_μ.ae_eq_condKernel hcomp_eq
  rw [hfst_μ] at hae_eq
  filter_upwards [hae_eq, hg_pos] with z hz_eq hz_g
  rw [← hz_eq]
  change (if 0 < g z ∧ g z ≠ ⊤ then (g z)⁻¹ • (π_ν.condKernel z).withDensity f else π_μ.condKernel z) ≪ π_ν.condKernel z
  rw [if_pos hz_g]
  exact (Measure.withDensity_absolutelyContinuous _ f).smul (g z)⁻¹

end IGBlueprint.Lib.N7_4
