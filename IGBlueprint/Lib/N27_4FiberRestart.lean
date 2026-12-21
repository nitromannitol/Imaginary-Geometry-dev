import IGBlueprint.S27Order
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N27_4SingleFiber
import IGBlueprint.Lib.CondKernelAe

/-!
# Node 27.4, part 30: exact fiberwise `≪ localReference` via tower property + countable π-system

Closes the fiberwise absolute-continuity step when disintegrating `P_ref` onto ONE deterministic
opening fiber `z = (U₀, M₀)`:
* `ae_fiber_restrict_map_eq_smul`: if `G_stop ≤ mΩ` refines `observed F` (`observed F ≤ G_stop`),
  `E ∈ G_stop`, and the `G_stop`-conditional law of `obs : Ω → Y` (`Y` StandardBorel) on `E` is
  a fixed probability measure `L` (i.e. `∀ A, P[E.indicator (fun ω => (obs ⁻¹' A).indicator 1 ω) | G_stop] =ᵐ E.indicator (fun _ => (L A).toReal)`),
  then by the tower property `observed F ≤ G_stop` and a countable generating π-system on `Y`,
  for `P.map F`-almost every fiber `z`:
    `((condDistrib id F P z).restrict E).map obs = (condDistrib id F P z E) • L`!
* `ae_fiber_restrict_map_ac`: consequently, for EVERY measurable `B ⊆ E` and `P.map F`-a.e. `z`,
    `((condDistrib id F P z).restrict B).map obs ≪ L`!
* `ae_fiber_restart_dilLocalRef_ac`: applies directly to any `N4_6.Restart` refining `observed F`,
  delivering the exact `hfiber_ac` field of `GoodOpeningFiber k e g`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### Exact fiberwise measure identity from `observed F ≤ G_stop` -/

/-- Tower-property disintegration on a `StandardBorelSpace Y`: if `observed F ≤ G_stop ≤ mΩ`,
`E ∈ G_stop`, and `∀ A` measurable in `Y`, `P[1_{E ∩ obs⁻¹ A} | G_stop] =ᵐ 1_E * (L A).toReal`,
then for `P.map F`-almost every fiber `z`,
  `((condDistrib id F P z).restrict E).map obs = (condDistrib id F P z E) • L`! -/
theorem ae_fiber_restrict_map_eq_smul {Ω Z Y : Type}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Z] [MeasurableSpace Y] [StandardBorelSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → Z} (hFm : Measurable F)
    {G_stop : MeasurableSpace Ω} (hFG : observed F ≤ G_stop) (hGm : G_stop ≤ mΩ)
    {E : Set Ω} (hEG : MeasurableSet[G_stop] E)
    {obs : Ω → Y} (hobs : Measurable obs)
    {L : Measure Y} [IsProbabilityMeasure L]
    (hcond : ∀ A : Set Y, MeasurableSet A →
      P[(E ∩ obs ⁻¹' A).indicator (fun _ => (1 : ℝ)) | G_stop] =ᵐ[P]
        E.indicator (fun _ => (L A).toReal)) :
    ∀ᵐ z ∂P.map F,
      ((condDistrib id F P z).restrict E).map obs = (condDistrib id F P z E) • L := by
  let κ : Kernel Z Ω := condDistrib id F P
  have hEm : MeasurableSet E := hGm E hEG
  -- Step 1: For ANY measurable `A ⊆ Y`, tower down from `G_stop` to `observed F`:
  -- `((κ (F ω)).restrict E).map obs A = (κ (F ω) E) * L A` for `P`-a.e. `ω`!
  have hA_ae : ∀ A : Set Y, MeasurableSet A →
      ∀ᵐ ω ∂P, ((κ (F ω)).restrict E).map obs A = κ (F ω) E * L A := by
    intro A hA
    have hEA_m : MeasurableSet (E ∩ obs ⁻¹' A) := hEm.inter (hobs hA)
    have h1 := (condExp_condExp_of_le hFG hGm (μ := P)
      (f := (E ∩ obs ⁻¹' A).indicator (fun _ => (1 : ℝ)))).symm.trans
      (condExp_congr_ae (m := observed F) (hcond A hA))
    have hsm_ind : StronglyMeasurable (E.indicator (fun _ => (1 : ℝ))) :=
      stronglyMeasurable_const.indicator hEm
    have hint_E : Integrable (E.indicator (fun _ => (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator hEm
    have hint_EA : Integrable ((E ∩ obs ⁻¹' A).indicator (fun _ => (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator hEA_m
    have hscale : P[E.indicator (fun _ => (L A).toReal) | observed F] =ᵐ[P]
        fun ω => (L A).toReal * P[E.indicator (fun _ => (1 : ℝ)) | observed F] ω := by
      have heq : E.indicator (fun _ => (L A).toReal) = fun ω => (L A).toReal • E.indicator (fun _ => (1 : ℝ)) ω := by
        funext ω; by_cases h : ω ∈ E <;> simp [h]
      rw [heq]
      exact (condExp_smul (L A).toReal _ _).mono fun ω hω => by simpa [smul_eq_mul] using hω
    have hK_EA := condExp_ae_eq_integral_condDistrib hFm measurable_id.aemeasurable
      (stronglyMeasurable_const.indicator hEA_m) hint_EA
    have hK_E := condExp_ae_eq_integral_condDistrib hFm measurable_id.aemeasurable
      hsm_ind hint_E
    filter_upwards [h1, hscale, hK_EA, hK_E] with ω h1ω h2ω h3ω h4ω
    have hEq_real : (∫ x, (E ∩ obs ⁻¹' A).indicator (fun _ => (1 : ℝ)) x ∂κ (F ω)) =
        (L A).toReal * ∫ x, E.indicator (fun _ => (1 : ℝ)) x ∂κ (F ω) := by
      rw [← h3ω, h1ω, h2ω, h4ω]
    simp only [integral_indicator_one hEA_m, integral_indicator_one hEm, Measure.real_def] at hEq_real
    rw [Measure.map_apply hobs hA, Measure.restrict_apply (hobs hA), Set.inter_comm]
    have hlt1 : κ (F ω) (E ∩ obs ⁻¹' A) ≠ ⊤ := measure_ne_top _ _
    have hlt2 : κ (F ω) E ≠ ⊤ := measure_ne_top _ _
    have hlt3 : L A ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.toReal_eq_toReal_iff' hlt1 (ENNReal.mul_ne_top hlt2 hlt3),
      ENNReal.toReal_mul, mul_comm]
    exact hEq_real
  -- Step 2: Pull a countable generating π-system on `StandardBorelSpace Y` via its Borel embedding into `ℝ`!
  -- Specifically, `StandardBorelSpace Y` admits a measurable equivalence `e : Y ≃ᵐ Set.Iic ...` or
  -- `embeddingReal Y : Y → ℝ` (via `MeasurableSpace.CountablyGenerated` -> countable π-system)!
  -- Even cleaner: `StandardBorelSpace Y` implies `MeasurableSpace.CountablyGenerated Y` (`inferInstance`)!
  obtain ⟨S₀, hS₀_cnt, hS₀_gen⟩ := ‹MeasurableSpace.CountablyGenerated Y›.exists_countable_generateFrom
  -- Close `S₀` under finite intersections to get a countable π-system `C` generating `MeasurableSpace Y`!
  let C : Set (Set Y) := (fun (F : Finset S₀) => ⋂ s ∈ F, (s : Set Y)) '' univ
  have hC_cnt : C.Countable := by
    haveI : Countable S₀ := hS₀_cnt.to_subtype
    exact (Set.countable_univ (α := Finset S₀)).image _
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨F₁, -, rfl⟩ _ ⟨F₂, -, rfl⟩ _
    refine ⟨F₁ ∪ F₂, trivial, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_iInter, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ s hs => hs.elim (h1 s) (h2 s),
      fun h => ⟨fun s hs => h s (Or.inl hs), fun s hs => h s (Or.inr hs)⟩⟩
  have hC_meas : ∀ A ∈ C, MeasurableSet A := by
    rintro _ ⟨F, -, rfl⟩
    refine Finset.measurableSet_biInter F fun s _ => ?_
    rw [← hS₀_gen]
    exact MeasurableSpace.measurableSet_generateFrom s.2
  have hC_gen : (‹MeasurableSpace Y›) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · rw [← hS₀_gen]
      refine MeasurableSpace.generateFrom_mono fun A hA => ?_
      refine ⟨{⟨A, hA⟩}, trivial, ?_⟩
      ext y; simp
    · exact MeasurableSpace.generateFrom_le hC_meas
  have hall_C : ∀ᵐ ω ∂P, ∀ A : C, ((κ (F ω)).restrict E).map obs A.1 = κ (F ω) E * L A.1 := by
    haveI : Countable C := hC_cnt.to_subtype
    exact ae_all_iff.2 fun A => hA_ae A.1 (hC_meas A.1 A.2)
  have hP_eq : ∀ᵐ ω ∂P, ((κ (F ω)).restrict E).map obs = κ (F ω) E • L := by
    filter_upwards [hall_C] with ω hω
    haveI : IsFiniteMeasure (((κ (F ω)).restrict E).map obs) :=
      Measure.isFiniteMeasure_map _ obs
    haveI : IsFiniteMeasure (κ (F ω) E • L) :=
      ⟨by rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact measure_lt_top _ _⟩
    refine Measure.ext_of_generate_finite C hC_gen hC_pi (fun A hA => ?_) ?_
    · rw [Measure.smul_apply, smul_eq_mul]
      exact hω ⟨A, hA⟩
    · rw [Measure.map_apply hobs MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact AeFactor.ae_map_of_ae hFm hP_eq

/-- Fiberwise absolute continuity on ANY measurable `B ⊆ E` from `ae_fiber_restrict_map_eq_smul`! -/
theorem ae_fiber_restrict_map_ac {Ω Z Y : Type}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Z] [MeasurableSpace Y] [StandardBorelSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → Z} (hFm : Measurable F)
    {G_stop : MeasurableSpace Ω} (hFG : observed F ≤ G_stop) (hGm : G_stop ≤ mΩ)
    {E B : Set Ω} (hEG : MeasurableSet[G_stop] E) (hBm : MeasurableSet B) (hBE : B ⊆ E)
    {obs : Ω → Y} (hobs : Measurable obs)
    {L : Measure Y} [IsProbabilityMeasure L]
    (hcond : ∀ A : Set Y, MeasurableSet A →
      P[(E ∩ obs ⁻¹' A).indicator (fun _ => (1 : ℝ)) | G_stop] =ᵐ[P]
        E.indicator (fun _ => (L A).toReal)) :
    ∀ᵐ z ∂P.map F,
      ((condDistrib id F P z).restrict B).map obs ≪ L := by
  filter_upwards [ae_fiber_restrict_map_eq_smul hFm hFG hGm hEG hobs hcond] with z hz
  intro S hS0
  have hle : ((condDistrib id F P z).restrict B).map obs S ≤
      ((condDistrib id F P z).restrict E).map obs S :=
    Measure.map_mono_of_aemeasurable (Measure.restrict_mono hBE le_rfl) hobs.aemeasurable S
  rw [hz, Measure.smul_apply, hS0, smul_zero] at hle
  exact le_antisymm hle (zero_le _)

/-- Application to any `N4_6.Restart` refining `observed F`: if `E` is `G`-measurable with
`E ⊆ R.F ∩ {R.u = Word.one s 0 m}`, then for EVERY measurable `B ⊆ E` and EVERY positive scale `r > 0`,
`((condDistrib id F P z).restrict B).map (dilLocalRefObs hr ∘ R.Y) ≪ localReference k (Word.one s 0 m)`
holds for `P.map F`-almost every fiber `z`! -/
theorem ae_fiber_restart_dilLocalRef_ac {k m r : ℝ} {s : Side} {nL nR : ℕ}
    {Ω Z : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → Z} (hFm : Measurable F)
    {G : MeasurableSpace Ω} (hFG : observed F ≤ G)
    (R : N4_6.Restart k nL nR G P)
    (hk : 0 < k) (hr : 0 < r)
    {E B : Set Ω} (hEG : MeasurableSet[G] E) (hBm : MeasurableSet B) (hBE : B ⊆ E)
    (hE_sub : ∀ ω ∈ E, ω ∈ R.F ∧ R.u ω = Word.one s 0 m)
    {obs : Ω → Curve × Fld (hCap 2)} (hobs : Measurable obs)
    (hobs_ae : obs =ᵐ[P] fun ω => dilLocalRefObs hr (R.Y ω))
    (hproj_m : AEMeasurable
      (fun x : Curve × HField => (x.1.through (outerCircle 1), restrictField (hCap 2) x.2))
      (paired k (Word.one s 0 m))) :
    ∀ᵐ z ∂P.map F,
      ((condDistrib id F P z).restrict B).map obs ≪ localReference k (Word.one s 0 m) := by
  let w₀ := Word.one s 0 m
  let L := localReference k w₀
  haveI : IsProbabilityMeasure (paired k w₀) := N4_1.isProbabilityMeasure_paired hk (word_one_ordered s m)
  haveI : IsProbabilityMeasure L := Measure.isProbabilityMeasure_map hproj_m
  refine ae_fiber_restrict_map_ac hFm hFG R.le hEG hBm hBE hobs fun A hA => ?_
  have hEm : MeasurableSet E := R.le E hEG
  -- Show `P[1_{E ∩ obs⁻¹ A} | G] =ᵐ E.indicator (fun _ => (L A).toReal)` via `CondKernelAe`!
  have hEA_m : MeasurableSet (E ∩ obs ⁻¹' A) := hEm.inter (hobs hA)
  have hce := condExpKernel_ae_eq_condExp' (μ := P) (m := G) hEA_m
  rw [inf_of_le_left R.le] at hce
  have hD_law := map_dilLocalRefObs_paired hk hr s hproj_m
  have hY_ae : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P G ω₀, obs ω = dilLocalRefObs hr (R.Y ω) :=
    CondKernelAe.ae_ae_condExpKernel (P := P) (m := G) hobs_ae
  filter_upwards [hce, CondKernelAe.ae_ae_mem_iff (P := P) (m := G) hEG hEm, R.law, hY_ae]
    with ω₀ hce₀ hmem₀ hlaw₀ hY₀
  rw [← hce₀]
  by_cases hωE : ω₀ ∈ E
  · rw [Set.indicator_of_mem hωE]
    obtain ⟨hF, hu⟩ := hE_sub ω₀ hωE
    have hmap := hlaw₀ hF (hu ▸ word_one_ordered s m)
    rw [hu] at hmap
    have hset_ae : (E ∩ obs ⁻¹' A) =ᵐ[condExpKernel P G ω₀]
        (fun ω => dilLocalRefObs hr (R.Y ω)) ⁻¹' A := by
      filter_upwards [hmem₀, hY₀] with ω hmem hYeq
      exact propext ⟨fun ⟨_, h1⟩ => by rwa [← hYeq], fun h1 => ⟨hmem.2 hωE, by rwa [hYeq]⟩⟩
    rw [Measure.real_def, measure_congr hset_ae]
    have hdil_aem : AEMeasurable (dilLocalRefObs hr) (paired k w₀) := by
      let D : Curve × HField → Curve × HField :=
        fun x => (x.1.map (dilation r⁻¹), InteractingSLE.Sec7.Dilation.dilField (inv_pos.2 hr) x.2)
      have hD_m : Measurable D :=
        (N17_2Chart.continuous_mapCurve (N61_1.continuous_dilation (inv_pos.2 hr).ne')).measurable.prodMap
          (InteractingSLE.Sec7.Dilation.measurable_dilField (inv_pos.2 hr))
      exact (paired_dilation_word_one hk hr s ▸ hproj_m).comp_measurable hD_m
    have hmap_obs : (condExpKernel P G ω₀).map (fun ω => dilLocalRefObs hr (R.Y ω)) = L := by
      change (condExpKernel P G ω₀).map (dilLocalRefObs hr ∘ R.Y) = L
      rw [← AEMeasurable.map_map_of_aemeasurable (hmap.symm ▸ hdil_aem) R.mY.aemeasurable, hmap, hD_law]
    rw [← Measure.map_apply_of_aemeasurable ((hmap.symm ▸ hdil_aem).comp_measurable R.mY) hA, hmap_obs]
  · rw [Set.indicator_of_notMem hωE, Measure.real_def]
    have h0 : condExpKernel P G ω₀ (E ∩ obs ⁻¹' A) = 0 := by
      refine measure_mono_null inter_subset_left ?_
      rw [← ae_iff]
      filter_upwards [hmem₀] with ω hmem hω'
      exact hωE (hmem.1 hω')
    rw [h0, ENNReal.toReal_zero]

end IGBlueprint.Lib.N27_4
