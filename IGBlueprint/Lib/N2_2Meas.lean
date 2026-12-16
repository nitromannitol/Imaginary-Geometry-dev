import IGBlueprint.Lib.N2_2Tr
import InteractingSLE.Spec.Coupling.StopLemma311
import InteractingSLE.Spec.Coupling.Assembly11Drv

/-!
# Node 2.2, item 6: the kernel at a driving stop is known at that stop

For a stop `τ < ζ` of the driving filtration `𝓓`, the limit `I_τ(φ)` of the predictable sums (`aesm_ilimF`) and the
remaining Green form `G_τ(φ, ψ)` (`aesm_vcov`) are, up to null sets, measurable for the stopped σ-algebra `𝓓_τ`:

* the block averages of the kernel are `𝓓`-adapted (`stronglyMeasurable_avgB_testPk` for `𝓓`), the stopped noise is
  `𝓓_τ`-measurable off a null set (Leo's noise recovery `WholeField.measurable_stoppedNoise`), and a block whose left
  end is not before `τ` has no increment, so every predictable sum is `𝓓_τ`-measurable up to null sets; the limit in
  measure keeps this (`aesm_of_tendstoInMeasure`);
* the running energy `t ↦ ∫_{(0,t]} P(φ) P(ψ)` is `𝓓`-adapted and continuous, hence progressive, and its value at `τ`
  is `𝓓_τ`-measurable.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-! ### Limits in measure keep measurability for a sub-σ-algebra -/

theorem aesm_of_tendstoInMeasure {G : MeasurableSpace Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable[G] (f n) P) (hfg : TendstoInMeasure P f atTop g) :
    AEStronglyMeasurable[G] g P := by
  obtain ⟨ns, -, hns⟩ := hfg.exists_seq_tendsto_ae
  choose f' hf' hff' using hf
  set S : Set Ω := {ω | ∃ c, Tendsto (fun k => f' (ns k) ω) atTop (𝓝 c)} with hSdef
  have hS : MeasurableSet[G] S :=
    @StronglyMeasurable.measurableSet_exists_tendsto ℕ Ω ℝ G _ _ atTop _ _ _ fun k => hf' (ns k)
  set L : Ω → ℝ := fun ω => if ω ∈ S then limUnder atTop (fun k => f' (ns k) ω) else 0 with hLdef
  have hFL : Tendsto (fun k => S.indicator (f' (ns k))) atTop (𝓝 L) := by
    refine tendsto_pi_nhds.2 fun ω => ?_
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω, hLdef, if_pos hω]
      obtain ⟨c, hc⟩ := hω
      rw [hc.limUnder_eq]
      exact hc
    · simp only [Set.indicator_of_notMem hω, hLdef, if_neg hω]
      exact tendsto_const_nhds
  refine ⟨L, @stronglyMeasurable_of_tendsto Ω ℝ ℕ G _ _ atTop _ _ _ _
    (fun k => (hf' (ns k)).indicator hS) hFL, ?_⟩
  filter_upwards [hns, ae_all_iff.2 fun k => hff' (ns k)] with ω h1 h2
  have h3 : Tendsto (fun k => f' (ns k) ω) atTop (𝓝 (g ω)) := by
    refine h1.congr fun k => ?_
    exact h2 k
  have hω : ω ∈ S := ⟨_, h3⟩
  simp only [hLdef, if_pos hω, h3.limUnder_eq]

theorem aesm_fun_sum {G : MeasurableSpace Ω} {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable[G] (f i) P) :
    AEStronglyMeasurable[G] (fun ω => ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => 0, @stronglyMeasurable_const _ _ G _ _, EventuallyEq.rfl⟩
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Stopped σ-algebras of the driving filtration -/

section Stop

variable {𝓓 : Filtration ℝ≥0 mΩ}

/-- A variable known at a fixed time, kept only before the stop, is known at the stop. -/
theorem measurable_ite_lt {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓓 τ) {t : ℝ≥0} {Y : Ω → ℝ}
    (hY : Measurable[𝓓 t] Y) :
    Measurable[hτ.measurableSpace] fun ω => if (t : WithTop ℝ≥0) < τ ω then Y ω else 0 := by
  intro A hA
  have hlt : MeasurableSet[𝓓 t] {ω | (t : WithTop ℝ≥0) < τ ω} := by
    have h1 := (hτ t).compl
    simp only [compl_setOf, not_le] at h1
    exact h1
  have hE : MeasurableSet[𝓓 t] ({ω | (t : WithTop ℝ≥0) < τ ω} ∩ Y ⁻¹' A) := hlt.inter (hY hA)
  have hle : MeasurableSet[hτ.measurableSpace] {ω | τ ω ≤ (t : WithTop ℝ≥0)} := hτ.measurableSet_le' t
  have e : (fun ω => if (t : WithTop ℝ≥0) < τ ω then Y ω else 0) ⁻¹' A =
      ({ω | (t : WithTop ℝ≥0) < τ ω} ∩ Y ⁻¹' A) ∪ ({ω | τ ω ≤ (t : WithTop ℝ≥0)} ∩ {_ω | (0 : ℝ) ∈ A}) := by
    ext ω
    by_cases h : (t : WithTop ℝ≥0) < τ ω
    · have h' : ¬ τ ω ≤ (t : WithTop ℝ≥0) := not_le.2 h
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, if_pos h, h', false_and, or_false]
      exact ⟨fun hy => ⟨h, hy⟩, fun hy => hy.2⟩
    · have h' : τ ω ≤ (t : WithTop ℝ≥0) := not_lt.1 h
      rw [mem_preimage, if_neg h]
      simp only [mem_union, mem_inter_iff, mem_ofPred_eq, h, h', false_and, true_and, false_or]
  rw [e]
  refine MeasurableSet.union ?_ (hle.inter (MeasurableSet.const _))
  rw [IsStoppingTime.measurableSet]
  refine ⟨(le_iSup (fun i => 𝓓 i) t) _ hE, fun i => ?_⟩
  by_cases hti : t ≤ i
  · exact (𝓓.mono hti _ hE).inter (hτ i)
  · have : {ω | (t : WithTop ℝ≥0) < τ ω} ∩ Y ⁻¹' A ∩ {ω | τ ω ≤ (i : WithTop ℝ≥0)} = ∅ := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      have : (t : WithTop ℝ≥0) < (i : WithTop ℝ≥0) := lt_of_lt_of_le h1.1 h2
      exact hti (WithTop.coe_lt_coe.1 this).le
    rw [this]
    exact @MeasurableSet.empty _ (𝓓 i)

/-- **Almost surely equal stops of a usual augmentation have nested σ-algebras.** -/
theorem measurableSpace_le_of_ae_eq {𝓕₀ : Filtration ℝ≥0 mΩ} {τ τ' : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (usualAugmentation 𝓕₀ P) τ) (hτ' : IsStoppingTime (usualAugmentation 𝓕₀ P) τ')
    (he : τ' =ᵐ[P] τ) : hτ'.measurableSpace ≤ hτ.measurableSpace := by
  intro E hE
  rw [IsStoppingTime.measurableSet] at hE ⊢
  refine ⟨hE.1, fun i => ?_⟩
  have hEm : MeasurableSet E := (iSup_le fun t => (usualAugmentation 𝓕₀ P).le t) E hE.1
  have hτm : MeasurableSet {ω | τ ω ≤ i} := (usualAugmentation 𝓕₀ P).le i _ (hτ i)
  refine Coupling.measurableSet_usualAugmentation_of_ae_eq (hEm.inter hτm) (hE.2 i) ?_
  filter_upwards [he] with ω hω
  simp only [mem_inter_iff, mem_ofPred_eq, hω]

end Stop

/-! ### The driving filtration of the signed coupling -/

theorem adaptedBefore_drive (r : RecordedDrive w X) :
    AdaptedBefore (driveInfo P w X r) (drvζ X) (drvW X) :=
  Ito.adaptedBefore_mono (Ito.le_usualAugmentation _ _) (Coupling.adaptedBefore_killedDriving_W r)

theorem goodSet_drive (hC : SignedCoupling q w P F X B h) (r : RecordedDrive w X) :
    MeasurableSet[driveInfo P w X r 0] (goodSet P X) := by
  obtain ⟨hm, h0, -⟩ := goodSet_spec hC
  have h1 := (Ito.measurableSet_usualAugmentation_of_null (𝓕 := killedDrivingFiltration r) (P := P)
    hm.compl h0 0).compl
  rw [compl_compl] at h1
  exact h1

/-- The finite version of a driving stop below the lifetime. -/
def finStop (τ : Ω → ℝ≥0∞) : Ω → WithTop ℝ≥0 := fun ω => (((τ ω : WithTop ℝ≥0).untopD 0 : ℝ≥0) : WithTop ℝ≥0)

theorem isStoppingTime_finStop {r : RecordedDrive w X} {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (driveInfo P w X r) τ) (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life) :
    IsStoppingTime (driveInfo P w X r) (finStop τ) :=
  Coupling.isStoppingTime_untopD hτ (hτζ.mono fun _ h => ne_top_of_lt h)

theorem finStop_ae_eq {τ : Ω → ℝ≥0∞} (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life) : finStop τ =ᵐ[P] τ := by
  filter_upwards [hτζ] with ω hω
  have hne : τ ω ≠ ⊤ := ne_top_of_lt hω
  simp only [finStop]
  lift τ ω to ℝ≥0 using hne with a
  rfl

/-! ### The predictable sums at a driving stop -/

theorem aesm_stoppedNoise (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (r : RecordedDrive w X)
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ) (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life)
    (t : ℝ≥0) :
    AEStronglyMeasurable[hτ.measurableSpace] (stoppedProcess (noiseC P B) τ t) P := by
  have hE := evol hC
  set 𝓓 := driveInfo P w X r with h𝓓
  set ρ : Ω → ℝ≥0 := fun ω => (τ ω : WithTop ℝ≥0).untopD 0 with hρdef
  -- the good event
  set good : Ω → Prop := fun ω => (IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => drvW X t ω)
      (fun i t => drvL w X i t ω) (fun i t => drvR w X i t ω) (fun t => B t ω) (drvζ X ω) ∧
        Continuous (B · ω)) ∧ τ ω < drvζ X ω with hgood
  have hgood_ae : ∀ᵐ ω ∂P, good ω := by
    have hc := (contSet_spec hC).2.1
    filter_upwards [hE.2.2.2.2, hτζ, measure_eq_zero_iff_ae_notMem.1 hc] with ω h1 h2 h3
    refine ⟨⟨h1, (contSet_spec hC).2.2 ω ?_⟩, h2⟩
    simpa using h3
  set G' : Set Ω := (toMeasurable P {ω | ¬ good ω})ᶜ with hG'
  have hG'm : MeasurableSet[𝓓 0] G' := by
    have h0 : P (toMeasurable P {ω | ¬ good ω}) = 0 := by
      rw [measure_toMeasurable]; exact ae_iff.1 hgood_ae
    exact (Ito.measurableSet_usualAugmentation_of_null (𝓕 := killedDrivingFiltration r) (P := P)
      (measurableSet_toMeasurable _ _) h0 0).compl
  have hG'g : ∀ ω ∈ G', good ω := fun ω hω => by
    by_contra hn
    exact hω (subset_toMeasurable _ _ hn)
  have hG'ae : ∀ᵐ ω ∂P, ω ∈ G' := by
    rw [ae_iff]
    have : {ω | ¬ ω ∈ G'} = toMeasurable P {ω | ¬ good ω} := by ext; simp [hG']
    rw [this, measure_toMeasurable]
    exact ae_iff.1 hgood_ae
  have hρζ : ∀ ω ∈ G', (ρ ω : ℝ≥0∞) < drvζ X ω := fun ω hω => by
    have h1 := (hG'g ω hω).2
    have hne : τ ω ≠ ⊤ := ne_top_of_lt h1
    have e : ((ρ ω : ℝ≥0) : ℝ≥0∞) = τ ω := by
      simp only [hρdef]
      lift τ ω to ℝ≥0 using hne with a
      rfl
    rw [e]; exact h1
  have hfin := isStoppingTime_finStop hτ hτζ
  have hρt : IsStoppingTime 𝓓 fun ω => ((min (ρ ω) t : ℝ≥0) : WithTop ℝ≥0) := by
    have h1 := hfin.min_const t
    have e : (fun ω => min (finStop τ ω) (t : WithTop ℝ≥0)) =
        fun ω => ((min (ρ ω) t : ℝ≥0) : WithTop ℝ≥0) := funext fun ω => by
      simp only [finStop, hρdef, WithTop.coe_min]
    rw [← e]; exact h1
  have hmeas := WholeField.measurable_stoppedNoise hq (adaptedBefore_drive r)
    (fun i => Ito.adaptedBefore_mono (Ito.le_usualAugmentation _ _) (Coupling.adaptedBefore_killedDriving_VL r i))
    (fun i => Ito.adaptedBefore_mono (Ito.le_usualAugmentation _ _) (Coupling.adaptedBefore_killedDriving_VR r i))
    hG'm (fun ω hω => (hG'g ω hω).1) hρζ t hρt
  have hle1 : hρt.measurableSpace ≤ hfin.measurableSpace :=
    IsStoppingTime.measurableSpace_mono hρt hfin fun ω => by
      simp only [finStop, hρdef, WithTop.coe_min]; exact min_le_left _ _
  have hle2 : hfin.measurableSpace ≤ hτ.measurableSpace :=
    measurableSpace_le_of_ae_eq (𝓕₀ := killedDrivingFiltration r) hτ hfin (finStop_ae_eq hτζ)
  refine ⟨_, (hmeas.mono (hle1.trans hle2) le_rfl).stronglyMeasurable, ?_⟩
  filter_upwards [hG'ae, measure_eq_zero_iff_ae_notMem.1 (contSet_spec hC).2.1] with ω hω hc
  have hc' : ω ∈ contSet P B := by simpa using hc
  have hne : τ ω ≠ ⊤ := ne_top_of_lt (hG'g ω hω).2
  have e : (τ ω : WithTop ℝ≥0) = ((ρ ω : ℝ≥0) : WithTop ℝ≥0) := by
    simp only [hρdef]
    lift τ ω to ℝ≥0 using hne with a
    rfl
  simp only [stoppedProcess, e, noiseC, WholeField.noiseOn, if_pos hω, if_pos hc']

theorem aesm_predSum (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (r : RecordedDrive w X)
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ) (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life)
    (φ : HTest) (n : ℕ) :
    AEStronglyMeasurable[hτ.measurableSpace]
      (predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ) n) P := by
  have hφm : Measurable (φ : ℂ → ℝ) := φ.continuous.measurable
  have hcoef : ∀ i, StronglyMeasurable[driveInfo P w X r (gridT n i)]
      fun ω => N2_2Avg.avgB n (integrand P X φ ω) i := fun i => by
    have e : (fun ω => N2_2Avg.avgB n (integrand P X φ ω) i) =
        fun ω => -N2_2Avg.avgB n (testPk (drvW X) (drvζ X) (goodSet P X) φ ω) i := by
      funext ω
      simp only [N2_2Avg.avgB, integrand, intervalIntegral.integral_neg, neg_div]
    rw [e]
    exact (stronglyMeasurable_avgB_testPk (contOn_goodSet hC) (adaptedBefore_drive r) (goodSet_drive hC r)
      hφm n i).neg
  have e : predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ) n = fun ω =>
      ∑ i ∈ Finset.range ((n + 1) ^ 2),
        (if ((gridT n i : ℝ≥0) : WithTop ℝ≥0) < (τ ω : WithTop ℝ≥0) then
          N2_2Avg.avgB n (integrand P X φ ω) i else 0) *
        (stoppedProcess (noiseC P B) τ (gridT n (i + 1)) ω - stoppedProcess (noiseC P B) τ (gridT n i) ω) := by
    funext ω
    simp only [predSum, elemSum, coef]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hlt : ((gridT n i : ℝ≥0) : WithTop ℝ≥0) < (τ ω : WithTop ℝ≥0)
    · rw [if_pos hlt]
    · rw [if_neg hlt, zero_mul]
      have hle : (τ ω : WithTop ℝ≥0) ≤ ((gridT n i : ℝ≥0) : WithTop ℝ≥0) := not_lt.1 hlt
      have hle' : (τ ω : WithTop ℝ≥0) ≤ ((gridT n (i + 1) : ℝ≥0) : WithTop ℝ≥0) :=
        hle.trans (WithTop.coe_le_coe.2 (gridT_mono n (Nat.le_succ i)))
      rw [stoppedProcess_eq_of_ge hle, stoppedProcess_eq_of_ge hle', sub_self, mul_zero]
  rw [e]
  refine aesm_fun_sum _ fun i _ => ?_
  refine AEStronglyMeasurable.mul ?_ ((aesm_stoppedNoise hC hq r hτ hτζ _).sub (aesm_stoppedNoise hC hq r hτ hτζ _))
  have h1 := (measurable_ite_lt hτ (hcoef i).measurable).stronglyMeasurable.aestronglyMeasurable (μ := P)
  convert h1 using 3

/-- **The limit `I_τ(φ)` is known at the driving stop**, up to null sets. -/
theorem aesm_ilimF (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (r : RecordedDrive w X)
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ) (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life)
    (φ : HTest) :
    AEStronglyMeasurable[hτ.measurableSpace] (ilimF hC (isStoppingTime_filt hC r hτ) φ) P :=
  aesm_of_tendstoInMeasure (fun n => aesm_predSum hC hq r hτ hτζ φ n)
    (ilimF_spec hC (isStoppingTime_filt hC r hτ) φ).2.2

/-! ### The running energy of an adapted kernel -/

section Gen

variable {Ω' : Type*} {m' : MeasurableSpace Ω'} {𝓖 : Filtration ℝ≥0 m'} {W : ℝ≥0 → Ω' → ℝ}
  {ζ : Ω' → ℝ≥0∞} {G : Set Ω'}

theorem stronglyMeasurable_runE_gen
    (hGc : ∀ ω ∈ G, ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω})
    (hW : AdaptedBefore 𝓖 ζ W) (hG : MeasurableSet[𝓖 0] G) (φ ψ : HTest) (t : ℝ≥0) :
    StronglyMeasurable[𝓖 t] fun ω => ∫ u in Ioc 0 (t : ℝ),
      testPk W ζ G φ ω u * testPk W ζ G ψ ω u := by
  letI mt : MeasurableSpace Ω' := 𝓖 t
  have hF := measurable_pkW_clamp hGc hW hG t
  have hT : ∀ χ : HTest, StronglyMeasurable fun q : ℝ × Ω' =>
      ∫ z, χ z * pkClamp W ζ G t q.1 (z, q.2) := fun χ => by
    have hχ : Measurable (χ : ℂ → ℝ) := χ.continuous.measurable
    have hJ : Measurable fun q : (ℝ × Ω') × ℂ => χ q.2 * pkClamp W ζ G t q.1.1 (q.2, q.1.2) := by
      refine (hχ.comp measurable_snd).mul (Measurable.comp
        (g := fun q : ℝ × (ℂ × Ω') => pkClamp W ζ G t q.1 q.2)
        (f := fun q : (ℝ × Ω') × ℂ => (q.1.1, (q.2, q.1.2))) hF ?_)
      exact (measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact hJ.stronglyMeasurable.integral_prod_right'
  have hprod := ((hT φ).mul (hT ψ)).integral_prod_left' (μ := volume.restrict (Ioc 0 (t : ℝ)))
  have e : (fun ω => ∫ u in Ioc 0 (t : ℝ), testPk W ζ G φ ω u * testPk W ζ G ψ ω u) =
      fun ω => ∫ u in Ioc 0 (t : ℝ), (∫ z, φ z * pkClamp W ζ G t u (z, ω)) *
        ∫ z, ψ z * pkClamp W ζ G t u (z, ω) := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hut : u ≤ (t : ℝ) := hu.2
    simp only [testPk, pkClamp, min_eq_left hut]
  rw [e]
  exact hprod

end Gen

/-! ### The remaining Green form at a driving stop -/

/-- The running energy `∫_{(0,t]} P(φ) P(ψ)`. -/
def runE (P : Measure Ω) (X : Ω → Stage) (φ ψ : HTest) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in Ioc 0 (t : ℝ), integrand P X φ ω u * integrand P X ψ ω u

theorem stronglyAdapted_runE (hC : SignedCoupling q w P F X B h) (r : RecordedDrive w X) (φ ψ : HTest) :
    StronglyAdapted (driveInfo P w X r) (runE P X φ ψ) := by
  intro t
  have hgen := stronglyMeasurable_runE_gen (contOn_goodSet hC) (adaptedBefore_drive (P := P) r)
    (goodSet_drive hC r) φ ψ t
  have e : runE P X φ ψ t = fun ω => ∫ u in Ioc 0 (t : ℝ),
      testPk (drvW X) (drvζ X) (goodSet P X) φ ω u * testPk (drvW X) (drvζ X) (goodSet P X) ψ ω u := by
    funext ω
    simp only [runE, integrand, neg_mul_neg]
  rw [e]
  exact hgen

theorem continuous_runE (hC : SignedCoupling q w P F X B h) (φ ψ : HTest) (ω : Ω) :
    Continuous fun t : ℝ≥0 => runE P X φ ψ t ω := by
  set f : ℝ → ℝ := fun u => integrand P X φ ω u * integrand P X ψ ω u with hf
  have hint : IntegrableOn f (Ioi 0) := integrableOn_mul hC φ ψ ω (Ioi 0) subset_rfl
  set g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator f with hg
  have hgi : Integrable g := (integrable_indicator_iff measurableSet_Ioi).2 hint
  have hc := intervalIntegral.continuous_primitive (μ := volume) (f := g)
    (fun a b => hgi.intervalIntegrable) 0
  have e : (fun t : ℝ≥0 => runE P X φ ψ t ω) = fun t : ℝ≥0 => ∫ x in (0 : ℝ)..(t : ℝ), g x := by
    funext t
    rw [intervalIntegral.integral_of_le t.coe_nonneg, runE]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    simp only [hg, Set.indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu.1), hf]
  rw [e]
  exact hc.comp NNReal.continuous_coe

/-- **The remaining Green form is known at the driving stop**, up to null sets. -/
theorem aesm_vcov (hC : SignedCoupling q w P F X B h) (r : RecordedDrive w X)
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ) (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life)
    (φ ψ : HTest) :
    AEStronglyMeasurable[hτ.measurableSpace] (vcov P X τ φ ψ) P := by
  have hfin := isStoppingTime_finStop hτ hτζ
  have hprog := (stronglyAdapted_runE hC r φ ψ).isStronglyProgressive_of_continuous
    (continuous_runE hC φ ψ)
  have hm := measurable_stoppedValue hprog hfin
  have hle : hfin.measurableSpace ≤ hτ.measurableSpace :=
    measurableSpace_le_of_ae_eq (𝓕₀ := killedDrivingFiltration r) hτ hfin (finStop_ae_eq hτζ)
  have hm2 : Measurable[hτ.measurableSpace]
      fun ω => greenCov (points hWin) φ ψ - stoppedValue (runE P X φ ψ) (finStop τ) ω := by
    have h1 : Measurable[hτ.measurableSpace] (stoppedValue (runE P X φ ψ) (finStop τ)) :=
      hm.mono hle le_rfl
    exact h1.const_sub _
  refine ⟨_, hm2.stronglyMeasurable, ?_⟩
  filter_upwards [hτζ] with ω hω
  have hne : τ ω ≠ ⊤ := ne_top_of_lt hω
  simp only [vcov, stoppedValue, finStop]
  congr 1
  lift τ ω to ℝ≥0 using hne with a ha
  simp only [WithTop.untopD_coe, WithTop.untopA, runE]
  have e : below τ ω ∩ Ioi 0 = Ioo 0 (a : ℝ) := by
    ext u
    simp only [below, ← ha, mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      have := (ENNReal.ofReal_lt_iff_lt_toReal h2.le ENNReal.coe_ne_top).1 h1
      simpa using this
    · rintro ⟨h1, h2⟩
      refine ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le ENNReal.coe_ne_top).2 (by simpa using h2), h1⟩
  have e2 : ((WithTop.untopD 0 ((a : ℝ≥0∞) : WithTop ℝ≥0) : ℝ≥0) : ℝ) = (a : ℝ) := rfl
  rw [e, e2, integral_Ioc_eq_integral_Ioo]

end IGBlueprint.Lib.N2_2Integrand
