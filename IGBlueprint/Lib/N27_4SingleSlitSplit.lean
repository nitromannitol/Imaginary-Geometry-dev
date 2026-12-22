import IGBlueprint.S27OrderData
import IGBlueprint.S02Field
import IGBlueprint.Gauges
import IGBlueprint.Lib.N2_2Clause
import IGBlueprint.Lib.N2_2Trace
import IGBlueprint.Lib.N4_5T
import IGBlueprint.Lib.N30_2Ker
import IGBlueprint.Lib.N30_2AmbientCov
import IGBlueprint.Lib.N30_2ReadIndependence
import IGBlueprint.Lib.N21_3TestMean
import IGBlueprint.Lib.N21_1DiskJointStop
import InteractingSLE.GFF.LocalSets.HittingSigma

/-!
# Node 27.4, part 14: single-slit `SplitMean` and `LocalExperiment` at deterministic capacity times

Derives the single-slit `SplitMean` and `LocalExperiment` inputs required by `twoSlit_localExperiment`
(`n25_3`) directly from `N2_2Integrand.exists_master` / `ae_isHarmonicDistOn_master` / `greenGiven_of`:
* `greenGiven_sub_self`: shifting `h` by a `G`-measurable field `M` turns `GreenGiven P G h M O`
  into `GreenGiven P G (fun ω => h ω - M ω) (fun _ => 0) O`.
* `known_prod_of_recorded`: if `Recorded P G A` and `Recorded P G B`, then every event in
  `readSigma P (fun ω => (A ω, B ω))` is `Known P G` (equals a `G`-measurable set a.e.).
* `localMean_of_splitMean`: conditioning a `SplitMean b P G h A M` down to
  `readSigma P (fun ω => (A ω, b.gauge.pin (M ω)))` yields `LocalMean b P h A M`.
* `splitMean_of_const_stop`: for any `SignedCoupling k w P F X B h` (`0 < k`, `w.ordered`) and
  deterministic capacity time `t : ℝ≥0` with `∀ᵐ ω ∂P, (t : ℝ≥0∞) < (X ω).life`, the complement
  window `A(ω) = win (H \ (H ∩ (X ω).track t))` satisfies `SplitMean` (at `hτ.measurableSpace`)
  and `LocalMean` with the master conditional mean `M` of node 2.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### Subtracting a `G`-measurable mean from `GreenGiven` -/

theorem greenGiven_sub_self {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Window} (hG : G ≤ mΩ)
    {h M : Ω → Fld U} (hh : AEMeasurable h P) {O : Ω → Set ℂ}
    (hM : Measurable[G] M) (hGG : GreenGiven P G h M O) :
    GreenGiven P G (fun ω => h ω - M ω) (fun _ => 0) O := by
  refine ⟨aemeasurable_const, fun B hB => ?_, fun φ => ?_⟩
  · by_cases h0 : (0 : Fld U) ∈ B
    · exact ⟨univ, @MeasurableSet.univ Ω G, ae_of_all _ fun _ => by simp [h0]⟩
    · exact ⟨∅, @MeasurableSet.empty Ω G, ae_of_all _ fun _ => by simp [h0]⟩
  · have hMφ : Measurable[G] (fun ω => M ω φ) := (LQGMetric.measurable_distOn_apply φ).comp hM
    have hrot_m : Measurable[G] (fun ω => cis (-(M ω φ))) :=
      (show Continuous cis from by unfold cis; fun_prop).measurable.comp hMφ.neg
    have hcis_int : Integrable (fun ω => cis (h ω φ)) P :=
      (integrable_const (1 : ℝ)).mono'
        ((show Continuous cis from by unfold cis; fun_prop).measurable.comp_aemeasurable
          ((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hh)).aestronglyMeasurable
        (ae_of_all _ fun _ => (norm_cis _).le)
    have hprod_eq : (fun ω => cis ((h ω - M ω) φ)) =
        fun ω => cis (-(M ω φ)) * cis (h ω φ) := by
      funext ω
      change cis (h ω φ - M ω φ) = cis (-(M ω φ)) * cis (h ω φ)
      unfold cis
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hprod_int : Integrable (fun ω => cis (-(M ω φ)) * cis (h ω φ)) P :=
      (integrable_const (1 : ℝ)).mono'
        ((hrot_m.mono hG le_rfl).aestronglyMeasurable.mul hcis_int.aestronglyMeasurable)
        (ae_of_all _ fun ω => by rw [norm_mul, norm_cis, norm_cis, one_mul])
    rw [hprod_eq]
    have hpull : condExp G P (fun ω => cis (-(M ω φ)) * cis (h ω φ)) =ᵐ[P]
        fun ω => cis (-(M ω φ)) * condExp G P (fun ω => cis (h ω φ)) ω :=
      condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) (m := G) (μ := P)
        hrot_m.stronglyMeasurable.aestronglyMeasurable hprod_int hcis_int
    filter_upwards [hpull, hGG.2.2 φ] with ω h1 h2
    rw [h1, h2]
    change cis (-(M ω φ)) * charGaussian (M ω φ) (greenCov (O ω) φ φ) =
      charGaussian 0 (greenCov (O ω) φ φ)
    unfold cis charGaussian
    rw [← Complex.exp_add]
    congr 1; push_cast; ring

/-! ### Pair `Recorded` preserves `Known` on `readSigma` -/

theorem known_prod_of_recorded {Ω X Y : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω}
    {A : Ω → X} {B : Ω → Y}
    (hA : Recorded P G A) (hB : Recorded P G B)
    {E : Set Ω} (hE : MeasurableSet[readSigma P (fun ω => (A ω, B ω))] E) :
    Known P G E := by
  have hpre : ∀ S : Set (X × Y), MeasurableSet S →
      Known P G ((fun ω => (A ω, B ω)) ⁻¹' S) := by
    intro S hS
    refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod
      ⟨∅, @MeasurableSet.empty Ω G, ae_of_all _ fun _ => Iff.rfl⟩ ?_ ?_ ?_ S hS
    · rintro _ ⟨s, hs, t, ht, rfl⟩
      obtain ⟨C₁, hC₁, he₁⟩ := hA.2 s hs
      obtain ⟨C₂, hC₂, he₂⟩ := hB.2 t ht
      refine ⟨C₁ ∩ C₂, hC₁.inter hC₂, ?_⟩
      filter_upwards [he₁, he₂] with ω h1 h2
      exact and_congr h1 h2
    · intro s _ ⟨C, hC, he⟩
      refine ⟨Cᶜ, hC.compl, he.mono fun ω h => not_congr h⟩
    · intro f _ _ ih
      choose C hC he using ih
      refine ⟨⋃ n, C n, MeasurableSet.iUnion hC, ?_⟩
      filter_upwards [ae_all_iff.2 he] with ω h
      simp only [preimage_iUnion, mem_iUnion]
      exact exists_congr fun n => h n
  obtain ⟨E₀, hE₀, hEE₀⟩ := N30_2ReadIndependence.known_of_readSigma (fun ω => (A ω, B ω)) hE
  obtain ⟨S, hS, rfl⟩ := hE₀
  obtain ⟨C, hC, hSC⟩ := hpre S hS
  refine ⟨C, hC, ?_⟩
  filter_upwards [hEE₀, hSC] with ω h1 h2
  exact h1.trans h2

/-! ### Window complement measurability and Green covariance measurability -/

theorem measurable_compl_window :
    Measurable[_, InteractingSLE.hittingSigma] (fun W : Window => (points W)ᶜ) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, -, rfl⟩
  have heq : (fun W : Window => (points W)ᶜ) ⁻¹' {S : Set ℂ | (S ∩ U).Nonempty} =
      {W : Window | (U \ points W).Nonempty} := by
    ext W
    simp [Set.inter_comm, Set.diff_eq]
  rw [heq]
  exact MeasurableSpace.measurableSet_generateFrom ⟨U, hU, rfl⟩

theorem H_diff_relClosureH_compl_window (W : Window) :
    QuantumZipper.H \ InteractingSLE.LocalSets.relClosureH (points W)ᶜ =
      IGBlueprint.H ∩ points W := by
  ext z
  simp only [InteractingSLE.LocalSets.relClosureH, mem_diff, mem_inter_iff, mem_compl_iff]
  constructor
  · rintro ⟨hzH, hnot⟩
    refine ⟨hzH, ?_⟩
    by_contra hzW
    exact hnot ⟨hzH, subset_closure ⟨hzW, hzH⟩⟩
  · rintro ⟨hzH, hzW⟩
    refine ⟨hzH, fun ⟨_, hcl⟩ => ?_⟩
    have hsub : closure ((points W)ᶜ ∩ QuantumZipper.H) ⊆ (points W)ᶜ :=
      closure_minimal inter_subset_left W.isOpen.isClosed_compl
    exact hsub hcl hzW

theorem measurable_greenCov_inter_H (φ : HTest) :
    Measurable (fun W : Window => greenCov (IGBlueprint.H ∩ points W) φ φ) := by
  have h := (InteractingSLE.LocalSets.measurable_zeroGFFTestCov_compl φ φ).comp
    measurable_compl_window
  convert h using 1
  funext W
  change QuantumZipper.zeroGFFTestCov (IGBlueprint.H ∩ points W) φ φ =
    QuantumZipper.zeroGFFTestCov
      (QuantumZipper.H \ InteractingSLE.LocalSets.relClosureH (points W)ᶜ) φ φ
  rw [H_diff_relClosureH_compl_window]

/-! ### Tower-property reduction `SplitMean → LocalMean` -/

theorem localMean_of_splitMean {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℂ → ℝ} (hG : G ≤ mΩ)
    {h M : Ω → HField} {A : Ω → Window}
    (hh_m : AEMeasurable h P)
    (hA_m : Measurable[mΩ] A) (hM_m : Measurable[mΩ] M)
    (hA_sub : ∀ᵐ ω ∂P, points (A ω) ⊆ IGBlueprint.H)
    (hS : SplitMean (Background.proper hWin m) P G h A M) :
    LocalMean (Background.proper hWin m) P h A M := by
  let b : Background := Background.proper hWin m
  let R : Ω → Window × HField := fun ω => (A ω, b.gauge.pin (M ω))
  have hRm : Measurable R := hA_m.prodMk hM_m
  have hG₀ : readSigma P R ≤ mΩ := fun _ hs => MeasurableSpace.generateFrom_le (fun _ h => h.1) _ hs
  have hrecA : Recorded P (readSigma P R) A := by
    refine ⟨hA_m.aemeasurable, fun B hB => ?_⟩
    have hpre_m : MeasurableSet[readSigma P R] (R ⁻¹' (B ×ˢ univ)) :=
      MeasurableSpace.measurableSet_generateFrom
        ⟨hRm (hB.prod MeasurableSet.univ),
         ⟨R ⁻¹' (B ×ˢ univ), ⟨B ×ˢ univ, hB.prod MeasurableSet.univ, rfl⟩,
          ae_of_all _ fun _ => by simp [R]⟩⟩
    exact ⟨R ⁻¹' (B ×ˢ univ), hpre_m, ae_of_all _ fun _ => by simp [R]⟩
  have hrecM : Recorded P (readSigma P R) (b.gauge.pin ∘ M) := by
    refine ⟨hM_m.aemeasurable, fun B hB => ?_⟩
    have hpre_m : MeasurableSet[readSigma P R] (R ⁻¹' (univ ×ˢ B)) :=
      MeasurableSpace.measurableSet_generateFrom
        ⟨hRm (MeasurableSet.univ.prod hB),
         ⟨R ⁻¹' (univ ×ˢ B), ⟨univ ×ˢ B, MeasurableSet.univ.prod hB, rfl⟩,
          ae_of_all _ fun _ => by simp [R]⟩⟩
    exact ⟨R ⁻¹' (univ ×ˢ B), hpre_m, ae_of_all _ fun _ => by simp [R]⟩
  refine ⟨hrecA, hM_m.aemeasurable, hrecM, hS.2.2.2.1, aemeasurable_const, fun B hB => ?_, fun φ => ?_⟩
  · by_cases h0 : (0 : Fld b.U) ∈ B
    · exact ⟨univ, @MeasurableSet.univ Ω (readSigma P R), ae_of_all _ fun _ => by simp [h0]⟩
    · exact ⟨∅, @MeasurableSet.empty Ω (readSigma P R), ae_of_all _ fun _ => by simp [h0]⟩
  · let f : Ω → ℂ := fun ω => cis ((h ω - M ω) φ)
    let g : Ω → ℂ := fun ω => charGaussian 0 (greenCov (points (A ω)) φ φ)
    have hf_aem : AEMeasurable f P :=
      (show Continuous cis from by unfold cis; fun_prop).measurable.comp_aemeasurable
        (((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hh_m).sub
          ((LQGMetric.measurable_distOn_apply φ).comp hM_m).aemeasurable)
    have hf_int : Integrable f P :=
      (integrable_const (1 : ℝ)).mono' hf_aem.aestronglyMeasurable
        (ae_of_all _ fun _ => (norm_cis _).le)
    have hg_eq_ce : condExp G P f =ᵐ[P] g := hS.2.2.2.2.2.2 φ
    have hg_int : Integrable g P := integrable_condExp.congr hg_eq_ce
    have hg_meas_A : Measurable (fun W : Window => charGaussian 0 (greenCov (IGBlueprint.H ∩ points W) φ φ)) := by
      have hm_cov := measurable_greenCov_inter_H φ
      unfold charGaussian
      fun_prop
    have hg_sm : AEStronglyMeasurable[readSigma P R] g P := by
      let g' : Ω → ℂ := (fun W => charGaussian 0 (greenCov (IGBlueprint.H ∩ points W) φ φ)) ∘ Prod.fst ∘ R
      have hg'_sm : StronglyMeasurable[readSigma P R] g' :=
        ((hg_meas_A.comp measurable_fst).comp (N30_2ReadIndependence.measurable_readSigma hRm)).stronglyMeasurable
      refine ⟨g', hg'_sm, ?_⟩
      filter_upwards [hA_sub] with ω hsub
      simp only [g, g', Function.comp_apply, R, inter_eq_right.2 hsub]
    refine (ae_eq_condExp_of_forall_setIntegral_eq hG₀ hf_int (fun s _ _ => hg_int.integrableOn)
      (fun s hs _ => ?_) hg_sm).symm
    obtain ⟨C, hC, hsC⟩ := known_prod_of_recorded G hS.1 hS.2.2.1 hs
    have hset_eq : (s : Set Ω) =ᵐ[P] C := hsC.mono fun _ h => propext h
    rw [setIntegral_congr_set hset_eq, setIntegral_congr_set hset_eq]
    calc ∫ ω in C, g ω ∂P
        = ∫ ω in C, condExp G P f ω ∂P := setIntegral_congr_ae (hG C hC)
            (hg_eq_ce.symm.mono fun _ h _ => h)
      _ = ∫ ω in C, f ω ∂P := setIntegral_condExp hG hf_int hC

/-! ### Deterministic capacity stop of a `SignedCoupling` gives `SplitMean` and `LocalMean` -/

theorem measurable_window_of_hitting {Ω : Type} {m : MeasurableSpace Ω}
    {S : Ω → Set ℂ} (hS : Measurable[m, InteractingSLE.hittingSigma] S)
    (hS_open : ∀ ω, S ω ⊆ QuantumZipper.H ∧ IsOpen (QuantumZipper.H \ S ω)) :
    Measurable[m] (fun ω => (⟨QuantumZipper.H \ S ω, (hS_open ω).2⟩ : Window)) := by
  refine @measurable_generateFrom _ _ m _ _ ?_
  rintro _ ⟨U, hU, rfl⟩
  by_cases hUH : U ⊆ QuantumZipper.H
  · have heq : (fun ω => (⟨QuantumZipper.H \ S ω, (hS_open ω).2⟩ : Window)) ⁻¹'
        {V : Window | (U \ points V).Nonempty} =
        S ⁻¹' {T : Set ℂ | (T ∩ U).Nonempty} := by
      ext ω
      simp only [mem_preimage, mem_setOf_eq]
      have hset : U \ (QuantumZipper.H \ S ω) = S ω ∩ U := by
        ext z
        simp only [mem_diff, mem_inter_iff]
        exact ⟨fun ⟨hzU, hnot⟩ => ⟨by_contra fun hzS => hnot ⟨hUH hzU, hzS⟩, hzU⟩,
          fun ⟨hzS, hzU⟩ => ⟨hzU, fun h => h.2 hzS⟩⟩
      change (U \ (QuantumZipper.H \ S ω)).Nonempty ↔ (S ω ∩ U).Nonempty
      rw [hset]
    rw [heq]
    exact hS (InteractingSLE.LocalSets.measurableSet_hitting hU hUH)
  · have hne : (U \ QuantumZipper.H).Nonempty := Set.diff_nonempty.2 hUH
    have heq : (fun ω => (⟨QuantumZipper.H \ S ω, (hS_open ω).2⟩ : Window)) ⁻¹'
        {V : Window | (U \ points V).Nonempty} = Set.univ := by
      ext ω
      simp only [mem_preimage, mem_setOf_eq, mem_univ, iff_true]
      obtain ⟨z, hzU, hzH⟩ := hne
      exact ⟨z, hzU, fun h => hzH h.1⟩
    rw [heq]
    exact MeasurableSet.univ

theorem splitMean_of_const_stop {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ordered)
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
    (hC : SignedCoupling q w P F X B h)
    (r : RecordedDrive w X) (t : ℝ≥0)
    (htζ : ∀ᵐ ω ∂P, (t : ℝ≥0∞) < (X ω).life) :
    let hτ := isStoppingTime_const (driveInfo P w X r) t
    let b : Background := Background.proper hWin (w.mean q)
    ∃ (A : Ω → Window) (M : Ω → HField),
      Measurable[hτ.measurableSpace] A ∧
      Measurable[hτ.measurableSpace] M ∧
      (∀ ω, points (A ω) ⊆ IGBlueprint.H) ∧
      (∀ᵐ ω ∂P, points (A ω) = IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track t)) ∧
      SplitMean b P hτ.measurableSpace h A M ∧
      LocalMean b P h A M := by
  intro hτ b
  let τ : Ω → ℝ≥0∞ := fun _ => (t : ℝ≥0∞)
  haveI : IsProbabilityMeasure P := hC.1
  have hτ_le : hτ.measurableSpace ≤ mΩ := N2_2Integrand.stop_le hτ
  obtain ⟨A_set, hA_set_m, hA_set_ae, hA_set_open⟩ :=
    N2_2Integrand.exists_trace_version hC r hτ htζ
  let A : Ω → Window := fun ω => ⟨QuantumZipper.H \ A_set ω, (hA_set_open ω).2⟩
  have hA_meas : Measurable[hτ.measurableSpace] A :=
    measurable_window_of_hitting hA_set_m hA_set_open
  have hA_sub : ∀ ω, points (A ω) ⊆ IGBlueprint.H := fun ω => diff_subset
  have hA_eq : ∀ᵐ ω ∂P, points (A ω) = IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track t) := by
    filter_upwards [hA_set_ae] with ω hω
    change QuantumZipper.H \ A_set ω = IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track t)
    rw [hω]
    ext z; simp only [mem_diff, mem_inter_iff]; tauto
  obtain ⟨M, hM, hmean, hcf⟩ := N2_2Integrand.exists_master hC hq hw r hτ htζ
  have hharm := N2_2Integrand.ae_isHarmonicDistOn_master hC hq hw r hτ htζ hmean
  have hGG := N2_2Integrand.greenGiven_of hC r hτ htζ hM hcf
  have hGG_sub : GreenGiven P hτ.measurableSpace (fun ω => h ω - M ω) (fun _ => 0)
      (fun ω => points (A ω)) := by
    have h1 := greenGiven_sub_self hτ.measurableSpace hτ_le hC.2.1.2.1.aemeasurable hM hGG
    refine ⟨h1.1, h1.2.1, fun φ => ?_⟩
    filter_upwards [h1.2.2 φ, hA_eq] with ω h1ω hAω
    simpa [τ, hAω] using h1ω
  have hrecA : Recorded P hτ.measurableSpace A :=
    ⟨(hA_meas.mono hτ_le le_rfl).aemeasurable, fun S hS =>
      ⟨A ⁻¹' S, hA_meas hS, ae_of_all _ fun _ => Iff.rfl⟩⟩
  have hrecM : Recorded P hτ.measurableSpace (b.gauge.pin ∘ M) :=
    ⟨(hM.mono hτ_le le_rfl).aemeasurable, fun S hS =>
      ⟨M ⁻¹' S, hM hS, ae_of_all _ fun _ => Iff.rfl⟩⟩
  have hHarm_A : ∀ᵐ ω ∂P, HarmonicDist (M ω) (points (A ω)) := by
    filter_upwards [hharm, hA_eq] with ω hhω hAω
    rw [hAω]
    exact hhω
  have hSplit : SplitMean b P hτ.measurableSpace h A M :=
    ⟨hrecA, (hM.mono hτ_le le_rfl).aemeasurable, hrecM, hHarm_A, hGG_sub⟩
  have hLocal : LocalMean b P h A M :=
    localMean_of_splitMean hτ.measurableSpace hτ_le hC.2.1.2.1.aemeasurable
      (hA_meas.mono hτ_le le_rfl) (hM.mono hτ_le le_rfl)
      (ae_of_all _ hA_sub) hSplit
  exact ⟨A, M, hA_meas, hM, hA_sub, hA_eq, hSplit, hLocal⟩

/-! ### Changing the window and the mean on a null set -/

/-- A split mean only depends on the almost sure classes of its window and its mean. -/
theorem splitMean_congr {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {b : Background} {h : Ω → Fld b.U} {A A' : Ω → Window} {M M' : Ω → Fld b.U}
    (hA : A =ᵐ[P] A') (hM : M =ᵐ[P] M') (H : SplitMean b P G h A M) : SplitMean b P G h A' M' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  have hpin : (b.gauge.pin ∘ M) =ᵐ[P] (b.gauge.pin ∘ M') := hM.mono fun ω hω => congrArg b.gauge.pin hω
  refine ⟨⟨h1.1.congr hA, fun B hB => ?_⟩, h2.congr hM, ⟨h3.1.congr hpin, fun B hB => ?_⟩, ?_,
    h5.1, h5.2.1, fun φ => ?_⟩
  · obtain ⟨C, hC, hCE⟩ := h1.2 B hB
    refine ⟨C, hC, ?_⟩
    filter_upwards [hCE, hA] with ω e1 e2
    have e3 : ω ∈ A ⁻¹' B ↔ ω ∈ A' ⁻¹' B := by rw [mem_preimage, mem_preimage, e2]
    exact e3.symm.trans e1
  · obtain ⟨C, hC, hCE⟩ := h3.2 B hB
    refine ⟨C, hC, ?_⟩
    filter_upwards [hCE, hpin] with ω e1 e2
    have e3 : ω ∈ (b.gauge.pin ∘ M) ⁻¹' B ↔ ω ∈ (b.gauge.pin ∘ M') ⁻¹' B := by
      rw [mem_preimage, mem_preimage, e2]
    exact e3.symm.trans e1
  · filter_upwards [h4, hA, hM] with ω e1 e2 e3
    rw [← e2, ← e3]
    exact e1
  · have hf : (fun ω => cis ((h ω - M ω) φ)) =ᵐ[P] fun ω => cis ((h ω - M' ω) φ) :=
      hM.mono fun ω hω => congrArg (fun m : Fld b.U => cis ((h ω - m) φ)) hω
    have hg : (fun ω => charGaussian ((0 : Fld b.U) φ) (greenCov ((points ∘ A) ω) φ φ)) =ᵐ[P]
        fun ω => charGaussian ((0 : Fld b.U) φ) (greenCov ((points ∘ A') ω) φ φ) :=
      hA.mono fun ω hω => congrArg
        (fun W : Window => charGaussian ((0 : Fld b.U) φ) (greenCov (points W) φ φ)) hω
    exact (condExp_congr_ae hf).symm.trans ((h5.2.2 φ).trans hg)

/-- A local mean only depends on the almost sure classes of its window and its mean. -/
theorem localMean_congr {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {b : Background} {h : Ω → Fld b.U} {A A' : Ω → Window} {M M' : Ω → Fld b.U}
    (hA : A =ᵐ[P] A') (hM : M =ᵐ[P] M') (H : LocalMean b P h A M) : LocalMean b P h A' M' := by
  have hG : readSigma P (fun x => (A x, b.gauge.pin (M x))) =
      readSigma P (fun x => (A' x, b.gauge.pin (M' x))) := by
    refine N21_1Pair.disk_readSigma_congr ?_
    filter_upwards [hA, hM] with ω h1 h2
    exact Prod.ext h1 (congrArg b.gauge.pin h2)
  have h1 : SplitMean b P (readSigma P (fun x => (A x, b.gauge.pin (M x)))) h A' M' :=
    splitMean_congr _ hA hM H
  unfold LocalMean
  rw [← hG]
  exact h1

end IGBlueprint.Lib.N27_4
