import IGBlueprint.Lib.N72_6FinJoiB
import IGBlueprint.Lib.N72_6FinGraH
import InteractingSLE.WangWu.ReverseContactMartFilt2Union

/-!
# Node 72.6: `JoinStep`

`N43_5Fin.joinStep` needs both records to be read from the field. Here only the first one is: its marks are events of the field, so they are conditionally independent
of the second record given the field (`condIndep_of_det`), and the union law of IG I for conditionally independent marks applies.
`joinO`: the joint kernel. `joinStep`: with the missed banks (`oddO`) and the growth (`growO`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function TopologicalSpace
open scoped Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N72_6Fin.Gra

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_5Fin
open InteractingSLE.LocalSets InteractingSLE.WholeField

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField}

/-- Marks which are events of `𝒜` up to null sets are conditionally independent of all others given `𝒜`. -/
theorem condIndep_of_det {Ω : Type} {𝒜 ℋ₁ ℋ₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hA : 𝒜 ≤ mΩ) (h₂ : ℋ₂ ≤ mΩ) (hdet : ℋ₁ ≤ aeSigma 𝒜 P) :
    LQGMetric.CondIndepEv 𝒜 ℋ₁ ℋ₂ P := by
  intro a b ha hb
  obtain ⟨a', ha', he⟩ := hdet a ha
  have hbm : MeasurableSet b := h₂ b hb
  have i1 : Integrable (b.indicator fun _ => (1 : ℝ)) P := (integrable_const _).indicator hbm
  have e1 : ((a ∩ b).indicator fun _ => (1 : ℝ)) =ᵐ[P] a'.indicator (b.indicator fun _ => (1 : ℝ)) := by
    rw [indicator_indicator]
    exact indicator_ae_eq_of_ae_eq_set (he.inter (ae_eq_refl b))
  have e2 : P⟦a | 𝒜⟧ =ᵐ[P] a'.indicator fun _ => (1 : ℝ) := by
    refine (condExp_congr_ae (indicator_ae_eq_of_ae_eq_set he)).trans ?_
    rw [condExp_of_stronglyMeasurable hA (stronglyMeasurable_const.indicator ha') ((integrable_const _).indicator (hA _ ha'))]
  filter_upwards [(condExp_congr_ae e1).trans (condExp_indicator i1 ha'), e2] with ω a1 a2
  rw [a1, Pi.mul_apply, a2]
  by_cases hω : ω ∈ a'
  · rw [indicator_of_mem hω, indicator_of_mem hω, one_mul]
  · rw [indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]

/-- The marks of a record which is read from the field are events of the field. -/
theorem read_le (m : ℂ → ℝ) {Y : Type} [MeasurableSpace Y] {F : Ω → Y} (hR : Recovers P h F) :
    readSigma P F ≤ aeSigma (MeasurableSpace.comap (fun ω => N43_5Fin.ctr m (h ω)) inferInstance) P := by
  intro B hB
  obtain ⟨-, _, ⟨C, hC, rfl⟩, hBC⟩ := N42_1Fin.mem_readSigma.1 hB
  obtain ⟨-, f, hf, hfF⟩ := hR
  refine ⟨(fun ω => N43_5Fin.ctr m (h ω)) ⁻¹' ((fun x => x - (0 - regular hWin m)) ⁻¹' (f ⁻¹' C)), ⟨_, ?_, rfl⟩, ?_⟩
  · exact (N27_3K1.measurable_sub_fld2 (U := hWin) measurable_id measurable_const : Measurable fun x : HField => _) (hf hC)
  · filter_upwards [hBC, hfF] with ω a1 a2
    refine propext ?_
    show ω ∈ B ↔ f (N43_5Fin.ctr m (h ω) - (0 - regular hWin m)) ∈ C
    rw [N43_5Fin.ctr, zero_sub, sub_neg_eq_add, sub_add_cancel, a2]
    exact a1

/-- The centred field is a zero-boundary field. -/
theorem gff_ctrO {m : ℂ → ℝ} (hm : Mean m) (hfd : GFF P h m) :
    LQGMetric.IsZeroBoundaryGFF InteractingSLE.upperHalfPlaneOpens (fun ω => N43_5Fin.ctr m (h ω)) P :=
  ((N25_2.gff_iff (N37_3Cy.locInt_harmH hm.1)).1 hfd).2.2

/-- **The joint kernel** of two records, the first one read from the field. -/
theorem joinO {m : ℂ → ℝ} {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {F₁ : Ω → Y₁} {F₂ : Ω → Y₂} {S₁ : Y₁ → Set ℂ} {S₂ : Y₂ → Set ℂ} {T₁ T₂ : Ω → HField}
    (hm : Mean m) (hfd : GFF P h m) (k₁ : KernO P h F₁ S₁ T₁) (k₂ : KernO P h F₂ S₂ T₂) (hR : Recovers P h F₁) :
    ∃ M : Ω → HField, Measurable M ∧ KernO P h (fun ω => ((F₁ ω, F₂ ω), M ω)) (fun y => S₁ y.1.1 ∪ S₂ y.1.2) M := by
  have hP : IsProbabilityMeasure P := hfd.1
  have hhm : Measurable h := hfd.2.1
  have hcm : Measurable fun ω => N43_5Fin.ctr m (h ω) := (measurable_ctr _).comp hhm
  have hle₁ := N30_2Ker.readSigma_le (P := P) F₁
  have hle₂ := N30_2Ker.readSigma_le (P := P) F₂
  have hle : readSigma P F₁ ⊔ readSigma P F₂ ≤ mΩ := sup_le hle₁ hle₂
  have hX := gff_ctrO hm hfd
  let A : Ω → Set ℂ := fun ω => k₁.rem ω ∪ k₂.rem ω
  have hloc : IsHistoryAvoidanceLocal (readSigma P F₁ ⊔ readSigma P F₂) A (fun ω => N43_5Fin.ctr m (h ω)) P :=
    InteractingSLE.WangWu.isHistoryAvoidanceLocal_union hle₁ hle₂ le_rfl le_rfl k₁.measurable_rem k₂.measurable_rem
      (condIndep_of_det hcm.comap_le hle₂ (read_le m hR)) (k₁.local hhm hm) (k₂.local hhm hm)
  have hAm : @Measurable _ _ _ InteractingSLE.hittingSigma A := by
    refine @measurable_generateFrom _ _ _ _ _ ?_
    rintro _ ⟨U, hU, hUH, rfl⟩
    have h1 := hle₁ _ (k₁.measurable_rem (measurableSet_avoid hU hUH))
    have h2 := hle₂ _ (k₂.measurable_rem (measurableSet_avoid hU hUH))
    convert (h1.inter h2).compl using 1
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, mem_compl_iff, mem_inter_iff, A, ← not_disjoint_iff_nonempty_inter,
      disjoint_union_left]
  have hoff : ∀ᵐ ω ∂P, H \ A ω = H \ (S₁ (F₁ ω) ∪ S₂ (F₂ ω)) ∧ IsOpen (H \ (S₁ (F₁ ω) ∪ S₂ (F₂ ω))) := by
    filter_upwards [k₁.off_rem, k₂.off_rem, k₁.isOpen, k₂.isOpen] with ω h1 h2 h3 h4
    refine ⟨?_, ?_⟩
    · show H \ (k₁.rem ω ∪ k₂.rem ω) = _
      rw [← sdiff_inter_sdiff, h1, h2, sdiff_inter_sdiff]
    · rw [← sdiff_inter_sdiff]; exact h3.inter h4
  have hAc : ∀ᵐ ω ∂P, A ω ⊆ H ∧ IsOpen (H \ A ω) := hoff.mono fun ω hh =>
    ⟨union_subset inter_subset_left inter_subset_left, by rw [hh.1]; exact hh.2⟩
  have hls : InteractingSLE.IsLocalSet A (fun ω => N43_5Fin.ctr m (h ω)) P := ((isLocalSet_tfae hX hAm hAc).out 1 4).1 hloc.isAvoidanceLocal
  obtain ⟨g, hg⟩ := InteractingSLE.LocalSets.IsLocalSet.exists_isLocalSetMean hX hAm hls
  have hgerm := germSigma_le hAm hcm
  have hgm : Measurable g := hg.1.mono hgerm le_rfl
  let M : Ω → HField := fun ω => g ω + regular hWin m
  have hMm : Measurable M := by
    have := N27_3K1.measurable_sub_fld2 (U := hWin) hgm (measurable_const (a := -regular hWin m))
    convert this using 2
    simp [M]
  have hsets : ∀ O : Set ℂ, IsOpen O → O ⊆ H →
      MeasurableSet {y : (Y₁ × Y₂) × HField | Disjoint (S₁ y.1.1 ∪ S₂ y.1.2) O} := fun O hO hOH => by
    have h1 := (measurable_fst.comp measurable_fst : Measurable fun y : (Y₁ × Y₂) × HField => y.1.1) (k₁.sets O hO hOH)
    have h2 := (measurable_snd.comp measurable_fst : Measurable fun y : (Y₁ × Y₂) × HField => y.1.2) (k₂.sets O hO hOH)
    convert h1.inter h2 using 1
    ext y
    simp only [disjoint_union_left, mem_ofPred_eq, mem_inter_iff, mem_preimage, Function.comp_apply]
  have hFm : AEMeasurable (fun ω => ((F₁ ω, F₂ ω), M ω)) P := (k₁.meas.prodMk k₂.meas).prodMk hMm.aemeasurable
  refine ⟨M, hMm, hFm, hsets, hoff.mono fun ω hh => hh.2, ⟨hMm.aemeasurable, fun B hB => ?_, fun φ => ?_⟩, ?_⟩
  · refine ⟨M ⁻¹' B, N42_1Fin.mem_readSigma.2 ⟨hMm hB, _, ⟨univ ×ˢ B, MeasurableSet.univ.prod hB, rfl⟩, ?_⟩, ae_of_all _ fun _ => Iff.rfl⟩
    exact ae_of_all _ fun ω => by simp
  · -- the kernel given the germ and both records
    have hGle : (germSigma A (fun ω => N43_5Fin.ctr m (h ω)) ⊔ (readSigma P F₁ ⊔ readSigma P F₂)) ≤ mΩ := sup_le hgerm hle
    obtain ⟨Mφ, -, h1, h2⟩ := exists_condExp_germSigma_history hX hAm hle hloc hAc φ
    have h3 := InteractingSLE.WangWu.IsLocalSetMean.ae_eq_condExp_germSigma_sup hX hAm hls hle hloc hg φ
    have hcov : ∀ᵐ ω ∂P, QuantumZipper.H \ InteractingSLE.LocalSets.relClosureH (A ω) = H \ (S₁ (F₁ ω) ∪ S₂ (F₂ ω)) := by
      filter_upwards [hAc, hoff] with ω a1 a2
      rw [← a2.1, relClosureH_eq a1.1 a1.2]
      rfl
    set c : ℂ := Complex.exp (Complex.I * (regular hWin m φ : ℂ)) with hc
    have e1 : (fun ω : Ω => cis (h ω φ)) = c • fun ω : Ω => Complex.exp (Complex.I * (N43_5Fin.ctr m (h ω) φ : ℂ)) := by
      funext ω
      rw [Pi.smul_apply, smul_eq_mul, hc, cis_eq, ← Complex.exp_add, ctr_apply]
      congr 1; push_cast; ring
    have h4 : P[fun ω : Ω => cis (h ω φ) | (germSigma A (fun ω => N43_5Fin.ctr m (h ω)) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))] =ᵐ[P]
        fun ω => charGaussian (M ω φ) (greenCov (H \ (S₁ (F₁ ω) ∪ S₂ (F₂ ω))) φ φ) := by
      rw [e1]
      refine (condExp_smul c _ (germSigma A (fun ω => N43_5Fin.ctr m (h ω)) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))).trans ?_
      filter_upwards [h1, h2, h3, hcov] with ω a1 a2 a3 a4
      rw [Pi.smul_apply, smul_eq_mul, ← a2, a1, ← a3, a4, charGaussian, hc, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1
      show _ = Complex.I * ((g ω φ + regular hWin m φ : ℝ) : ℂ) - _
      push_cast; ring
    -- the record is read from the germ and the two records
    let Z : Ω → (Y₁ × Y₂) × HField := fun ω => ((k₁.meas.mk F₁ ω, k₂.meas.mk F₂ ω), M ω)
    have hZe : ∀ᵐ ω ∂P, ((F₁ ω, F₂ ω), M ω) = Z ω := by
      filter_upwards [k₁.meas.ae_eq_mk, k₂.meas.ae_eq_mk] with ω a1 a2
      show _ = ((k₁.meas.mk F₁ ω, k₂.meas.mk F₂ ω), M ω)
      rw [← a1, ← a2]
    have hZm : Measurable[(germSigma A (fun ω => N43_5Fin.ctr m (h ω)) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))] Z := by
      have b1 : Measurable[(germSigma A (fun ω => N43_5Fin.ctr m (h ω)) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))] (k₁.meas.mk F₁) := (N30_2Ker.measurable_mk_readSigma k₁.meas).mono (le_sup_left.trans le_sup_right) le_rfl
      have b2 : Measurable[(germSigma A (fun ω => N43_5Fin.ctr m (h ω)) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))] (k₂.meas.mk F₂) := (N30_2Ker.measurable_mk_readSigma k₂.meas).mono (le_sup_right.trans le_sup_right) le_rfl
      have b3 : Measurable[(germSigma A (fun ω => N43_5Fin.ctr m (h ω)) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))] M := by
        have := @N27_3K1.measurable_sub_fld2 Ω (germSigma A (fun ω => N43_5Fin.ctr m (h ω)) ⊔ (readSigma P F₁ ⊔ readSigma P F₂)) hWin g (fun _ => -regular hWin m) (hg.1.mono le_sup_left le_rfl)
          (@measurable_const _ _ _ (germSigma A (fun ω => N43_5Fin.ctr m (h ω)) ⊔ (readSigma P F₁ ⊔ readSigma P F₂)) _)
        convert this using 2
        simp [M]
      exact (b1.prodMk b2).prodMk b3
    have hFG : readSigma P (fun ω => ((F₁ ω, F₂ ω), M ω)) ≤ (germSigma A (fun ω => N43_5Fin.ctr m (h ω)) ⊔ (readSigma P F₁ ⊔ readSigma P F₂)) := by
      intro B hB
      obtain ⟨hBm, _, ⟨C, hC, rfl⟩, hBC⟩ := N42_1Fin.mem_readSigma.1 hB
      have b1 : MeasurableSet[(germSigma A (fun ω => N43_5Fin.ctr m (h ω)) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))] (Z ⁻¹' C) := hZm hC
      have hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[(germSigma A (fun ω => N43_5Fin.ctr m (h ω)) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))] N := fun N h1 h2 =>
        (le_sup_left.trans le_sup_right : readSigma P F₁ ≤ (germSigma A (fun ω => N43_5Fin.ctr m (h ω)) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))) _ (N42_1Fin.readSigma_null N h1 h2)
      have he : ∀ᵐ ω ∂P, ω ∈ B ↔ ω ∈ Z ⁻¹' C := by
        filter_upwards [hBC, hZe] with ω a1 a2
        rw [a1, mem_preimage, mem_preimage, a2]
      have n1 : MeasurableSet[(germSigma A (fun ω => N43_5Fin.ctr m (h ω)) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))] (Z ⁻¹' C \ B) := hnull _ ((hGle _ b1).diff hBm)
        (measure_eq_zero_iff_ae_notMem.2 (he.mono fun ω hh ω' => ω'.2 (hh.2 ω'.1)))
      have n2 : MeasurableSet[(germSigma A (fun ω => N43_5Fin.ctr m (h ω)) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))] (B \ Z ⁻¹' C) := hnull _ (hBm.diff (hGle _ b1))
        (measure_eq_zero_iff_ae_notMem.2 (he.mono fun ω hh ω' => ω'.2 (hh.1 ω'.1)))
      have e : B = (Z ⁻¹' C \ (Z ⁻¹' C \ B)) ∪ (B \ Z ⁻¹' C) := by
        ext ω; simp only [mem_union, Set.mem_sdiff]; tauto
      rw [e]
      exact (b1.diff n1).union n2
    have hΨ : Measurable fun y : (Y₁ × Y₂) × HField =>
        charGaussian (y.2 φ) (greenCov (points (wdw (S₁ y.1.1 ∪ S₂ y.1.2))) φ φ) := by
      have c1 : Measurable fun y : (Y₁ × Y₂) × HField => greenCov (points (wdw (S₁ y.1.1 ∪ S₂ y.1.2))) φ φ :=
        (N25_4Fin.measurable_gc φ).comp (measurable_wdw (S := fun y : (Y₁ × Y₂) × HField => S₁ y.1.1 ∪ S₂ y.1.2) hsets)
      have c2 : Measurable fun y : (Y₁ × Y₂) × HField => y.2 φ := (N30_2Ker.measurable_eval_fld φ).comp measurable_snd
      unfold charGaussian
      fun_prop
    have hR : AEStronglyMeasurable[readSigma P (fun ω => ((F₁ ω, F₂ ω), M ω))]
        (fun ω => charGaussian (M ω φ) (greenCov (H \ (S₁ (F₁ ω) ∪ S₂ (F₂ ω))) φ φ)) P := by
      refine ⟨_, (hΨ.comp (N30_2Ker.measurable_mk_readSigma hFm)).stronglyMeasurable, ?_⟩
      filter_upwards [hFm.ae_eq_mk, hoff] with ω a1 a2
      rw [Function.comp_apply, ← a1]
      show _ = charGaussian (M ω φ) (greenCov (points (wdw (S₁ (F₁ ω) ∪ S₂ (F₂ ω)))) φ φ)
      rw [points_wdw a2.2]
    have hint : Integrable (fun ω => charGaussian (M ω φ) (greenCov (H \ (S₁ (F₁ ω) ∪ S₂ (F₂ ω))) φ φ)) P :=
      (integrable_congr h4).1 integrable_condExp
    refine (condExp_condExp_of_le hFG hGle).symm.trans ((condExp_congr_ae h4).trans ?_)
    exact condExp_of_aestronglyMeasurable' (hFG.trans hGle) hR hint
  · filter_upwards [hg.2.1, hoff] with ω h1 h2
    have h3 : HarmonicDist (g ω) (H \ A ω) := h1
    rw [h2.1] at h3
    exact harmonicDist_add hm sdiff_subset h3

/-- **`JoinStep`** of node 72.6. -/
theorem joinStep : JoinStep := by
  intro Ω Y₁ Y₂ _ _ _ _ _ _ P h m F₁ F₂ S₁ S₂ T₁ T₂ hm hfd k₁ k₂ hR hc
  obtain ⟨M, hM, k⟩ := joinO hm hfd k₁ k₂ hR
  refine ⟨M, hM, k, ?_⟩
  have l₁ : readSigma P F₁ ≤ readSigma P fun ω => ((F₁ ω, F₂ ω), M ω) :=
    N26_1Fin.readSigma_mono (f := fun y : (Y₁ × Y₂) × HField => y.1.1) (measurable_fst.comp measurable_fst) (ae_of_all _ fun _ => rfl)
  have l₂ : readSigma P F₂ ≤ readSigma P fun ω => ((F₁ ω, F₂ ω), M ω) :=
    N26_1Fin.readSigma_mono (f := fun y : (Y₁ × Y₂) × HField => y.1.2) (measurable_snd.comp measurable_fst) (ae_of_all _ fun _ => rfl)
  filter_upwards [oddO hfd k₁ k l₁ (hc.mono fun ω a => ⟨subset_union_left, a.1⟩), oddO hfd k₂ k l₂ (hc.mono fun ω a => ⟨subset_union_right, a.2⟩),
    growO hm hfd k] with ω a1 a2 a3
  exact ⟨a1, a2, a3⟩

end IGBlueprint.Lib.N72_6Fin.Gra
