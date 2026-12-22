import IGBlueprint.Lib.N43_5FinOddP
import IGBlueprint.Lib.N25_4FinSel
import InteractingSLE.Spec.Coupling.WFSLeafFreezeLocal
import InteractingSLE.Spec.Supplement.WalkUnionLaw
import InteractingSLE.WangWu.PrefixLocalMean

/-!
# Node 43.5: `JoinStep`

A kernel given a record makes the removed set local with the record as marks. Two records which are read from the field are
determined by the field, so the union is local for both records together, and the germ of the union with the records gives the
Gaussian kernel with a mean `M`. It is then read from the two records and `M` alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Classical

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint
open InteractingSLE.LocalSets InteractingSLE.WholeField

variable {P : Measure HField} {Y : Type} [MeasurableSpace Y] {F : HField → Y} {S : Y → Set ℂ} {T : HField → HField}

/-- The removed set in the half-plane, as a function of the completed record. -/
def Kern.rem (k : Kern P F S T) (h : HField) : Set ℂ := H ∩ S (k.meas.mk F h)

theorem Kern.measurable_rem (k : Kern P F S T) : Measurable[readSigma P F, InteractingSLE.hittingSigma] k.rem := by
  refine @measurable_generateFrom _ _ (readSigma P F) _ _ ?_
  rintro _ ⟨U, hU, hUH, rfl⟩
  have h1 := N30_2Ker.measurable_mk_readSigma k.meas (k.sets U hU hUH).compl
  convert h1 using 1
  ext h
  simp only [mem_preimage, mem_ofPred_eq, mem_compl_iff, not_disjoint_iff_nonempty_inter, Kern.rem]
  constructor
  · rintro ⟨z, ⟨-, h2⟩, h3⟩; exact ⟨z, h2, h3⟩
  · rintro ⟨z, h2, h3⟩; exact ⟨z, ⟨hUH h3, h2⟩, h3⟩

theorem sdiff_rem {A B : Set ℂ} : A \ (A ∩ B) = A \ B := by
  ext z; simp only [Set.mem_sdiff, mem_inter_iff]; tauto

theorem Kern.rem_eq (k : Kern P F S T) : ∀ᵐ h ∂P, k.rem h = H ∩ S (F h) := by
  filter_upwards [k.meas.ae_eq_mk] with h hh
  rw [Kern.rem, ← hh]

theorem Kern.off_rem (k : Kern P F S T) : ∀ᵐ h ∂P, H \ k.rem h = H \ S (F h) := by
  filter_upwards [k.rem_eq] with h hh
  rw [hh, sdiff_rem]

/-- The centred field. -/
def ctr (m : ℂ → ℝ) (h : HField) : HField := h - regular hWin m

theorem measurable_ctr (m : ℂ → ℝ) : Measurable (ctr m) := N27_3K1.measurable_sub_fld2 measurable_id measurable_const

theorem ctr_apply (m : ℂ → ℝ) (h : HField) (φ : HTest) : ctr m h φ = h φ - regular hWin m φ := rfl

theorem gff_ctr {m : ℂ → ℝ} (hm : Mean m) (hfd : GFF P id m) :
    LQGMetric.IsZeroBoundaryGFF InteractingSLE.upperHalfPlaneOpens (ctr m) P :=
  ((N25_2.gff_iff (N37_3Cy.locInt_harmH hm.1)).1 hfd).2.2

theorem event_ctr (m : ℂ → ℝ) {A : Set HField} (hA : MeasurableSet A) :
    MeasurableSet[aeSigma (MeasurableSpace.comap (ctr m) inferInstance) P] A := by
  refine ⟨A, ⟨(fun h => h - (0 - regular hWin m)) ⁻¹' A, ?_, ?_⟩, EventuallyEqSet.rfl⟩
  · exact (N27_3K1.measurable_sub_fld2 (U := hWin) measurable_id measurable_const : Measurable fun h : HField => _) hA
  · ext h
    simp only [mem_preimage, ctr, zero_sub, sub_neg_eq_add, sub_add_cancel]

theorem harmonicDist_ctr {m : ℂ → ℝ} (hm : Mean m) {A : Set ℂ} (hA : A ⊆ H) {T : HField} (hT : HarmonicDist T A) :
    HarmonicDist (ctr m T) A := by
  obtain ⟨g, h1, h2⟩ := hT
  refine ⟨fun z => g z - m z, fun z hz => (h1 z hz).sub (hm.1 z (hA hz)), fun φ hφ => ?_⟩
  have i1 := N27_1Fin.integrable_harm (fun w hw => (h1 w hw).1.continuousAt.continuousWithinAt) φ hφ
  have i2 := N27_1Fin.integrable_harm (fun w hw => ((hm.1 w (hA hw)).1.continuousAt.continuousWithinAt)) φ hφ
  rw [ctr_apply, h2 φ hφ, N25_2.regular_apply (N37_3Cy.locInt_harmH hm.1), ← integral_sub i1 i2]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

theorem harmonicDist_add {m : ℂ → ℝ} (hm : Mean m) {A : Set ℂ} (hA : A ⊆ H) {T : HField} (hT : HarmonicDist T A) :
    HarmonicDist (T + regular hWin m) A := by
  obtain ⟨g, h1, h2⟩ := hT
  refine ⟨fun z => g z + m z, fun z hz => (h1 z hz).add (hm.1 z (hA hz)), fun φ hφ => ?_⟩
  have i1 := N27_1Fin.integrable_harm (fun w hw => (h1 w hw).1.continuousAt.continuousWithinAt) φ hφ
  have i2 := N27_1Fin.integrable_harm (fun w hw => ((hm.1 w (hA hw)).1.continuousAt.continuousWithinAt)) φ hφ
  show T φ + regular hWin m φ = _
  rw [h2 φ hφ, N25_2.regular_apply (N37_3Cy.locInt_harmH hm.1), ← integral_add i1 i2]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

theorem cis_eq (x : ℝ) : cis x = Complex.exp (Complex.I * x) := by rw [cis, mul_comm]

/-- **A record with a kernel marks its removed set.** -/
theorem Kern.local [IsProbabilityMeasure P] (k : Kern P F S T) {m : ℂ → ℝ} (hm : Mean m) :
    IsHistoryAvoidanceLocal (readSigma P F) k.rem (ctr m) P := by
  have hle := N30_2Ker.readSigma_le (P := P) F
  refine InteractingSLE.WFS.isHistoryAvoidanceLocal_of_retainedKernel (M := fun h => ctr m (T h)) hle (measurable_ctr m)
    k.measurable_rem ?_ ?_ fun φ => ?_
  · filter_upwards [k.off_rem, k.isOpen] with h h1 h2
    exact ⟨inter_subset_left, h1.symm ▸ h2⟩
  · filter_upwards [k.off_rem, k.harm] with h h1 h2
    have h3 := harmonicDist_ctr hm sdiff_subset h2
    rw [← h1] at h3
    exact h3
  · set c : ℂ := Complex.exp (-(Complex.I * (regular hWin m φ : ℂ))) with hc
    have e1 : (fun h : HField => Complex.exp (Complex.I * (ctr m h φ : ℂ))) = c • fun h : HField => cis (h φ) := by
      funext h
      rw [Pi.smul_apply, smul_eq_mul, hc, cis_eq, ← Complex.exp_add, ctr_apply]
      congr 1; push_cast; ring
    rw [e1]
    refine (condExp_smul c (fun h : HField => cis (h φ)) (readSigma P F)).trans ?_
    filter_upwards [k.green.2.2 φ, k.off_rem] with h h2 h3
    simp only [id] at h2
    rw [Pi.smul_apply, smul_eq_mul, h2, show rangeKerCF (ctr m (T h)) (QuantumZipper.H \ k.rem h) φ =
      rangeKerCF (ctr m (T h)) (H \ S (F h)) φ from congrArg (fun V => rangeKerCF (ctr m (T h)) V φ) h3, charGaussian, rangeKerCF, hc, ← Complex.exp_add, ctr_apply]
    congr 1; push_cast; ring

/-- **`JoinStep`.** -/
theorem joinStep : JoinStep := by
  intro P m Y₁ Y₂ _ _ F₁ F₂ S₁ S₂ T₁ T₂ hm hfd k₁ k₂
  have hP : IsProbabilityMeasure P := hfd.1
  have hle₁ := N30_2Ker.readSigma_le (P := P) F₁
  have hle₂ := N30_2Ker.readSigma_le (P := P) F₂
  have hle : readSigma P F₁ ⊔ readSigma P F₂ ≤ (inferInstance : MeasurableSpace HField) := sup_le hle₁ hle₂
  have hX := gff_ctr hm hfd
  let A : HField → Set ℂ := fun h => k₁.rem h ∪ k₂.rem h
  have hloc : IsHistoryAvoidanceLocal (readSigma P F₁ ⊔ readSigma P F₂) A (ctr m) P :=
    InteractingSLE.Theorem14.WalkLaw.isHistoryAvoidanceLocal_union_of_det (measurable_ctr m)
      (fun U hU => k₁.measurable_rem (measurableSet_avoid U.isOpen hU))
      (fun U hU => k₂.measurable_rem (measurableSet_avoid U.isOpen hU))
      (fun B hB => event_ctr m (hle₁ B hB)) (fun B hB => event_ctr m (hle₂ B hB)) (k₁.local hm) (k₂.local hm)
  have hAm : @Measurable _ _ _ InteractingSLE.hittingSigma A := by
    refine @measurable_generateFrom _ _ _ _ _ ?_
    rintro _ ⟨U, hU, hUH, rfl⟩
    have h1 := hle₁ _ (k₁.measurable_rem (measurableSet_avoid hU hUH))
    have h2 := hle₂ _ (k₂.measurable_rem (measurableSet_avoid hU hUH))
    convert (h1.inter h2).compl using 1
    ext h
    simp only [mem_preimage, mem_ofPred_eq, mem_compl_iff, mem_inter_iff, A, ← not_disjoint_iff_nonempty_inter,
      disjoint_union_left]
  have hoff : ∀ᵐ h ∂P, H \ A h = H \ (S₁ (F₁ h) ∪ S₂ (F₂ h)) ∧ IsOpen (H \ (S₁ (F₁ h) ∪ S₂ (F₂ h))) := by
    filter_upwards [k₁.off_rem, k₂.off_rem, k₁.isOpen, k₂.isOpen] with h h1 h2 h3 h4
    refine ⟨?_, ?_⟩
    · show H \ (k₁.rem h ∪ k₂.rem h) = _
      rw [← sdiff_inter_sdiff, h1, h2, sdiff_inter_sdiff]
    · rw [← sdiff_inter_sdiff]; exact h3.inter h4
  have hAc : ∀ᵐ h ∂P, A h ⊆ H ∧ IsOpen (H \ A h) := hoff.mono fun h hh =>
    ⟨union_subset inter_subset_left inter_subset_left, by rw [hh.1]; exact hh.2⟩
  have hls : InteractingSLE.IsLocalSet A (ctr m) P := ((isLocalSet_tfae hX hAm hAc).out 1 4).1 hloc.isAvoidanceLocal
  obtain ⟨g, hg⟩ := InteractingSLE.LocalSets.IsLocalSet.exists_isLocalSetMean hX hAm hls
  have hgerm := germSigma_le hAm (measurable_ctr m)
  have hgm : Measurable g := hg.1.mono hgerm le_rfl
  let M : HField → HField := fun h => g h + regular hWin m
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
  have hFm : AEMeasurable (fun h => ((F₁ h, F₂ h), M h)) P := (k₁.meas.prodMk k₂.meas).prodMk hMm.aemeasurable
  refine ⟨M, hMm, hFm, hsets, hoff.mono fun h hh => hh.2, ⟨hMm.aemeasurable, fun B hB => ?_, fun φ => ?_⟩, ?_⟩
  · refine ⟨M ⁻¹' B, N42_1Fin.mem_readSigma.2 ⟨hMm hB, _, ⟨univ ×ˢ B, MeasurableSet.univ.prod hB, rfl⟩, ?_⟩, ae_of_all _ fun _ => Iff.rfl⟩
    exact ae_of_all _ fun h => by simp
  · -- the kernel given the germ and both records
    have hGle : (germSigma A (ctr m) ⊔ (readSigma P F₁ ⊔ readSigma P F₂)) ≤ (LQGMetric.DistOn.measurableSpace hWin) := sup_le hgerm hle
    obtain ⟨Mφ, -, h1, h2⟩ := exists_condExp_germSigma_history hX hAm hle hloc hAc φ
    have h3 := InteractingSLE.WangWu.IsLocalSetMean.ae_eq_condExp_germSigma_sup hX hAm hls hle hloc hg φ
    have hcov : ∀ᵐ h ∂P, QuantumZipper.H \ InteractingSLE.LocalSets.relClosureH (A h) = H \ (S₁ (F₁ h) ∪ S₂ (F₂ h)) := by
      filter_upwards [hAc, hoff] with h a1 a2
      rw [← a2.1, relClosureH_eq a1.1 a1.2]
      rfl
    set c : ℂ := Complex.exp (Complex.I * (regular hWin m φ : ℂ)) with hc
    have e1 : (fun h : HField => cis (h φ)) = c • fun h : HField => Complex.exp (Complex.I * (ctr m h φ : ℂ)) := by
      funext h
      rw [Pi.smul_apply, smul_eq_mul, hc, cis_eq, ← Complex.exp_add, ctr_apply]
      congr 1; push_cast; ring
    have h4 : P[fun h : HField => cis (h φ) | (germSigma A (ctr m) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))] =ᵐ[P]
        fun h => charGaussian (M h φ) (greenCov (H \ (S₁ (F₁ h) ∪ S₂ (F₂ h))) φ φ) := by
      rw [e1]
      refine (condExp_smul c _ (germSigma A (ctr m) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))).trans ?_
      filter_upwards [h1, h2, h3, hcov] with h a1 a2 a3 a4
      rw [Pi.smul_apply, smul_eq_mul, ← a2, a1, ← a3, a4, charGaussian, hc, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1
      show _ = Complex.I * ((g h φ + regular hWin m φ : ℝ) : ℂ) - _
      push_cast; ring
    -- the record is read from the germ and the two records
    let Z : HField → (Y₁ × Y₂) × HField := fun h => ((k₁.meas.mk F₁ h, k₂.meas.mk F₂ h), M h)
    have hZe : ∀ᵐ h ∂P, ((F₁ h, F₂ h), M h) = Z h := by
      filter_upwards [k₁.meas.ae_eq_mk, k₂.meas.ae_eq_mk] with h a1 a2
      show _ = ((k₁.meas.mk F₁ h, k₂.meas.mk F₂ h), M h)
      rw [← a1, ← a2]
    have hZm : Measurable[(germSigma A (ctr m) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))] Z := by
      have b1 : Measurable[(germSigma A (ctr m) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))] (k₁.meas.mk F₁) := (N30_2Ker.measurable_mk_readSigma k₁.meas).mono (le_sup_left.trans le_sup_right) le_rfl
      have b2 : Measurable[(germSigma A (ctr m) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))] (k₂.meas.mk F₂) := (N30_2Ker.measurable_mk_readSigma k₂.meas).mono (le_sup_right.trans le_sup_right) le_rfl
      have b3 : Measurable[(germSigma A (ctr m) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))] M := by
        have := @N27_3K1.measurable_sub_fld2 HField (germSigma A (ctr m) ⊔ (readSigma P F₁ ⊔ readSigma P F₂)) hWin g (fun _ => -regular hWin m) (hg.1.mono le_sup_left le_rfl)
          (@measurable_const _ _ _ (germSigma A (ctr m) ⊔ (readSigma P F₁ ⊔ readSigma P F₂)) _)
        convert this using 2
        simp [M]
      exact (b1.prodMk b2).prodMk b3
    have hFG : readSigma P (fun h => ((F₁ h, F₂ h), M h)) ≤ (germSigma A (ctr m) ⊔ (readSigma P F₁ ⊔ readSigma P F₂)) := by
      intro B hB
      obtain ⟨hBm, _, ⟨C, hC, rfl⟩, hBC⟩ := N42_1Fin.mem_readSigma.1 hB
      have b1 : MeasurableSet[(germSigma A (ctr m) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))] (Z ⁻¹' C) := hZm hC
      have hnull : ∀ N : Set HField, MeasurableSet N → P N = 0 → MeasurableSet[(germSigma A (ctr m) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))] N := fun N h1 h2 =>
        (le_sup_left.trans le_sup_right : readSigma P F₁ ≤ (germSigma A (ctr m) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))) _ (N42_1Fin.readSigma_null N h1 h2)
      have he : ∀ᵐ h ∂P, h ∈ B ↔ h ∈ Z ⁻¹' C := by
        filter_upwards [hBC, hZe] with h a1 a2
        rw [a1, mem_preimage, mem_preimage, a2]
      have n1 : MeasurableSet[(germSigma A (ctr m) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))] (Z ⁻¹' C \ B) := hnull _ ((hGle _ b1).diff hBm)
        (measure_eq_zero_iff_ae_notMem.2 (he.mono fun h hh h' => h'.2 (hh.2 h'.1)))
      have n2 : MeasurableSet[(germSigma A (ctr m) ⊔ (readSigma P F₁ ⊔ readSigma P F₂))] (B \ Z ⁻¹' C) := hnull _ (hBm.diff (hGle _ b1))
        (measure_eq_zero_iff_ae_notMem.2 (he.mono fun h hh h' => h'.2 (hh.1 h'.1)))
      have e : B = (Z ⁻¹' C \ (Z ⁻¹' C \ B)) ∪ (B \ Z ⁻¹' C) := by
        ext h; simp only [mem_union, Set.mem_sdiff]; tauto
      rw [e]
      exact (b1.diff n1).union n2
    have hΨ : Measurable fun y : (Y₁ × Y₂) × HField =>
        charGaussian (y.2 φ) (greenCov (points (wdw (S₁ y.1.1 ∪ S₂ y.1.2))) φ φ) := by
      have c1 : Measurable fun y : (Y₁ × Y₂) × HField => greenCov (points (wdw (S₁ y.1.1 ∪ S₂ y.1.2))) φ φ :=
        (N25_4Fin.measurable_gc φ).comp (measurable_wdw (S := fun y : (Y₁ × Y₂) × HField => S₁ y.1.1 ∪ S₂ y.1.2) hsets)
      have c2 : Measurable fun y : (Y₁ × Y₂) × HField => y.2 φ := (N30_2Ker.measurable_eval_fld φ).comp measurable_snd
      unfold charGaussian
      fun_prop
    have hR : AEStronglyMeasurable[readSigma P (fun h => ((F₁ h, F₂ h), M h))]
        (fun h => charGaussian (M h φ) (greenCov (H \ (S₁ (F₁ h) ∪ S₂ (F₂ h))) φ φ)) P := by
      refine ⟨_, (hΨ.comp (N30_2Ker.measurable_mk_readSigma hFm)).stronglyMeasurable, ?_⟩
      filter_upwards [hFm.ae_eq_mk, hoff] with h a1 a2
      rw [Function.comp_apply, ← a1]
      show _ = charGaussian (M h φ) (greenCov (points (wdw (S₁ (F₁ h) ∪ S₂ (F₂ h)))) φ φ)
      rw [points_wdw a2.2]
    have hint : Integrable (fun h => charGaussian (M h φ) (greenCov (H \ (S₁ (F₁ h) ∪ S₂ (F₂ h))) φ φ)) P :=
      (integrable_congr h4).1 integrable_condExp
    refine (condExp_condExp_of_le hFG hGle).symm.trans ((condExp_congr_ae h4).trans ?_)
    exact condExp_of_aestronglyMeasurable' (hFG.trans hGle) hR hint
  · filter_upwards [hg.2.1, hoff] with h h1 h2
    have h3 : HarmonicDist (g h) (H \ A h) := h1
    rw [h2.1] at h3
    exact harmonicDist_add hm sdiff_subset h3

end IGBlueprint.Lib.N43_5Fin
