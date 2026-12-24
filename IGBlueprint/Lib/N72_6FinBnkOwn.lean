import IGBlueprint.Lib.N72_6FinJoiA
import IGBlueprint.Lib.N30_5FinMk

/-!
# Node 72.6, `BankStep`: a mean which is read from the field

A record `(Z, T)` of a free field `h` with a kernel, whose removed set is a function of `Z`, and `Z` is read from the field. The mean `T` need not be read from the field.
`ownO`: there is a mean `M` which is, and the field has the same kernel given `(Z, M)`. The removed set is local with the marks `(Z, T)`, so the field has a
kernel given its germ and the marks, with the local set mean; this mean is measurable for the germ, which is a function of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function TopologicalSpace
open scoped Classical

namespace IGBlueprint.Lib.N72_6Fin.Gra

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_5Fin
open InteractingSLE.LocalSets InteractingSLE.WholeField
open IGBlueprint.Lib.N25_1Fin (Com)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {A : Type} [MeasurableSpace A] {Z : Ω → A} {S₀ : A → Set ℂ} {T : Ω → HField}

/-- The removed set is read from the field. -/
theorem rem_known (k : KernO P h (fun ω => (Z ω, T ω)) (fun y => S₀ y.1) T) (hR : Recovers P h Z) :
    Measurable[Com (readSigma P h) P, InteractingSLE.hittingSigma] k.rem := by
  obtain ⟨hh, f, hf, hfZ⟩ := hR
  refine @measurable_generateFrom _ _ (Com (readSigma P h) P) _ _ ?_
  rintro _ ⟨U, hU, hUH, rfl⟩
  have h1 : MeasurableSet {a : A | Disjoint (S₀ a) U} := (measurable_id.prodMk measurable_const : Measurable fun a : A => (a, (0 : HField))) (k.sets U hU hUH)
  have h2 : MeasurableSet[readSigma P h] (hh.mk h ⁻¹' (f ⁻¹' {a : A | Disjoint (S₀ a) U}ᶜ)) := N30_2Ker.measurable_mk_readSigma hh (hf h1.compl)
  refine ⟨_, h2, ?_⟩
  filter_upwards [k.rem_eq, hh.ae_eq_mk, hfZ] with ω a1 a2 a3
  show (k.rem ω ∩ U).Nonempty ↔ ¬ Disjoint (S₀ (f (hh.mk h ω))) U
  rw [a1, ← a2, a3, not_disjoint_iff_nonempty_inter]
  exact ⟨fun ⟨z, hz, hzU⟩ => ⟨z, hz.2, hzU⟩, fun ⟨z, hz, hzU⟩ => ⟨z, ⟨hUH hzU, hz⟩, hzU⟩⟩

/-- **A kernel with a mean which is read from the field.** -/
theorem ownO {m : ℂ → ℝ} (hm : Mean m) (hfd : GFF P h m) (k : KernO P h (fun ω => (Z ω, T ω)) (fun y => S₀ y.1) T) (hR : Recovers P h Z) :
    ∃ M : Ω → HField, Measurable M ∧ KernO P h (fun ω => (Z ω, M ω)) (fun y => S₀ y.1) M ∧ Recovers P h M := by
  have hP : IsProbabilityMeasure P := hfd.1
  have hhm : Measurable h := hfd.2.1
  have hcm : Measurable fun ω => N43_5Fin.ctr m (h ω) := (measurable_ctr _).comp hhm
  have hle : readSigma P (fun ω => (Z ω, T ω)) ≤ mΩ := N30_2Ker.readSigma_le (P := P) _
  have hX : LQGMetric.IsZeroBoundaryGFF InteractingSLE.upperHalfPlaneOpens (fun ω => N43_5Fin.ctr m (h ω)) P :=
    ((N25_2.gff_iff (N37_3Cy.locInt_harmH hm.1)).1 hfd).2.2
  have hloc : IsHistoryAvoidanceLocal (readSigma P (fun ω => (Z ω, T ω))) k.rem (fun ω => N43_5Fin.ctr m (h ω)) P := k.local hhm hm
  have hAm : @Measurable _ _ _ InteractingSLE.hittingSigma k.rem := k.measurable_rem.mono hle le_rfl
  have hoff : ∀ᵐ ω ∂P, H \ k.rem ω = H \ S₀ (Z ω) ∧ IsOpen (H \ S₀ (Z ω)) := by
    filter_upwards [k.off_rem, k.isOpen] with ω h1 h2 using ⟨h1, h2⟩
  have hAc : ∀ᵐ ω ∂P, k.rem ω ⊆ H ∧ IsOpen (H \ k.rem ω) := hoff.mono fun ω hh => ⟨inter_subset_left, by rw [hh.1]; exact hh.2⟩
  have hls : InteractingSLE.IsLocalSet k.rem (fun ω => N43_5Fin.ctr m (h ω)) P := ((isLocalSet_tfae hX hAm hAc).out 1 4).1 hloc.isAvoidanceLocal
  obtain ⟨g, hg⟩ := InteractingSLE.LocalSets.IsLocalSet.exists_isLocalSetMean hX hAm hls
  have hgerm := germSigma_le hAm hcm
  have hgm : Measurable g := hg.1.mono hgerm le_rfl
  let M : Ω → HField := fun ω => g ω + regular hWin m
  have hMx : ∀ {ℳ : MeasurableSpace Ω}, Measurable[ℳ] g → Measurable[ℳ] M := fun {ℳ} hgℳ => by
    have := @N27_3K1.measurable_sub_fld2 Ω ℳ hWin g (fun _ => -regular hWin m) hgℳ (@measurable_const _ _ _ ℳ _)
    convert this using 2
    simp [M]
  have hMm : Measurable M := hMx hgm
  -- the mean is read from the field
  have hMr : Recovers P h M := by
    have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
    refine N30_5FinMk.recovers_known hhm.aemeasurable hMm.aemeasurable (hMx (hg.1.mono ?_ le_rfl))
    have hcr : Measurable[Com (readSigma P h) P] fun ω => N43_5Fin.ctr m (h ω) := fun B hB =>
      ⟨_, N42_1Fin.mem_readSigma.2 ⟨hcm hB, _, ⟨ctr m ⁻¹' B, measurable_ctr m hB, rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩
    exact @germSigma_le Ω (Com (readSigma P h) P) k.rem (rem_known k hR) _ hcr
  have hFm : AEMeasurable (fun ω => (Z ω, M ω)) P := k.meas.fst.prodMk hMm.aemeasurable
  refine ⟨M, hMm, ⟨hFm, k.sets, hoff.mono fun ω hh => hh.2, ⟨hMm.aemeasurable, fun B hB => ?_, fun φ => ?_⟩, ?_⟩, hMr⟩
  · refine ⟨M ⁻¹' B, N42_1Fin.mem_readSigma.2 ⟨hMm hB, _, ⟨univ ×ˢ B, MeasurableSet.univ.prod hB, rfl⟩, ?_⟩, ae_of_all _ fun _ => Iff.rfl⟩
    exact ae_of_all _ fun ω => by simp
  · -- the kernel given the germ and the record
    have hGle : (germSigma k.rem (fun ω => N43_5Fin.ctr m (h ω)) ⊔ readSigma P (fun ω => (Z ω, T ω))) ≤ mΩ := sup_le hgerm hle
    obtain ⟨Mφ, -, h1, h2⟩ := exists_condExp_germSigma_history hX hAm hle hloc hAc φ
    have h3 := InteractingSLE.WangWu.IsLocalSetMean.ae_eq_condExp_germSigma_sup hX hAm hls hle hloc hg φ
    have hcov : ∀ᵐ ω ∂P, QuantumZipper.H \ InteractingSLE.LocalSets.relClosureH (k.rem ω) = H \ S₀ (Z ω) := by
      filter_upwards [hAc, hoff] with ω a1 a2
      rw [← a2.1, relClosureH_eq a1.1 a1.2]
      rfl
    set c : ℂ := Complex.exp (Complex.I * (regular hWin m φ : ℂ)) with hc
    have e1 : (fun ω : Ω => cis (h ω φ)) = c • fun ω : Ω => Complex.exp (Complex.I * (N43_5Fin.ctr m (h ω) φ : ℂ)) := by
      funext ω
      rw [Pi.smul_apply, smul_eq_mul, hc, cis_eq, ← Complex.exp_add, ctr_apply]
      congr 1; push_cast; ring
    have h4 : P[fun ω : Ω => cis (h ω φ) | (germSigma k.rem (fun ω => N43_5Fin.ctr m (h ω)) ⊔ readSigma P (fun ω => (Z ω, T ω)))] =ᵐ[P] fun ω => charGaussian (M ω φ) (greenCov (H \ S₀ (Z ω)) φ φ) := by
      rw [e1]
      refine (condExp_smul c _ (germSigma k.rem (fun ω => N43_5Fin.ctr m (h ω)) ⊔ readSigma P (fun ω => (Z ω, T ω)))).trans ?_
      filter_upwards [h1, h2, h3, hcov] with ω a1 a2 a3 a4
      rw [Pi.smul_apply, smul_eq_mul, ← a2, a1, ← a3, a4, charGaussian, hc, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1
      show _ = Complex.I * ((g ω φ + regular hWin m φ : ℝ) : ℂ) - _
      push_cast; ring
    -- the record is read from the germ and the first record
    have hZk : Measurable[readSigma P (fun ω => (Z ω, T ω))] fun ω => (k.meas.mk _ ω).1 := measurable_fst.comp (N30_2Ker.measurable_mk_readSigma k.meas)
    let W : Ω → A × HField := fun ω => ((k.meas.mk _ ω).1, M ω)
    have hWe : ∀ᵐ ω ∂P, (Z ω, M ω) = W ω := by
      filter_upwards [k.meas.ae_eq_mk] with ω a1
      show _ = ((k.meas.mk _ ω).1, M ω)
      rw [← a1]
    have hWm : Measurable[(germSigma k.rem (fun ω => N43_5Fin.ctr m (h ω)) ⊔ readSigma P (fun ω => (Z ω, T ω)))] W :=
      (hZk.mono le_sup_right le_rfl).prodMk (hMx (hg.1.mono le_sup_left le_rfl))
    have hFG : readSigma P (fun ω => (Z ω, M ω)) ≤ (germSigma k.rem (fun ω => N43_5Fin.ctr m (h ω)) ⊔ readSigma P (fun ω => (Z ω, T ω))) := by
      intro B hB
      obtain ⟨hBm, _, ⟨C, hC, rfl⟩, hBC⟩ := N42_1Fin.mem_readSigma.1 hB
      have b1 : MeasurableSet[(germSigma k.rem (fun ω => N43_5Fin.ctr m (h ω)) ⊔ readSigma P (fun ω => (Z ω, T ω)))] (W ⁻¹' C) := hWm hC
      have hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[(germSigma k.rem (fun ω => N43_5Fin.ctr m (h ω)) ⊔ readSigma P (fun ω => (Z ω, T ω)))] N := fun N h1 h2 =>
        (le_sup_right : readSigma P (fun ω => (Z ω, T ω)) ≤ (germSigma k.rem (fun ω => N43_5Fin.ctr m (h ω)) ⊔ readSigma P (fun ω => (Z ω, T ω)))) _ (N42_1Fin.readSigma_null N h1 h2)
      have he : ∀ᵐ ω ∂P, ω ∈ B ↔ ω ∈ W ⁻¹' C := by
        filter_upwards [hBC, hWe] with ω a1 a2
        rw [a1, mem_preimage, mem_preimage, a2]
      have n1 : MeasurableSet[(germSigma k.rem (fun ω => N43_5Fin.ctr m (h ω)) ⊔ readSigma P (fun ω => (Z ω, T ω)))] (W ⁻¹' C \ B) := hnull _ ((hGle _ b1).diff hBm)
        (measure_eq_zero_iff_ae_notMem.2 (he.mono fun ω hh ω' => ω'.2 (hh.2 ω'.1)))
      have n2 : MeasurableSet[(germSigma k.rem (fun ω => N43_5Fin.ctr m (h ω)) ⊔ readSigma P (fun ω => (Z ω, T ω)))] (B \ W ⁻¹' C) := hnull _ (hBm.diff (hGle _ b1))
        (measure_eq_zero_iff_ae_notMem.2 (he.mono fun ω hh ω' => ω'.2 (hh.1 ω'.1)))
      have e : B = (W ⁻¹' C \ (W ⁻¹' C \ B)) ∪ (B \ W ⁻¹' C) := by
        ext ω; simp only [mem_union, Set.mem_sdiff]; tauto
      rw [e]
      exact (b1.diff n1).union n2
    have hΨ : Measurable fun y : A × HField => charGaussian (y.2 φ) (greenCov (points (wdw (S₀ y.1))) φ φ) := by
      have c1 : Measurable fun y : A × HField => greenCov (points (wdw (S₀ y.1))) φ φ :=
        (N25_4Fin.measurable_gc φ).comp (measurable_wdw (S := fun y : A × HField => S₀ y.1) k.sets)
      have c2 : Measurable fun y : A × HField => y.2 φ := (N30_2Ker.measurable_eval_fld φ).comp measurable_snd
      unfold charGaussian
      fun_prop
    have hR' : AEStronglyMeasurable[readSigma P (fun ω => (Z ω, M ω))] (fun ω => charGaussian (M ω φ) (greenCov (H \ S₀ (Z ω)) φ φ)) P := by
      refine ⟨_, (hΨ.comp (N30_2Ker.measurable_mk_readSigma hFm)).stronglyMeasurable, ?_⟩
      filter_upwards [hFm.ae_eq_mk, hoff] with ω a1 a2
      rw [Function.comp_apply, ← a1]
      show _ = charGaussian (M ω φ) (greenCov (points (wdw (S₀ (Z ω)))) φ φ)
      rw [points_wdw a2.2]
    have hint : Integrable (fun ω => charGaussian (M ω φ) (greenCov (H \ S₀ (Z ω)) φ φ)) P := (integrable_congr h4).1 integrable_condExp
    refine (condExp_condExp_of_le hFG hGle).symm.trans ((condExp_congr_ae h4).trans ?_)
    exact condExp_of_aestronglyMeasurable' (hFG.trans hGle) hR' hint
  · filter_upwards [hg.2.1, hoff] with ω h1 h2
    have h3 : HarmonicDist (g ω) (H \ k.rem ω) := h1
    rw [h2.1] at h3
    exact harmonicDist_add hm sdiff_subset h3

end IGBlueprint.Lib.N72_6Fin.Gra
