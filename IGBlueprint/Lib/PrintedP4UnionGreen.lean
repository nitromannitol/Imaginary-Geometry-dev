import IGBlueprint.Lib.N43_5FinJoi

/-!
# The Green law given a local set with a history

A record `R` of the field marks a removed set `S (R h)` in the half plane. If the set is local with
the record as its history, then given the record and the harmonic mean off the set, the field is that
mean plus a zero boundary GFF off the set.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_5Fin
open InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField

theorem green_of_history {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℂ → ℝ} (hm : Mean m) (h : Ω → HField)
    (hX : LQGMetric.IsZeroBoundaryGFF InteractingSLE.upperHalfPlaneOpens
      (fun ω => h ω - regular hWin m) P)
    (R : Ω → Y) (hR : AEMeasurable R P) (S : Y → Set ℂ) (A : Ω → Set ℂ) (hAsub : ∀ ω, A ω ⊆ H)
    (hsets : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y : Y | Disjoint (S y) O})
    (hAm : @Measurable _ _ _ InteractingSLE.hittingSigma A)
    (hoff : ∀ᵐ ω ∂P, H \ A ω = H \ S (R ω) ∧ IsOpen (H \ S (R ω)))
    (hloc : IsHistoryAvoidanceLocal (readSigma P R) A (fun ω => h ω - regular hWin m) P) :
    ∃ M : Ω → HField, Measurable M ∧ (∀ᵐ ω ∂P, HarmonicDist (M ω) (H \ S (R ω))) ∧
      GreenGiven P (readSigma P (fun ω => (R ω, M ω))) h M (fun ω => H \ S (R ω)) := by
  have hle := N30_2Ker.readSigma_le (P := P) R
  set h₀ : Ω → HField := fun ω => h ω - regular hWin m with hh₀
  have hh₀m : Measurable h₀ := hX.measurable
  have hAc : ∀ᵐ h ∂P, A h ⊆ H ∧ IsOpen (H \ A h) := hoff.mono fun h hh =>
    ⟨hAsub h, by rw [hh.1]; exact hh.2⟩
  have hls : InteractingSLE.IsLocalSet A h₀ P :=
    ((isLocalSet_tfae hX hAm hAc).out 1 4).1 hloc.isAvoidanceLocal
  obtain ⟨g, hg⟩ := InteractingSLE.LocalSets.IsLocalSet.exists_isLocalSetMean hX hAm hls
  have hgerm := germSigma_le hAm hh₀m
  have hgm : Measurable g := hg.1.mono hgerm le_rfl
  let M : Ω → HField := fun ω => g ω + regular hWin m
  have hMm : Measurable M := by
    have := N27_3K1.measurable_sub_fld2 (U := hWin) hgm (measurable_const (a := -regular hWin m))
    convert this using 2
    simp [M]
  have hFm : AEMeasurable (fun h => (R h, M h)) P := hR.prodMk hMm.aemeasurable
  refine ⟨M, hMm, ?_, hMm.aemeasurable, fun B hB => ?_, fun φ => ?_⟩
  · filter_upwards [hg.2.1, hoff] with h h1 h2
    have h3 : HarmonicDist (g h) (H \ A h) := h1
    rw [h2.1] at h3
    exact harmonicDist_add hm sdiff_subset h3
  · refine ⟨M ⁻¹' B, N42_1Fin.mem_readSigma.2 ⟨hMm hB, _,
      ⟨univ ×ˢ B, MeasurableSet.univ.prod hB, rfl⟩, ?_⟩, ae_of_all _ fun _ => Iff.rfl⟩
    exact ae_of_all _ fun h => by simp
  -- the kernel given the germ and the record
  have hGle : (germSigma A h₀ ⊔ readSigma P R) ≤ (inferInstance : MeasurableSpace Ω) := sup_le hgerm hle
  obtain ⟨Mφ, -, h1, h2⟩ := exists_condExp_germSigma_history hX hAm hle hloc hAc φ
  have h3 := InteractingSLE.WangWu.IsLocalSetMean.ae_eq_condExp_germSigma_sup hX hAm hls hle hloc hg φ
  have hcov : ∀ᵐ h ∂P, QuantumZipper.H \ InteractingSLE.LocalSets.relClosureH (A h) = H \ S (R h) := by
    filter_upwards [hAc, hoff] with h a1 a2
    rw [← a2.1, InteractingSLE.LocalSets.relClosureH_eq a1.1 a1.2]
    rfl
  set c : ℂ := Complex.exp (Complex.I * (regular hWin m φ : ℂ)) with hc
  have e1 : (fun ω => cis (h ω φ)) =
      c • fun ω => Complex.exp (Complex.I * (h₀ ω φ : ℂ)) := by
    funext ω
    rw [Pi.smul_apply, smul_eq_mul, hc, cis_eq, ← Complex.exp_add,
      show h₀ ω φ = h ω φ - regular hWin m φ from rfl]
    congr 1; push_cast; ring
  have h4 : P[fun ω => cis (h ω φ) | (germSigma A h₀ ⊔ readSigma P R)] =ᵐ[P]
      fun h => charGaussian (M h φ) (greenCov (H \ S (R h)) φ φ) := by
    rw [e1]
    refine (condExp_smul c _ (germSigma A h₀ ⊔ readSigma P R)).trans ?_
    filter_upwards [h1, h2, h3, hcov] with h a1 a2 a3 a4
    rw [Pi.smul_apply, smul_eq_mul, ← a2, a1, ← a3, a4, charGaussian, hc, ← mul_assoc,
      ← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    show _ = Complex.I * ((g h φ + regular hWin m φ : ℝ) : ℂ) - _
    push_cast; ring
  -- the record and the mean are read from the germ and the record
  let Z : Ω → Y × HField := fun h => (hR.mk R h, M h)
  have hZe : ∀ᵐ h ∂P, (R h, M h) = Z h := by
    filter_upwards [hR.ae_eq_mk] with h a1
    show _ = (hR.mk R h, M h)
    rw [← a1]
  have hZm : Measurable[(germSigma A h₀ ⊔ readSigma P R)] Z := by
    have b1 : Measurable[(germSigma A h₀ ⊔ readSigma P R)] (hR.mk R) := (N30_2Ker.measurable_mk_readSigma hR).mono le_sup_right le_rfl
    have b3 : Measurable[(germSigma A h₀ ⊔ readSigma P R)] M := by
      have := @N27_3K1.measurable_sub_fld2 Ω (germSigma A h₀ ⊔ readSigma P R) hWin g (fun _ => -regular hWin m)
        (hg.1.mono le_sup_left le_rfl) (@measurable_const _ _ _ (germSigma A h₀ ⊔ readSigma P R) _)
      convert this using 2
      simp [M]
    exact b1.prodMk b3
  have hFG : readSigma P (fun h => (R h, M h)) ≤ (germSigma A h₀ ⊔ readSigma P R) := by
    intro B hB
    obtain ⟨hBm, _, ⟨C, hC, rfl⟩, hBC⟩ := N42_1Fin.mem_readSigma.1 hB
    have b1 : MeasurableSet[(germSigma A h₀ ⊔ readSigma P R)] (Z ⁻¹' C) := hZm hC
    have hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[(germSigma A h₀ ⊔ readSigma P R)] N := fun N h1 h2 =>
      (le_sup_right : readSigma P R ≤ (germSigma A h₀ ⊔ readSigma P R)) _ (N42_1Fin.readSigma_null N h1 h2)
    have he : ∀ᵐ h ∂P, h ∈ B ↔ h ∈ Z ⁻¹' C := by
      filter_upwards [hBC, hZe] with h a1 a2
      rw [a1, mem_preimage, mem_preimage, a2]
    have n1 : MeasurableSet[(germSigma A h₀ ⊔ readSigma P R)] (Z ⁻¹' C \ B) := hnull _ ((hGle _ b1).diff hBm)
      (measure_eq_zero_iff_ae_notMem.2 (he.mono fun h hh h' => h'.2 (hh.2 h'.1)))
    have n2 : MeasurableSet[(germSigma A h₀ ⊔ readSigma P R)] (B \ Z ⁻¹' C) := hnull _ (hBm.diff (hGle _ b1))
      (measure_eq_zero_iff_ae_notMem.2 (he.mono fun h hh h' => h'.2 (hh.1 h'.1)))
    have e : B = (Z ⁻¹' C \ (Z ⁻¹' C \ B)) ∪ (B \ Z ⁻¹' C) := by
      ext h; simp only [mem_union, Set.mem_sdiff]; tauto
    rw [e]
    exact (b1.diff n1).union n2
  have hΨ : Measurable fun y : Y × HField =>
      charGaussian (y.2 φ) (greenCov (points (wdw (S y.1))) φ φ) := by
    have c1 : Measurable fun y : Y × HField => greenCov (points (wdw (S y.1))) φ φ :=
      (N25_4Fin.measurable_gc φ).comp (measurable_wdw (S := fun y : Y × HField => S y.1)
        fun O hO hOH => measurable_fst (hsets O hO hOH))
    have c2 : Measurable fun y : Y × HField => y.2 φ :=
      (N30_2Ker.measurable_eval_fld φ).comp measurable_snd
    unfold charGaussian
    fun_prop
  have hRm : AEStronglyMeasurable[readSigma P (fun h => (R h, M h))]
      (fun h => charGaussian (M h φ) (greenCov (H \ S (R h)) φ φ)) P := by
    refine ⟨_, (hΨ.comp (N30_2Ker.measurable_mk_readSigma hFm)).stronglyMeasurable, ?_⟩
    filter_upwards [hFm.ae_eq_mk, hoff] with h a1 a2
    rw [Function.comp_apply, ← a1]
    show _ = charGaussian (M h φ) (greenCov (points (wdw (S (R h)))) φ φ)
    rw [points_wdw a2.2]
  have hint : Integrable (fun h => charGaussian (M h φ) (greenCov (H \ S (R h)) φ φ)) P :=
    (integrable_congr h4).1 integrable_condExp
  refine (condExp_condExp_of_le hFG hGle).symm.trans ((condExp_congr_ae h4).trans ?_)
  exact condExp_of_aestronglyMeasurable' (hFG.trans hGle) hRm hint

end IGBlueprint.PrintedIV
