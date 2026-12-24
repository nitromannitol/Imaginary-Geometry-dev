import IGBlueprint.Lib.N78_MsePts
import IGBlueprint.Lib.N78_McoIdt
import IGBlueprint.Lib.N78_MseRec

/-!
# Node 78.1, the Markov step: `JoinReadStep` from two copies

`known_of_copies`: a function of the field which has the same value for two copies with the same record is known from the record.
`joinRead_of_copy`: `JoinReadStep` from `CopyStep`. Off the sets the two means agree by `CopyStep`, on the thin sets by `MeanOff.identity`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mco
open IGBlueprint.Lib.N43_5Fin (Kern)

/-- **What two copies with the same record share is known from the record.** -/
theorem known_of_copies {P : Measure HField} [IsProbabilityMeasure P] {Y : Type} [MeasurableSpace Y] {R : HField → Y} (hR : Measurable R)
    {M : HField → HField} (hM : Measurable M)
    (hc : ∀ (Q : Measure (HField × HField)) [IsProbabilityMeasure Q], Q.map Prod.fst = P → Q.map Prod.snd = P →
      (∀ B : Set HField, MeasurableSet[readSigma P R] B → ∀ᵐ x ∂Q, x.1 ∈ B ↔ x.2 ∈ B) → ∀ᵐ x ∂Q, M x.1 = M x.2) :
    ∀ B : Set HField, MeasurableSet B → Known P (readSigma P R) (M ⁻¹' B) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  set κ := condDistrib (id : HField → HField) R P with hκ
  set Q : Measure (HField × HField) := P ⊗ₘ (κ.comap R hR) with hQ
  have hjoint : (P.map R) ⊗ₘ κ = P.map fun h => (R h, h) :=
    compProd_map_condDistrib (X := R) (Y := id) (μ := P) hR.aemeasurable measurable_id.aemeasurable
  have hprod : Q.map (Prod.map R id) = P.map fun h => (R h, h) := by
    rw [← hjoint]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf (hR.prodMap measurable_id), Measure.lintegral_compProd hf, lintegral_map hf.lintegral_kernel_prod_right' hR]
    exact Measure.lintegral_compProd (hf.comp (hR.prodMap measurable_id))
  have h1 : Q.map Prod.fst = P := Measure.fst_compProd _ _
  have h2 : Q.map Prod.snd = P := by
    have e : (Prod.snd : HField × HField → HField) = Prod.snd ∘ Prod.map R id := rfl
    rw [e, ← Measure.map_map measurable_snd (hR.prodMap measurable_id), hprod]
    exact (Measure.map_map measurable_snd (hR.prodMk measurable_id)).trans Measure.map_id
  have h3 : ∀ C : Set Y, MeasurableSet C → ∀ᵐ x ∂Q, R x.1 ∈ C ↔ R x.2 ∈ C := by
    intro C hC
    have hms : MeasurableSet {p : Y × HField | p.1 ∈ C ↔ R p.2 ∈ C} := by
      have a : MeasurableSet {p : Y × HField | p.1 ∈ C} := measurable_fst hC
      have b : MeasurableSet {p : Y × HField | R p.2 ∈ C} := (hR.comp measurable_snd) hC
      exact a.iff b
    have h4 : ∀ᵐ p ∂Q.map (Prod.map R id), p.1 ∈ C ↔ R p.2 ∈ C := by
      rw [hprod]
      exact (ae_map_iff (hR.prodMk measurable_id).aemeasurable hms).2 (.of_forall fun _ => Iff.rfl)
    exact ae_of_ae_map (hR.prodMap measurable_id).aemeasurable h4
  have key := hc Q h1 h2 fun B hB => by
    obtain ⟨-, A, ⟨C, hC, rfl⟩, hA⟩ := N42_1Fin.mem_readSigma.1 hB
    have a1 : ∀ᵐ x ∂Q, x.1 ∈ B ↔ x.1 ∈ R ⁻¹' C := ae_of_ae_map measurable_fst.aemeasurable (by rw [h1]; exact hA)
    have a2 : ∀ᵐ x ∂Q, x.2 ∈ B ↔ x.2 ∈ R ⁻¹' C := ae_of_ae_map measurable_snd.aemeasurable (by rw [h2]; exact hA)
    filter_upwards [a1, a2, h3 C hC] with x b1 b2 b3
    exact b1.trans (b3.trans b2.symm)
  intro B hB
  have hBm : MeasurableSet (M ⁻¹' B) := hM hB
  have hAm : MeasurableSet {y | κ y (M ⁻¹' B) = 1} := (κ.measurable_coe hBm) (measurableSet_singleton 1)
  refine ⟨R ⁻¹' {y | κ y (M ⁻¹' B) = 1}, N42_1Fin.mem_readSigma.2 ⟨hR hAm, _, ⟨_, hAm, rfl⟩, .of_forall fun _ => Iff.rfl⟩, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd key] with h hh
  have hh' : ∀ᵐ x ∂κ (R h), M h = M x := hh
  show h ∈ M ⁻¹' B ↔ κ (R h) (M ⁻¹' B) = 1
  constructor
  · intro hb
    refine (prob_compl_eq_zero_iff hBm).1 ?_
    refine measure_eq_zero_iff_ae_notMem.2 (hh'.mono fun x e hx => hx ?_)
    show M x ∈ B
    rw [← e]; exact hb
  · intro hb
    have h5 : ∀ᵐ x ∂κ (R h), x ∈ M ⁻¹' B := (prob_compl_eq_zero_iff hBm).2 hb
    obtain ⟨x, e, hx⟩ := (hh'.and h5).exists
    show M h ∈ B
    rw [e]; exact hx

theorem known_ae {P : Measure HField} {Y : Type} [MeasurableSpace Y] {F : HField → Y} {M M' : HField → HField} (h : M =ᵐ[P] M')
    (hk : ∀ B : Set HField, MeasurableSet B → Known P (readSigma P F) (M ⁻¹' B)) :
    ∀ B : Set HField, MeasurableSet B → Known P (readSigma P F) (M' ⁻¹' B) := by
  intro B hB
  obtain ⟨A, hA, e⟩ := hk B hB
  exact ⟨A, hA, by filter_upwards [e, h] with x a b; rw [mem_preimage, ← b]; exact a⟩

/-- The same kernel with another version of the mean, also in the record. -/
theorem kern_version {P : Measure HField} {Y : Type} [MeasurableSpace Y] {F : HField → Y} {S : Y → Set ℂ} {M M' : HField → HField} (h : M =ᵐ[P] M')
    (hF : AEMeasurable F P) (hM' : AEMeasurable M' P) (k : Kern P (fun h => (F h, M h)) (fun y : Y × HField => S y.1) M) :
    Kern P (fun h => (F h, M' h)) (fun y : Y × HField => S y.1) M' := by
  have k1 : Kern P (fun h => (F h, M' h)) (fun y : Y × HField => S y.1) M :=
    kern_change k (f := id) (f' := id) (hF.prodMk hM') k.sets measurable_id measurable_id (h.mono fun x e => Prod.ext rfl e.symm)
      (h.mono fun x e => Prod.ext rfl e) (.of_forall fun _ => rfl)
  exact ⟨k1.meas, k1.sets, k1.isOpen, ⟨hM', known_ae h k1.green.2.1, fun φ => (k1.green.2.2 φ).trans (h.mono fun x e => by
    show charGaussian (M x φ) _ = charGaussian (M' x φ) _
    rw [e])⟩, by filter_upwards [k1.harm, h] with x a b; rw [← b]; exact a⟩

/-- An open part of the half-plane is given by the balls which it contains. -/
theorem open_known {P : Measure HField} {Y : Type} [MeasurableSpace Y] {F : HField → Y} {S : Y → Set ℂ} (hF : Measurable F)
    (hS : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y | Disjoint (S y) O}) (ho : ∀ᵐ h ∂P, IsOpen (H \ S (F h)))
    {Q : Measure (HField × HField)} (h1 : Q.map Prod.fst = P) (h2 : Q.map Prod.snd = P)
    (hB : ∀ B : Set HField, MeasurableSet[readSigma P F] B → ∀ᵐ x ∂Q, x.1 ∈ B ↔ x.2 ∈ B) : ∀ᵐ x ∂Q, H \ S (F x.1) = H \ S (F x.2) := by
  have a1 : ∀ᵐ x ∂Q, IsOpen (H \ S (F x.1)) := ae_of_ae_map measurable_fst.aemeasurable (by rw [h1]; exact ho)
  have a2 : ∀ᵐ x ∂Q, IsOpen (H \ S (F x.2)) := ae_of_ae_map measurable_snd.aemeasurable (by rw [h2]; exact ho)
  let 𝔅 := TopologicalSpace.countableBasis ℂ
  have a3 : ∀ᵐ x ∂Q, ∀ O ∈ 𝔅, O ⊆ H → (Disjoint (S (F x.1)) O ↔ Disjoint (S (F x.2)) O) := by
    refine (ae_ball_iff (TopologicalSpace.countable_countableBasis ℂ)).2 fun O hO => ?_
    by_cases hOH : O ⊆ H
    · have hm := hF (hS O (TopologicalSpace.isOpen_of_mem_countableBasis hO) hOH)
      exact (hB _ (N42_1Fin.mem_readSigma.2 ⟨hm, _, ⟨_, hS O (TopologicalSpace.isOpen_of_mem_countableBasis hO) hOH, rfl⟩,
        .of_forall fun _ => Iff.rfl⟩)).mono fun x a _ => a
    · exact .of_forall fun _ h => absurd h hOH
  filter_upwards [a1, a2, a3] with x b1 b2 b3
  have key : ∀ {A B : Set ℂ}, IsOpen (H \ A) → (∀ O ∈ 𝔅, O ⊆ H → Disjoint A O → Disjoint B O) → H \ A ⊆ H \ B := by
    intro A B hA h z hz
    obtain ⟨O, hO, hzO, hOA⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open hz hA
    have := h O hO (hOA.trans sdiff_subset) (disjoint_left.2 fun y hy hyO => (hOA hyO).2 hy)
    exact ⟨hz.1, fun hzB => disjoint_left.1 this hzB hzO⟩
  exact Subset.antisymm (key b1 fun O hO hOH => (b3 O hO hOH).1) (key b2 fun O hO hOH => (b3 O hO hOH).2)

/-- A map which is known from a record is the same for two copies. -/
theorem map_known {P : Measure HField} {Y : Type} [MeasurableSpace Y] {F : HField → Y} {T : HField → HField}
    (hT : ∀ B : Set HField, MeasurableSet B → Known P (readSigma P F) (T ⁻¹' B)) {Q : Measure (HField × HField)} (h1 : Q.map Prod.fst = P)
    (h2 : Q.map Prod.snd = P) (hB : ∀ B : Set HField, MeasurableSet[readSigma P F] B → ∀ᵐ x ∂Q, x.1 ∈ B ↔ x.2 ∈ B) : ∀ᵐ x ∂Q, T x.1 = T x.2 := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨b, hb, hsep⟩ := MeasurableSpace.CountablySeparated.countably_separated (α := HField)
  have h3 : ∀ᵐ x ∂Q, ∀ s ∈ b, T x.1 ∈ s ↔ T x.2 ∈ s := by
    refine (ae_ball_iff hb).2 fun s hs => ?_
    obtain ⟨A, hA, e⟩ := hT s (hsep.1 s hs)
    have a1 : ∀ᵐ x ∂Q, x.1 ∈ T ⁻¹' s ↔ x.1 ∈ A := ae_of_ae_map measurable_fst.aemeasurable (by rw [h1]; exact e)
    have a2 : ∀ᵐ x ∂Q, x.2 ∈ T ⁻¹' s ↔ x.2 ∈ A := ae_of_ae_map measurable_snd.aemeasurable (by rw [h2]; exact e)
    filter_upwards [a1, a2, hB A hA] with x b1 b2 b3
    exact b1.trans (b3.trans b2.symm)
  filter_upwards [h3] with x hx
  exact hsep.2 _ (mem_univ _) _ (mem_univ _) hx

/-- A thin set has no area in the half-plane. -/
theorem thin_null {A : Set ℂ} (hA : ThinIn A) : volume (A ∩ H) = 0 := by
  let K : ℕ → Set ℂ := fun j => closedBall 0 j ∩ {z | 1 / ((j : ℝ) + 1) ≤ z.im}
  have hK : ∀ j, IsCompact (K j) := fun j =>
    (isCompact_closedBall (0 : ℂ) j).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKH : ∀ j, K j ⊆ points hWin := fun j z hz => show 0 < z.im from lt_of_lt_of_le (by positivity) hz.2
  have hcov : A ∩ H ⊆ ⋃ j, A ∩ K j := by
    rintro z ⟨hzA, hz⟩
    have hpos : 0 < z.im := hz
    obtain ⟨n, hn⟩ := exists_nat_ge (max ‖z‖ (1 / z.im))
    refine mem_iUnion.2 ⟨n, hzA, mem_closedBall_zero_iff.2 ((le_max_left _ _).trans hn), ?_⟩
    exact (one_div_le hpos (by positivity)).1 (((le_max_right _ _).trans hn).trans (by linarith))
  refine measure_mono_null hcov (measure_iUnion_null fun j => ?_)
  obtain ⟨α, C, hα, hC⟩ := hA (K j) (hK j) (hKH j)
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C * (1 / ((n : ℝ) + 1)) ^ α)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ α) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const (p := α) (Or.inr hα.le)
      rwa [Real.zero_rpow hα.ne'] at this
    simpa using ENNReal.tendsto_ofReal (h1.const_mul C)
  refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) bot_le
  refine (measure_mono fun z hz => ?_).trans (hC _ ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩)
  exact ⟨hz.2, z, hz.1, by rw [dist_self]; positivity⟩

/-- **The mean of a record with a thin set, as a function**, for all tests. -/
theorem kern_identity {q : ℝ} {w : Word} {Y : Type} [MeasurableSpace Y] {F : HField → Y} {S : Y → Set ℂ} {M : HField → HField} (hF : Measurable F)
    (hM : Measurable M) (k : Kern (w.field q) F S M) (ht : ∀ᵐ h ∂w.field q, ThinIn (S (F h))) {v : HField × ℂ → ℝ} (hv : Measurable v)
    (hve : ∀ (T : HField) (A : Set ℂ), IsOpen A → A ⊆ points hWin → HarmonicDist T A →
      Harmonic A (fun z => v (T, z)) ∧ Represents T A (fun z => v (T, z))) (φ : HTest) :
    ∀ᵐ h ∂w.field q, M h φ = ∫ z, v (M h, z) * φ z := by
  classical
  have hgff := gff_word q w
  have hP : IsProbabilityMeasure (w.field q) := hgff.1
  set N₀ := toMeasurable (w.field q) {h | ¬ IsOpen (H \ S (F h))} with hN₀
  have hN₀m : MeasurableSet N₀ := measurableSet_toMeasurable _ _
  have hN₀0 : ∀ᵐ h ∂w.field q, h ∉ N₀ := measure_eq_zero_iff_ae_notMem.1 ((measure_toMeasurable _).trans (ae_iff.1 k.isOpen))
  have hopen : ∀ h, h ∉ N₀ → IsOpen (H \ S (F h)) := fun h hh => by
    by_contra hc
    exact hh (subset_toMeasurable _ _ hc)
  let S' : HField → Set ℂ := fun h => if h ∈ N₀ then ∅ else S (F h) ∩ H
  have hd : ∀ h, h ∉ N₀ → H \ S' h = H \ S (F h) := fun h hh => by
    show H \ (if h ∈ N₀ then ∅ else S (F h) ∩ H) = _
    rw [ite_eq_right hh, inter_comm, sdiff_self_inter]
  have hval : ∀ᵐ h ∂w.field q, Harmonic (H \ S' h) (fun z => v (M h, z)) ∧ Represents (M h) (H \ S' h) fun z => v (M h, z) := by
    filter_upwards [k.harm, hN₀0] with h h1 h2
    rw [hd h h2]
    exact hve _ _ (hopen h h2) sdiff_subset h1
  have mo : MeanOff (w.field q) q w S' M fun h z => v (M h, z) := by
    refine ⟨hP, fun c r => ?_, fun h => ?_, hM, hv.comp ((hM.comp measurable_fst).prodMk measurable_snd), hval.mono fun _ h => h.1,
      hval.mono fun _ h => h.2, fun ψ hψ => ?_, ?_⟩
    · have h1 : MeasurableSet {h | Disjoint (S (F h)) (ball c r ∩ H)} := hF (k.sets _ (isOpen_ball.inter QuantumZipper.isOpen_H) inter_subset_right)
      have e : {h | Disjoint (S' h) (ball c r)} = N₀ ∪ {h | Disjoint (S (F h)) (ball c r ∩ H)} := by
        ext h
        by_cases hh : h ∈ N₀
        · simp [S', hh]
        · simp only [S', hh, mem_ofPred_eq, mem_union, false_or, ite_false]
          rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, inter_assoc, inter_comm H]
      rw [e]
      exact hN₀m.union h1
    · by_cases hh : h ∈ N₀
      · show IsOpen (H \ (if h ∈ N₀ then ∅ else S (F h) ∩ H))
        rw [ite_eq_left hh, sdiff_empty]
        exact QuantumZipper.isOpen_H
      · exact (hd h hh).symm ▸ hopen h hh
    · have h1 : (fun h => M h ψ) =ᵐ[w.field q] (w.field q)[fun h : HField => h ψ | readSigma (w.field q) F] := (k.condExp_apply hgff ψ).symm
      have h2 : eLpNorm (fun h => M h ψ) 2 (w.field q) ≤ eLpNorm (fun h : HField => h ψ) 2 (w.field q) :=
        (eLpNorm_congr_ae h1).trans_le (eLpNorm_condExp_le_eLpNorm _ (by norm_num))
      have h3 := eLpNorm_nnreal_pow_eq_lintegral (f := fun h => M h ψ) (μ := w.field q) (p := 2) (by norm_num)
      have h4 := eLpNorm_nnreal_pow_eq_lintegral (f := fun h : HField => h ψ) (μ := w.field q) (p := 2) (by norm_num)
      simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_ofNat] at h3 h4
      rw [← h3, ofReal_integral_eq_lintegral_ofReal hψ.integrable_sq (Eventually.of_forall fun T => sq_nonneg _)]
      refine (pow_le_pow_left' h2 2).trans (le_of_eq (h4.trans (lintegral_congr fun p => ?_)))
      rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.enorm_eq_ofReal_abs]
    · filter_upwards [ht, hN₀0] with h h1 h2
      show ThinIn (if h ∈ N₀ then ∅ else S (F h) ∩ H)
      rw [ite_eq_right h2]
      exact ThinIn.mono inter_subset_left h1
  exact mo.identity φ

/-- **`JoinReadStep` from two copies.** -/
theorem joinRead_of_copy (hC : CopyStep) : JoinReadStep := by
  intro q w Y₁ Y₂ _ _ F₁ F₂ S₁ S₂ T₁ T₂ M hq m₁ m₂ k₁ k₂ hr k
  have hP : IsProbabilityMeasure (w.field q) := (gff_word q w).1
  have hMa := k.green.1
  have hMe : M =ᵐ[w.field q] hMa.mk M := hMa.ae_eq_mk
  have hMm : Measurable (hMa.mk M) := hMa.measurable_mk
  set M' := hMa.mk M with hM'
  have hR : Measurable fun h => (F₁ h, F₂ h) := m₁.prodMk m₂
  have k' := kern_version (F := fun h => (F₁ h, F₂ h)) (S := fun y : Y₁ × Y₂ => S₁ y.1 ∪ S₂ y.2) hMe hR.aemeasurable hMm.aemeasurable k
  refine known_ae hMe.symm (known_of_copies hR hMm ?_)
  intro Q _ h1 h2 hB
  have hB1 : ∀ B : Set HField, MeasurableSet[readSigma (w.field q) F₁] B → ∀ᵐ x ∂Q, x.1 ∈ B ↔ x.2 ∈ B := fun B h =>
    hB B (N26_1Fin.readSigma_mono measurable_fst (.of_forall fun _ => rfl) B h)
  have hB2 : ∀ B : Set HField, MeasurableSet[readSigma (w.field q) F₂] B → ∀ᵐ x ∂Q, x.1 ∈ B ↔ x.2 ∈ B := fun B h =>
    hB B (N26_1Fin.readSigma_mono measurable_snd (.of_forall fun _ => rfl) B h)
  have s1 := open_known m₁ k₁.sets k₁.isOpen h1 h2 hB1
  have s2 := open_known m₂ k₂.sets k₂.isOpen h1 h2 hB2
  have hoff := hC q w F₁ F₂ S₁ S₂ T₁ T₂ M' hq m₁ m₂ hMm k₁ k₂ (hr.mono fun h a => ⟨a.1.2, a.2.2⟩) k' Q h1 h2 (by
    filter_upwards [s1, s2, map_known k₁.green.2.1 h1 h2 hB1, map_known k₂.green.2.1 h1 h2 hB2] with x a b c d
    exact ⟨a, b, c, d⟩)
  obtain ⟨v, hv, hve⟩ := N78_Kmn.exists_value
  refine N30_2AmbientMean.ae_eq_of_tests fun φ => ?_
  have hthin : ∀ᵐ h ∂w.field q, ThinIn (S₁ (F₁ h) ∪ S₂ (F₂ h)) := hr.mono fun h a => a.1.1.union a.2.1
  have hid := kern_identity (hR.prodMk hMm) hMm k' hthin hv hve φ
  have pull1 : ∀ {p : HField → Prop}, (∀ᵐ h ∂w.field q, p h) → ∀ᵐ x ∂Q, p x.1 := fun hp =>
    ae_of_ae_map measurable_fst.aemeasurable (by rw [h1]; exact hp)
  have pull2 : ∀ {p : HField → Prop}, (∀ᵐ h ∂w.field q, p h) → ∀ᵐ x ∂Q, p x.2 := fun hp =>
    ae_of_ae_map measurable_snd.aemeasurable (by rw [h2]; exact hp)
  filter_upwards [hoff, pull1 hid, pull2 hid, pull1 k'.harm, pull2 k'.harm, pull1 k'.isOpen, s1, s2, pull1 hthin] with x a b c d e f g g' t
  have hA : H \ (S₁ (F₁ x.2) ∪ S₂ (F₂ x.2)) = H \ (S₁ (F₁ x.1) ∪ S₂ (F₂ x.1)) := by
    rw [← sdiff_inter_sdiff, ← sdiff_inter_sdiff, g, g']
  have e' : HarmonicDist (M' x.2) (H \ (S₁ (F₁ x.1) ∪ S₂ (F₂ x.1))) := hA ▸ e
  obtain ⟨p1, p2⟩ := hve _ _ f sdiff_subset d
  obtain ⟨r1, r2⟩ := hve _ _ f sdiff_subset e'
  rw [b, c]
  refine integral_congr_ae ?_
  have hnull := thin_null t
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz
  by_cases hzH : z ∈ H
  · have hzA : z ∈ H \ (S₁ (F₁ x.1) ∪ S₂ (F₂ x.1)) := ⟨hzH, fun h => hz ⟨h, hzH⟩⟩
    have u1 := N26_2.hvalue_eq f sdiff_subset p1 p2 hzA
    have u2 := N26_2.hvalue_eq f sdiff_subset r1 (T := M' x.1) (fun ψ hψ => (a ψ hψ).trans (r2 ψ hψ)) hzA
    show v (M' x.1, z) * φ z = v (M' x.2, z) * φ z
    rw [← u1, u2]
  · have h0 : φ z = 0 := by
      by_contra hne
      exact hzH (φ.tsupport_subset (subset_tsupport _ hne))
    simp only [h0, mul_zero]

end IGBlueprint.Lib.N78_Mse
