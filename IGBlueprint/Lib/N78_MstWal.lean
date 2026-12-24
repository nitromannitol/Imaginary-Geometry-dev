import IGBlueprint.Lib.N78_MctPts
import IGBlueprint.Lib.N78_McoLoc
import IGBlueprint.Lib.N78_MstSng
import IGBlueprint.Lib.N27_4SingleSlitSplit
import IGBlueprint.Lib.N29_8PlaneGreen
import IGBlueprint.Lib.N30_4FinMix
import IGBlueprint.Lib.N43_5FinOddP
import IGBlueprint.Lib.N37_4FinHtsGro

/-!
# Node 78.1, the Markov step: the harmonic part of a local record on the wall, tools

* `meas_disj`, `cov_meas`: what is read of a random closed set (`SetRec`) is measurable.
* `green_of_int`: `GreenGiven` for a record from its set integrals.
* `loc_int`: a local record has a measurable mean `N (L h)` and the set integrals of its characters.
* `big_kern`: the record is enlarged on an event `E` (there the whole field is shown and nothing is left open) and the field is centred.
  Off `E` nothing changes. This removes the event on which the harmonic part is not the density of a distribution.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Mst

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mct

variable {K : Type} [MeasurableSpace K] {S : K → Set Sph}

/-! ### The set -/

theorem isOpen_off (hS : SetRec S) (k : K) : IsOpen (H \ pt ⁻¹' S k) :=
  QuantumZipper.isOpen_H.sdiff ((hS.1 k).preimage OnePoint.continuous_coe)

theorem meas_disj (hS : SetRec S) {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {k | Disjoint (pt ⁻¹' S k) O} := by
  obtain ⟨F, hF, -, hU, -⟩ := hO.exists_iUnion_isClosed
  have e : {k | Disjoint (pt ⁻¹' S k) O} = ⋂ i : ℕ, ⋂ j : ℕ, {k | (S k ∩ pt '' (F i ∩ Metric.closedBall 0 j)).Nonempty}ᶜ := by
    ext k
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · rintro h i j ⟨_, hx, z, hz, rfl⟩
      exact Set.disjoint_left.1 h hx (hU ▸ mem_iUnion.2 ⟨i, hz.1⟩)
    · refine fun h => Set.disjoint_left.2 fun z hz hzO => ?_
      rw [← hU] at hzO
      obtain ⟨i, hi⟩ := mem_iUnion.1 hzO
      obtain ⟨j, hj⟩ := exists_nat_ge ‖z‖
      exact h i j ⟨pt z, hz, z, ⟨hi, by rwa [mem_closedBall_zero_iff]⟩, rfl⟩
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => (hS.2 _ ?_).compl
  exact ((((isCompact_closedBall (0 : ℂ) j).inter_left (hF i))).image OnePoint.continuous_coe).isClosed

theorem cov_meas (hS : SetRec S) (φ : HTest) : Measurable fun k => greenCov (H \ pt ⁻¹' S k) φ φ := by
  have h1 := (N27_4.measurable_greenCov_inter_H φ).comp
    (N43_5Fin.measurable_wdw (S := fun k => pt ⁻¹' S k) fun O hO _ => meas_disj hS hO)
  have e : (fun k => greenCov (H \ pt ⁻¹' S k) φ φ) =
      (fun W : Window => greenCov (IGBlueprint.H ∩ points W) φ φ) ∘ fun k => N43_5Fin.wdw (pt ⁻¹' S k) := funext fun k => by
    show _ = greenCov (IGBlueprint.H ∩ points (N43_5Fin.wdw (pt ⁻¹' S k))) φ φ
    rw [N43_5Fin.points_wdw (isOpen_off hS k), inter_eq_self_of_subset_right sdiff_subset]
  rw [e]
  exact h1

theorem cov_nonneg {A : Set ℂ} (hA : IsOpen A) (hAH : A ⊆ H) (φ : HTest) : 0 ≤ greenCov A φ φ :=
  N26_1Fin.greenCov_nonneg (U := hWin) (A := ⟨A, hA⟩) N37_3.hWin_adm hAH φ

/-! ### Kernels and set integrals -/

/-- The character of the kernel of a record. -/
def chr {Y : Type} (N : Y → HField) (A : Y → Set ℂ) (φ : HTest) (y : Y) : ℂ := charGaussian (N y φ) (greenCov (A y) φ φ)

theorem chr_meas {Y : Type} [MeasurableSpace Y] {N : Y → HField} (hN : Measurable N) {A : Y → Set ℂ}
    (hA : ∀ φ : HTest, Measurable fun y => greenCov (A y) φ φ) (φ : HTest) : Measurable (chr N A φ) :=
  N30_4Fin.measurable_charGaussian ((LQGMetric.measurable_distOn_apply φ).comp hN) (hA φ)

theorem cis_int {P : Measure HField} [IsProbabilityMeasure P] (φ : HTest) : Integrable (fun h : HField => cis (h φ)) P :=
  N42_1Fin.integrable_cis (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable

theorem chr_int {P : Measure HField} [IsProbabilityMeasure P] {Y : Type} [MeasurableSpace Y] {F : HField → Y} (hF : Measurable F)
    {N : Y → HField} (hN : Measurable N) {A : Y → Set ℂ} (hA : ∀ φ : HTest, Measurable fun y => greenCov (A y) φ φ)
    (h0 : ∀ y, ∀ φ : HTest, 0 ≤ greenCov (A y) φ φ) (φ : HTest) : Integrable (fun h => chr N A φ (F h)) P :=
  Integrable.of_bound ((chr_meas hN hA φ).comp hF).aestronglyMeasurable 1 (.of_forall fun h => N4_1Kernel.norm_charGaussian_le (h0 _ φ))

/-- A kernel from its set integrals. -/
theorem green_of_int {P : Measure HField} [IsProbabilityMeasure P] {Y : Type} [MeasurableSpace Y] {F : HField → Y} (hF : Measurable F)
    {N : Y → HField} (hN : Measurable N) {A : Y → Set ℂ} (hA : ∀ φ : HTest, Measurable fun y => greenCov (A y) φ φ)
    (h0 : ∀ y, ∀ φ : HTest, 0 ≤ greenCov (A y) φ φ)
    (hI : ∀ (φ : HTest) (C : Set Y), MeasurableSet C → ∫ h in F ⁻¹' C, cis (h φ) ∂P = ∫ h in F ⁻¹' C, chr N A φ (F h) ∂P)
    {M : HField → HField} (hM : M =ᵐ[P] fun h => N (F h)) :
    GreenGiven P (MeasurableSpace.comap F inferInstance) id M (fun h => A (F h)) := by
  refine ⟨(hN.comp hF).aemeasurable.congr hM.symm, fun B hB => ⟨_, ⟨_, hN hB, rfl⟩, ?_⟩, fun φ => ?_⟩
  · filter_upwards [hM] with h a
    show M h ∈ B ↔ N (F h) ∈ B
    rw [a]
  · have h1 : (fun h => chr N A φ (F h)) =ᵐ[P] P[fun h : HField => cis (h φ) | MeasurableSpace.comap F inferInstance] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hF.comap_le (cis_int φ) (fun _ _ _ => (chr_int hF hN hA h0 φ).integrableOn) ?_ ?_
      · rintro _ ⟨C, hC, rfl⟩ -
        exact (hI φ C hC).symm
      · exact ((chr_meas hN hA φ).comp (comap_measurable F)).stronglyMeasurable.aestronglyMeasurable
    refine h1.symm.trans ?_
    filter_upwards [hM] with h a
    show charGaussian _ _ = charGaussian _ _
    rw [a]

/-- **A local record**: its mean is a measurable function of the record, and the set integrals of the characters. -/
theorem loc_int {Q : Measure HField} [IsProbabilityMeasure Q] (hS : SetRec S) {L : HField → K} (hL : Measurable L) {g : K → ℂ → ℝ}
    (hg : LocalLines Q id L (fun k => pt ⁻¹' S k) g) :
    ∃ N : K → HField, Measurable N ∧ (∀ᵐ h ∂Q, regular hWin (g (L h)) = N (L h)) ∧
      ∀ (φ : HTest) (C : Set K), MeasurableSet C →
        ∫ h in L ⁻¹' C, cis (h φ) ∂Q = ∫ h in L ⁻¹' C, chr N (fun k => H \ pt ⁻¹' S k) φ (L h) ∂Q := by
  obtain ⟨-, L', hL', he, hGm, hGk, hGc⟩ := hg
  obtain ⟨N, hN, hNe⟩ := N78_Mco.exists_factor (P := Q) hL hGm fun B hB => by
    obtain ⟨_, ⟨C, hC, rfl⟩, h⟩ := hGk B hB
    refine ⟨L ⁻¹' C, N42_1Fin.observed_le_readSigma hL _ ⟨C, hC, rfl⟩, ?_⟩
    filter_upwards [h, he] with x a b
    refine a.trans ?_
    show L' x ∈ C ↔ L x ∈ C
    rw [b]
  refine ⟨N, hN, by filter_upwards [hNe, he] with x a b; rw [← a, b], fun φ C hC => ?_⟩
  have e : (L' ⁻¹' C : Set HField) =ᵐ[Q] L ⁻¹' C := he.mono fun x a => propext (by show L' x ∈ C ↔ L x ∈ C; rw [a])
  rw [← setIntegral_congr_set e, ← setIntegral_congr_set e, ← setIntegral_condExp hL'.comap_le (cis_int φ) ⟨C, hC, rfl⟩]
  refine setIntegral_congr_ae (hL' hC) ?_
  filter_upwards [hGc φ, hNe, he] with x a b c _
  refine a.trans ?_
  show charGaussian (regular hWin (g (L' x)) φ) (greenCov (H \ pt ⁻¹' S (L' x)) φ φ) = charGaussian (N (L x) φ) (greenCov (H \ pt ⁻¹' S (L x)) φ φ)
  rw [b, c]

/-! ### The enlarged and centred record -/

/-- The enlarged record. -/
def bigF (E : Set K) (L : HField → K) (c : HField) (u : HField) : K × HField := (L (u + c), if L (u + c) ∈ E then u else 0)

/-- The set of the enlarged record. -/
def bigS (S : K → Set Sph) (E : Set K) (y : K × HField) : Set ℂ := if y.1 ∈ E then univ else pt ⁻¹' S y.1

/-- The mean of the enlarged record. -/
def bigN (N : K → HField) (E : Set K) (c : HField) (y : K × HField) : HField := if y.1 ∈ E then y.2 else N y.1 - c

theorem bigF_meas {E : Set K} (hE : MeasurableSet E) {L : HField → K} (hL : Measurable L) (c : HField) : Measurable (bigF E L c) := by
  have h1 : Measurable fun u : HField => L (u + c) := hL.comp (N25_2.measurable_add_fld c)
  exact h1.prodMk (Measurable.ite (h1 hE) measurable_id measurable_const)

theorem bigN_meas {E : Set K} (hE : MeasurableSet E) {N : K → HField} (hN : Measurable N) (c : HField) : Measurable (bigN N E c) :=
  Measurable.ite (measurable_fst hE) measurable_snd ((N25_2.measurable_sub_fld c).comp (hN.comp measurable_fst))

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem chr_shift (a b v : ℝ) : charGaussian (a + b) v = cis a * charGaussian b v := by
  unfold cis charGaussian; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem chr_zero (a : ℝ) : charGaussian a 0 = cis a := by
  unfold cis charGaussian; congr 1; push_cast; ring

theorem big_open (hS : SetRec S) (E : Set K) (y : K × HField) : IsOpen (H \ bigS S E y) := by
  unfold bigS
  split_ifs
  · rw [sdiff_univ]; exact isOpen_empty
  · exact isOpen_off hS _

/-- **The kernel of the enlarged record** of the centred field. -/
theorem big_kern (hS : SetRec S) {m : ℂ → ℝ} (hm : Harmonic H m) {L : HField → K} (hL : Measurable L) {N : K → HField} (hN : Measurable N)
    (hI : ∀ (φ : HTest) (C : Set K), MeasurableSet C →
      ∫ h in L ⁻¹' C, cis (h φ) ∂gffLaw hWin m = ∫ h in L ⁻¹' C, chr N (fun k => H \ pt ⁻¹' S k) φ (L h) ∂gffLaw hWin m)
    {E : Set K} (hE : MeasurableSet E)
    (hH : ∀ᵐ h ∂gffLaw hWin m, L h ∉ E → HarmonicDist (N (L h) - regular hWin m) (H \ pt ⁻¹' S (L h))) :
    N43_5Fin.Kern (gffLaw hWin fun _ => 0) (bigF E L (regular hWin m)) (bigS S E)
      fun u => bigN N E (regular hWin m) (bigF E L (regular hWin m) u) := by
  have hmi := N37_3Cy.locInt_harmH hm
  have hQ : IsProbabilityMeasure (gffLaw hWin m) := N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm hmi
  have hP : IsProbabilityMeasure (gffLaw hWin fun _ => 0) := N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm locallyIntegrableOn_zero
  set c := regular hWin m with hc
  set P := gffLaw hWin fun _ => 0 with hPd
  have ha := N25_2.measurable_add_fld (W := hWin) c
  have hF := bigF_meas hE hL c
  have hNm := bigN_meas hE hN c
  have hmap : gffLaw hWin m = P.map fun u => u + c := by
    have h1 := N25_2.map_eq_gffLaw_zero N37_3.hWin_adm ((N25_2.gff_iff hmi).1 (N25_2.gff_gffLaw N37_3.hWin_adm hmi)).2.2
    rw [hPd, ← h1, Measure.map_map (f := fun ω : HField => id ω - regular hWin m) ha (N25_2.measurable_sub_fld c)]
    refine Measure.map_id.symm.trans (congrArg (fun f => (gffLaw hWin m).map f) (funext fun h => ?_))
    exact (sub_add_cancel h c).symm
  have hA : ∀ φ : HTest, Measurable fun y : K × HField => greenCov (H \ bigS S E y) φ φ := fun φ => by
    have e : (fun y : K × HField => greenCov (H \ bigS S E y) φ φ) =
        fun y => if y.1 ∈ E then 0 else greenCov (H \ pt ⁻¹' S y.1) φ φ := funext fun y => by
      unfold bigS
      split_ifs
      · rw [sdiff_univ, N29_8Plane.greenCov_empty]
      · rfl
    rw [e]
    exact Measurable.ite (measurable_fst hE) measurable_const ((cov_meas hS φ).comp measurable_fst)
  have h0 : ∀ (y : K × HField) (φ : HTest), 0 ≤ greenCov (H \ bigS S E y) φ φ := fun y φ => cov_nonneg (big_open hS E y) sdiff_subset φ
  have h0' : ∀ (k : K) (φ : HTest), 0 ≤ greenCov (H \ pt ⁻¹' S k) φ φ := fun k φ => cov_nonneg (isOpen_off hS k) sdiff_subset φ
  have hgreen := green_of_int (P := P) hF hNm hA h0 (fun φ C hC => ?_) (M := fun u => bigN N E c (bigF E L c u)) .rfl
  · refine ⟨hF.aemeasurable, fun O hO _ => ?_, .of_forall fun u => big_open hS E _, ?_, ?_⟩
    · have e : {y | Disjoint (bigS S E y) O} =
          (Prod.fst ⁻¹' E ∩ {_y : K × HField | O = ∅}) ∪ (Prod.fst ⁻¹' Eᶜ ∩ Prod.fst ⁻¹' {k | Disjoint (pt ⁻¹' S k) O}) := by
        ext y
        by_cases hy : y.1 ∈ E <;> simp [bigS, hy]
      rw [e]
      exact ((measurable_fst hE).inter (MeasurableSet.const _)).union
        ((measurable_fst hE.compl).inter (measurable_fst (meas_disj hS hO)))
    · refine ⟨hgreen.1, fun B hB => ?_, fun φ => (N42_1Fin.condExp_readSigma hF (cis_int φ)).trans (hgreen.2.2 φ)⟩
      obtain ⟨D, hD, h⟩ := hgreen.2.1 B hB
      exact ⟨D, N42_1Fin.observed_le_readSigma hF _ hD, h⟩
    · rw [hmap] at hH
      filter_upwards [ae_of_ae_map ha.aemeasurable hH] with u hu
      by_cases hy : L (u + c) ∈ E
      · refine N37_4Fin.harm_empty ?_
        simp [bigS, bigF, hy]
      · simpa [bigS, bigN, bigF, hy] using hu hy
  · -- the set integrals
    set D : HField → ℂ := fun h => cis (h φ) - chr N (fun k => H \ pt ⁻¹' S k) φ (L h) with hD
    set C' : Set K := Eᶜ ∩ {k | (k, (0 : HField)) ∈ C} with hC'
    have hC'm : MeasurableSet C' := hE.compl.inter ((measurable_id.prodMk measurable_const) hC)
    have hDi : ∀ B : Set K, MeasurableSet B → ∫ h in L ⁻¹' B, D h ∂gffLaw hWin m = 0 := fun B hB => by
      rw [integral_sub (cis_int φ).integrableOn (chr_int hL hN (cov_meas hS) h0' φ).integrableOn, hI φ B hB, sub_self]
    rw [← sub_eq_zero, ← integral_sub (cis_int φ).integrableOn (chr_int hF hNm hA h0 φ).integrableOn, ← integral_indicator (hF hC)]
    have e : (bigF E L c ⁻¹' C).indicator (fun u : HField => cis (u φ) - chr (bigN N E c) (fun y => H \ bigS S E y) φ (bigF E L c u)) =
        fun u => cis (-(c φ)) * (L ⁻¹' C').indicator D (u + c) := by
      funext u
      by_cases hy : L (u + c) ∈ E
      · have h1 : u + c ∉ L ⁻¹' C' := fun h => h.1 hy
        have h2 : cis (u φ) - chr (bigN N E c) (fun y => H \ bigS S E y) φ (bigF E L c u) = 0 := by
          simp only [chr, bigN, bigS, bigF, hy, ite_true, sdiff_univ, N29_8Plane.greenCov_empty, chr_zero, sub_self]
        rw [indicator_of_notMem h1, mul_zero]
        by_cases h3 : u ∈ bigF E L c ⁻¹' C
        · rw [indicator_of_mem h3]; exact h2
        · rw [indicator_of_notMem h3]
      · have h2 : cis (u φ) - chr (bigN N E c) (fun y => H \ bigS S E y) φ (bigF E L c u) = cis (-(c φ)) * D (u + c) := by
          have a1 : cis (u φ) = cis (-(c φ)) * cis ((u + c) φ) := by
            rw [← cis_add]; congr 1; show _ = _ + (u φ + c φ); ring
          have a2 : chr (bigN N E c) (fun y => H \ bigS S E y) φ (bigF E L c u) =
              cis (-(c φ)) * chr N (fun k => H \ pt ⁻¹' S k) φ (L (u + c)) := by
            simp only [chr, bigN, bigS, bigF, hy, ite_false]
            rw [← chr_shift]; congr 1; show N _ φ - c φ = _; ring
          rw [a1, a2, hD, mul_sub]
        have h3 : u ∈ bigF E L c ⁻¹' C ↔ u + c ∈ L ⁻¹' C' := by
          simp [bigF, hC', hy]
        by_cases h4 : u + c ∈ L ⁻¹' C'
        · rw [indicator_of_mem h4, indicator_of_mem (h3.2 h4)]; exact h2
        · rw [indicator_of_notMem h4, indicator_of_notMem fun h => h4 (h3.1 h), mul_zero]
    rw [e, integral_const_mul]
    have h5 := hDi C' hC'm
    have h6 : AEStronglyMeasurable ((L ⁻¹' C').indicator D) (P.map fun u => u + c) := by
      rw [← hmap]
      exact (((cis_int φ).sub (chr_int hL hN (cov_meas hS) h0' φ)).aestronglyMeasurable).indicator (hL hC'm)
    rw [← integral_indicator (hL hC'm), hmap, integral_map ha.aemeasurable h6] at h5
    rw [h5, mul_zero]

end IGBlueprint.Lib.N78_Mst
