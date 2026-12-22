import IGBlueprint.Lib.N21_2FinRepr
import IGBlueprint.Lib.N21_2FinRestart
import IGBlueprint.Lib.N21_2FinCanon

/-! # Node 21.2: the prescription at every stopping time -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N21_3 N20_0

variable {p : Seed} [hg : Fact p.good]
variable {L : CircleWord → Measure DiskPair} (K : Kernel CircleWord DiskPair) [IsMarkovKernel K]
variable {τ : PlaneRay → ℝ} {J : Measure (PlaneRay × WPField p.r)}

/-- What a conditional mean at the time `τ` has to satisfy. -/
structure IsMean (p : Seed) (J : Measure (PlaneRay × WPField p.r)) (τ : PlaneRay → ℝ) (M : PlaneRecord → PlaneField) :
    Prop where
  meas : Measurable M
  char : ∀ φ : PlaneTest, resonant p.r φ → CE J (fun x => x.1.record p.ρ (τ x.1)) (fun x => x.2.character φ)
    fun z => charGaussian (M z φ) (greenCov (outR z) φ φ)
  repr : ∀ᵐ x ∂J, x.1.hasBanks p (τ x.1) ∧ ∃ n : ℤ,
    Represents (M (x.1.record p.ρ (τ x.1))) (x.1.outside (τ x.1)) fun z => x.1.mean p (τ x.1) z + n * p.r

/-- **The mean at a time which is bounded below.** -/
theorem exists_isMean_bounded (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    (hJ : IsGlue K p J) (hτ : RecordStop p.rayLaw PlaneRay.past τ) (n₀ : ℕ)
    (hs : ∀ᵐ e ∂p.rayLaw, -(n₀ : ℝ) ≤ τ e) : ∃ M, IsMean p J τ M := by
  obtain ⟨μ, M, hM, hμ, hc, hk⟩ := exists_level K hL hK hJ hτ n₀ hs
  refine ⟨M, hM, hc, ?_⟩
  have h1 : ∀ n : ℕ, 1 ≤ n → _ := fun n hn => ae_window K hL hK hτ (s := -((n₀ + n : ℕ) : ℝ)) (hs.mono fun e he => by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; linarith) (farWin_subset (n₀ + n)) (zero_notMem_farWin _) (hμ n)
  have h2 := ae_all_iff.2 fun n : ℕ => ae_all_iff.2 (h1 n)
  filter_upwards [hk, hJ.ae_ray K h2, hJ.ae_ray K hs, hJ.ae_ray K (ae_fine hg.out)] with x hx1 hx2 hx3 hx4
  exact ray_mean hx4.1 hx4.2.1 hx3 _ hx1 hx2

/-- Gluing conditional formulas over a countable partition which is read from the observation. -/
theorem CE.glue {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {H : Ω → X}
    (hH : AEMeasurable H P) {idx : X → ℕ} (hidx : Measurable idx) {f : Ω → ℂ} {g : X → ℂ} (hf : Integrable f P)
    (hgi : Integrable (fun x => g (H x)) P)
    (h : ∀ n, ∀ A, MeasurableSet A → (∀ x ∈ A, idx x = n) → ∫ x in H ⁻¹' A, f x ∂P = ∫ x in H ⁻¹' A, g (H x) ∂P) :
    CE P H f g := fun A hA => by
  let B : ℕ → Set X := fun n => A ∩ idx ⁻¹' {n}
  have hB : ∀ n, MeasurableSet (B n) := fun n => hA.inter (hidx (measurableSet_singleton n))
  have hU : H ⁻¹' A = ⋃ n, H ⁻¹' B n := by
    ext x
    simp only [mem_preimage, mem_iUnion, B, mem_inter_iff, mem_singleton_iff, exists_and_left, exists_eq', and_true]
  have hn : ∀ n, NullMeasurableSet (H ⁻¹' B n) P := fun n => hH.nullMeasurableSet_preimage (hB n)
  have hd : Pairwise (Function.onFun (AEDisjoint P) fun n => H ⁻¹' B n) := fun m n hmn =>
    (disjoint_left.2 fun x hx hx' => hmn (hx.2.symm.trans hx'.2)).aedisjoint
  rw [hU, integral_iUnion_ae hn hd hf.integrableOn, integral_iUnion_ae hn hd hgi.integrableOn]
  exact tsum_congr fun n => h n (B n) (hB n) fun x hx => hx.2

/-- The level of a time. -/
def lev (t : ℝ) : ℕ := ⌊-t⌋₊ + 1

theorem measurable_lev : Measurable lev :=
  (Nat.measurable_floor.comp measurable_neg).add_const 1

theorem neg_lev_lt (t : ℝ) : -(lev t : ℝ) < t := by
  unfold lev
  have := Nat.lt_floor_add_one (-t)
  push_cast
  linarith

theorem lev_max (t : ℝ) (n : ℕ) : lev (max t (-(n : ℝ))) = n ↔ lev t = n := by
  constructor
  · intro h
    have h1 := neg_lev_lt (max t (-(n : ℝ)))
    rw [h] at h1
    have h2 : max t (-(n : ℝ)) = t := max_eq_left (le_of_not_gt fun h' => by
      rw [max_eq_right h'.le] at h1; exact lt_irrefl _ h1)
    rwa [h2] at h
  · intro h
    have h1 := neg_lev_lt t
    rw [h] at h1
    rwa [max_eq_left h1.le]

theorem max_of_lev {t : ℝ} {n : ℕ} (h : lev t = n) : max t (-(n : ℝ)) = t := by
  have h1 := neg_lev_lt t
  rw [h] at h1
  exact max_eq_left h1.le

/-- The right side of the conditional formula is bounded. -/
theorem integrable_gauss [IsProbabilityMeasure J] (hJ : IsGlue K p J) (hτ : AEMeasurable τ p.rayLaw) {M : PlaneRecord → PlaneField}
    (hM : Measurable M) (φ : PlaneTest) :
    Integrable (fun x => charGaussian (M (x.1.record p.ρ (τ x.1)) φ) (greenCov (outR (x.1.record p.ρ (τ x.1))) φ φ)) J := by
  have hm : Measurable fun z : PlaneRecord => charGaussian (M z φ) (greenCov (outR z) φ φ) :=
    N21_2FinK.continuous_charGaussian.measurable.comp
      (((LQGMetric.measurable_distOn_apply φ).comp hM).prodMk (measurable_greenCov_outR φ φ))
  have hrec : AEMeasurable (fun x : PlaneRay × WPField p.r => x.1.record p.ρ (τ x.1)) J := hJ.aem_ray K (aem_record hg.out hτ)
  refine Integrable.of_bound (hm.comp_aemeasurable hrec).aestronglyMeasurable 1 ?_
  filter_upwards [hJ.ae_ray K (ae_fine hg.out)] with x hx
  rw [norm_charGaussian, outR_record hx.1]
  have h1 := greenCov_nonneg (crossed_outside hx.1 (τ x.1)) φ.continuous φ.hasCompactSupport
  exact Real.exp_le_one_iff.2 (by linarith)

/-- **The mean at every stopping time.** -/
theorem exists_isMean [IsProbabilityMeasure J] (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    (hJ : IsGlue K p J) (hτ : RecordStop p.rayLaw PlaneRay.past τ) : ∃ M, IsMean p J τ M := by
  have hr := r_pos (p := p)
  choose M hM using fun n : ℕ => exists_isMean_bounded K hL hK hJ (recordStop_max hτ (-(n : ℝ))) n
    (.of_forall fun e => le_max_right _ _)
  let M' : PlaneRecord → PlaneField := fun z => M (lev z.1) z
  have hM' : Measurable M' :=
    (measurable_from_prod_countable_left (f := fun x : PlaneRecord × ℕ => M x.2 x.1) fun n => (hM n).meas).comp
      (measurable_id.prodMk (measurable_lev.comp measurable_fst))
  have hrec : AEMeasurable (fun x : PlaneRay × WPField p.r => x.1.record p.ρ (τ x.1)) J := hJ.aem_ray K (aem_record hg.out hτ.1)
  refine ⟨M', hM', fun φ hφ => ?_, ?_⟩
  · have hf : Integrable (fun x : PlaneRay × WPField p.r => x.2.character φ) J := by
      refine Integrable.of_bound ((measurable_character hr hφ).comp measurable_snd).aestronglyMeasurable 1
        (.of_forall fun x => ?_)
      rw [← reduce_rep hr x.2, character_reduce hr hφ]
      exact (norm_cis _).le
    refine CE.glue (idx := fun z : PlaneRecord => lev z.1) hrec (measurable_lev.comp measurable_fst) hf
      (integrable_gauss K hJ hτ.1 hM' φ) fun n A hA hAn => ?_
    have hset : (fun x : PlaneRay × WPField p.r => x.1.record p.ρ (τ x.1)) ⁻¹' A =
        (fun x : PlaneRay × WPField p.r => x.1.record p.ρ (max (τ x.1) (-(n : ℝ)))) ⁻¹' A := by
      ext x
      constructor
      · intro h
        have h1 : lev (τ x.1) = n := hAn _ h
        show x.1.record p.ρ (max (τ x.1) (-(n : ℝ))) ∈ A
        rw [max_of_lev h1]; exact h
      · intro h
        have h1 : lev (max (τ x.1) (-(n : ℝ))) = n := hAn _ h
        have h2 : x.1.record p.ρ (max (τ x.1) (-(n : ℝ))) ∈ A := h
        rw [max_of_lev ((lev_max _ _).1 h1)] at h2; exact h2
    have h3 := (hM n).char φ hφ A hA
    rw [← hset] at h3
    rw [h3]
    refine setIntegral_congr_ae₀ (hrec.nullMeasurableSet_preimage hA) (.of_forall fun x hx => ?_)
    have h1 : lev (τ x.1) = n := hAn _ hx
    have h4 : x.1.record p.ρ (max (τ x.1) (-(n : ℝ))) = x.1.record p.ρ (τ x.1) := by rw [max_of_lev h1]
    show charGaussian (M n (x.1.record p.ρ (max (τ x.1) (-(n : ℝ)))) φ)
        (greenCov (outR (x.1.record p.ρ (max (τ x.1) (-(n : ℝ))))) φ φ) =
      charGaussian (M (lev (τ x.1)) (x.1.record p.ρ (τ x.1)) φ) (greenCov (outR (x.1.record p.ρ (τ x.1))) φ φ)
    rw [h4, h1]
  · filter_upwards [ae_all_iff.2 fun n => (hM n).repr] with x hx
    have h := hx (lev (τ x.1))
    rw [max_of_lev rfl] at h
    exact h

/-- **The plane prescription holds for the glued coupling.** -/
theorem glue_prescription (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    (hJ : IsGlue K p J) : PlanePrescription p J := by
  have := hJ.prob
  have hr := r_pos (p := p)
  refine ⟨hJ.prob, ?_, hJ.ae_ray K (ae_canonical.mono fun e he => he.2), fun τ hτ => ?_⟩
  · rw [hJ.snd]; exact wpField_spec
  rw [hJ.fst] at hτ
  obtain ⟨M, hM⟩ := exists_isMean K hL hK hJ hτ
  have hrec : AEMeasurable (fun x : PlanePair p => x.1.record p.ρ (τ x.1)) J := hJ.aem_ray K (aem_record hg.out hτ.1)
  refine ⟨fun x => M (x.1.record p.ρ (τ x.1)), hM.repr, hM.meas.comp_aemeasurable hrec, fun B hB => ?_, fun φ hφ => ?_⟩
  · -- a Borel function of the record is known from the record
    refine ⟨(hrec.mk _) ⁻¹' (M ⁻¹' B), N21_2FinK.mem_readSigma.2 ⟨hrec.measurable_mk (hM.meas hB), M ⁻¹' B, hM.meas hB, ?_⟩, ?_⟩
    · filter_upwards [hrec.ae_eq_mk] with x hx
      rw [mem_preimage, mem_preimage, mem_preimage, ← hx]
    · filter_upwards [hrec.ae_eq_mk] with x hx
      show M (x.1.record p.ρ (τ x.1)) ∈ B ↔ M (hrec.mk _ x) ∈ B
      rw [← hx]
  · have hf : Integrable (fun x : PlanePair p => x.2.character φ) J := by
      refine Integrable.of_bound ((measurable_character hr hφ).comp measurable_snd).aestronglyMeasurable 1
        (.of_forall fun x => ?_)
      rw [← reduce_rep hr x.2, character_reduce hr hφ]
      exact (norm_cis _).le
    have hm : Measurable fun z : PlaneRecord => charGaussian (M z φ) (greenCov (outR z) φ φ) :=
      N21_2FinK.continuous_charGaussian.measurable.comp
        (((LQGMetric.measurable_distOn_apply φ).comp hM.meas).prodMk (measurable_greenCov_outR φ φ))
    refine ((hM.char φ hφ).condExp hrec hf hm (integrable_gauss K hJ hτ.1 hM.meas φ)).trans ?_
    filter_upwards [hJ.ae_ray K (ae_fine hg.out)] with x hx
    rw [outR_record hx.1]

end IGBlueprint.Lib.N21_2Fin
