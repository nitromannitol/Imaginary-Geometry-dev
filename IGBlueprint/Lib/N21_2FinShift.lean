import IGBlueprint.Lib.N21_2FinMod
import IGBlueprint.Lib.N21_2FinTurn
import IGBlueprint.Lib.N21_2FinFst
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N20_1Z

/-! # Node 21.2: the disk kernels under full turns

`KernelData` collects what `DiskKernels` says for one reciprocal word when the life is infinite.
The characters of the field over the path past up to time `t` are integrals of a function of the
path (`char_past`), and that function is determined by the path through the bracket and the
predictable sums. This gives the equivariance of the kernels under full turns (`kernel_turn`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open LQGMetric

variable {q b C : ℝ} {L : CircleWord → Measure DiskPair} {w v ρ : ℝ}

/-- The disk kernel at a reciprocal word, with the life restriction removed. -/
structure KernelData (q b C : ℝ) (L : CircleWord → Measure DiskPair) (a : CircleWord)
    (M : Radial → ℝ≥0 → DiskField) : Prop where
  prob : IsProbabilityMeasure (L a)
  fst : (L a).map Prod.fst = radial q (b/Real.sqrt q) a
  snd : (L a).map Prod.snd = gffLaw dWin (a.harmonic q C)
  means : ∀ᵐ r ∂radial q (b/Real.sqrt q) a, r.sealedMeans a q b C (M r)
  green : ∀ τ : Radial → ℝ≥0, RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ →
    GreenGiven (L a) (readSigma (L a) fun x : DiskPair => x.1.record a (τ x.1)) Prod.snd
      (fun x => M x.1 (τ x.1)) (fun x => x.1.residual (τ x.1))
  mart : ∀ τ : Radial → ℝ≥0, RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ →
    FieldMartAt (L a) (fun t x => x.1.innovation a q b t) (fun x => τ x.1) (fun x => x.1.poisson)
      (a.harmonic q C) (fun x => x.1.residual (τ x.1)) (fun x => M x.1 (τ x.1))
  given : ∀ τ : Radial → ℝ≥0, RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ →
    Given (L a) (fun x : DiskPair => x.1.record a (τ x.1))
      (fun x => (x.1.rest (τ x.1), x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2))
      (fun z => L z.2.2)

theorem recip_ordered (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    (CircleWord.reciprocal w v ρ).ordered :=
  N21_3.sw_ordered w v ρ 1 (by simpa using hx)

theorem exists_kernelData (hL : DiskKernels q b C L) (hρ : -2 < ρ)
    (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    ∃ M, KernelData q b C L (CircleWord.reciprocal w v ρ) M := by
  have ha := recip_ordered (ρ := ρ) hx
  have hp := hL.1.2 _ ha
  obtain ⟨⟨h1, h2⟩, -, M, hM, hτ⟩ := hL.2 _ ha
  have hlife : ∀ᵐ x ∂L (CircleWord.reciprocal w v ρ), x.1.life = ⊤ := by
    have := ae_recip (q := q) (μ := b/Real.sqrt q) hρ hx
    rw [← h1] at this
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable this] with x h
    exact h.1
  have hr : ∀ τ : Radial → ℝ≥0, (L (CircleWord.reciprocal w v ρ)).restrict
      {x | (τ x.1 : ℝ≥0∞) < x.1.life} = L (CircleWord.reciprocal w v ρ) := fun τ =>
    Measure.restrict_eq_self_of_ae_mem (by
      filter_upwards [hlife] with x h
      show _ < _
      rw [h]; exact ENNReal.coe_lt_top)
  refine ⟨M, hp, h1, h2, hM, fun τ h => ?_, fun τ h => ?_, fun τ h => ?_⟩
  · have := (hτ τ h).1; simp only [hr] at this; exact this
  · have := (hτ τ h).2.1; simp only [hr] at this; exact this
  · have := (hτ τ h).2.2; simp only [hr] at this; exact this

theorem recordStop_const {P : Measure Radial} (t : ℝ≥0) :
    RecordStop P Radial.past (fun _ => t) :=
  ⟨aemeasurable_const, fun s => by
    by_cases h : t ≤ s
    · exact ⟨univ, @MeasurableSet.univ _ (observed fun r : Radial => r.past s),
        Eventually.of_forall fun r => by simp [h]⟩
    · exact ⟨∅, @MeasurableSet.empty _ (observed fun r : Radial => r.past s),
        Eventually.of_forall fun r => by simp [h]⟩⟩

/-- The conditional character given the path up to time `t`. -/
def pastChar (M : Radial → ℝ≥0 → DiskField) (φ : DiskTest) (t : ℝ≥0) (r : Radial) : ℂ :=
  charGaussian (M r t φ) (greenCov (r.residual t) φ φ)

variable {a : CircleWord} {M : Radial → ℝ≥0 → DiskField}

theorem KernelData.pastChar_meas (h : KernelData q b C L a M) (φ : DiskTest) (t : ℝ≥0) :
    AEStronglyMeasurable (pastChar M φ t) (radial q (b/Real.sqrt q) a) := by
  have := h.prob
  rw [← h.fst]
  refine aestronglyMeasurable_fst ?_
  exact (integrable_condExp.congr ((h.green _ (recordStop_const t)).2.2 φ)).aestronglyMeasurable

/-- Characters of the field over an event of the path past. -/
theorem KernelData.char_past (h : KernelData q b C L a M) (φ : DiskTest) (t : ℝ≥0)
    {B : Set ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞)} (hB : MeasurableSet B) :
    ∫ x in Prod.fst ⁻¹' ((fun r : Radial => r.past t) ⁻¹' B), cis (x.2 φ) ∂(L a) =
      ∫ r in (fun r : Radial => r.past t) ⁻¹' B, pastChar M φ t r ∂radial q (b/Real.sqrt q) a := by
  have := h.prob
  have hG := (h.green _ (recordStop_const t)).2.2 φ
  have hm : Measurable fun r : Radial => r.past t := N20_1Z.measurable_past t
  have hA := hm hB
  have hle := N21_3.readSigma_le (L a) fun x : DiskPair => x.1.record a t
  have hi : Integrable (fun x : DiskPair => cis (x.2 φ)) (L a) :=
    Integrable.of_bound ((measurable_cis_pair φ).comp measurable_snd).aestronglyMeasurable 1
      (Eventually.of_forall fun x => (Lib.norm_cis _).le)
  have hs : MeasurableSet[readSigma (L a) fun x : DiskPair => x.1.record a t]
      (Prod.fst ⁻¹' ((fun r : Radial => r.past t) ⁻¹' B) : Set DiskPair) :=
    MeasurableSpace.measurableSet_generateFrom ⟨measurable_fst hA,
      _, ⟨{z | z.2.1 ∈ B}, (measurable_fst.comp measurable_snd) hB, rfl⟩,
      Eventually.of_forall fun x => Iff.rfl⟩
  rw [← setIntegral_condExp hle hi hs, setIntegral_congr_ae (measurable_fst hA)
    (hG.mono fun x hx _ => hx), ← h.fst, ← setIntegral_fst (h.fst ▸ h.pastChar_meas φ t) hA]
  rfl

/-! ### Events of all pasts determine the kernel -/

/-- Two finite laws on pairs, carried by continuous paths of infinite life, agree if their field
characters agree over the events of all pasts. -/
theorem diskPair_ext {P Q : Measure DiskPair} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : ∀ᵐ x ∂P, x.1.life = ⊤ ∧ x.1 ∈ N21_3.Cset) (hQ : ∀ᵐ x ∂Q, x.1.life = ⊤ ∧ x.1 ∈ N21_3.Cset)
    (h : ∀ (φ : DiskTest) (t : ℝ≥0) (B : Set ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞)),
      MeasurableSet B →
      ∫ x in Prod.fst ⁻¹' ((fun r : Radial => r.past t) ⁻¹' B), cis (x.2 φ) ∂P =
        ∫ x in Prod.fst ⁻¹' ((fun r : Radial => r.past t) ⁻¹' B), cis (x.2 φ) ∂Q) : P = Q := by
  let F : DiskPair → (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) := fun x => (x.1.W, x.1.V)
  have hobs := RadTransfer.measurable_obs
  have hF : Measurable F := ((measurable_fst.comp hobs).prodMk
    (measurable_fst.comp (measurable_snd.comp hobs))).comp measurable_fst
  let st : ℝ≥0 → (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) := fun t p =>
    (fun s => p.1 (min t s), fun i s => p.2 i (min t s))
  have hst : ∀ t, Measurable (st t) := fun t =>
    (Measurable.of_eval fun s => (measurable_pi_apply _).comp measurable_fst).prodMk
      (Measurable.of_eval fun i => Measurable.of_eval fun s =>
        (measurable_pi_apply (min t s)).comp ((measurable_pi_apply i).comp measurable_snd))
  let S : Set (Set ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ))) :=
    {A | ∃ t, ∃ B, MeasurableSet B ∧ A = st t ⁻¹' B}
  have hcomp : ∀ {s t : ℝ≥0}, s ≤ t → st s ∘ st t = st s := by
    intro s t hst
    funext p
    simp only [Function.comp_apply, st, ← min_assoc, min_eq_right hst]
  have hSpi : IsPiSystem S := by
    rintro _ ⟨s, B, hB, rfl⟩ _ ⟨t, B', hB', rfl⟩ -
    refine ⟨max s t, st s ⁻¹' B ∩ st t ⁻¹' B', (hst s hB).inter (hst t hB'), ?_⟩
    rw [preimage_inter, ← preimage_comp, ← preimage_comp, hcomp (le_max_left _ _),
      hcomp (le_max_right _ _)]
  have hgen : (inferInstance : MeasurableSpace ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ))) =
      MeasurableSpace.generateFrom S := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · have key : ∀ t, @Measurable _ _ (MeasurableSpace.generateFrom S) inferInstance (st t) :=
        fun t B hB => MeasurableSpace.measurableSet_generateFrom ⟨t, B, hB, rfl⟩
      have h1 : @Measurable _ _ (MeasurableSpace.generateFrom S) inferInstance
          (fun p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) => (p.1, p.2)) := by
        refine Measurable.prodMk ?_ ?_
        · refine @measurable_pi_lambda _ _ _ (MeasurableSpace.generateFrom S) _ _ fun s => ?_
          have := ((measurable_pi_apply s).comp measurable_fst).comp (key s)
          simpa [st, Function.comp_def] using this
        · refine @measurable_pi_lambda _ _ _ (MeasurableSpace.generateFrom S) _ _ fun i => ?_
          refine @measurable_pi_lambda _ _ _ (MeasurableSpace.generateFrom S) _ _ fun s => ?_
          have := (((measurable_pi_apply s).comp (measurable_pi_apply i)).comp
            measurable_snd).comp (key s)
          simpa [st, Function.comp_def] using this
      exact fun A hA => h1 hA
    · rintro _ ⟨t, B, hB, rfl⟩
      exact hst t hB
  have hi : ∀ (R : Measure DiskPair) [IsFiniteMeasure R] (φ : DiskTest),
      Integrable (fun x : DiskPair => cis (x.2 φ)) R := fun R _ φ =>
    Integrable.of_bound ((measurable_cis_pair φ).comp measurable_snd).aestronglyMeasurable 1
      (Eventually.of_forall fun x => (Lib.norm_cis _).le)
  refine joint_law_fld fun A hA φ => ?_
  obtain ⟨T, hT, rfl⟩ := hA
  let B : Set ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ)) := {p | (p.1, p.2, (⊤ : ℝ≥0∞), true) ∈ T}
  have hB : MeasurableSet B :=
    (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const.prodMk measurable_const))) hT
  have hAB : ∀ {R : Measure DiskPair}, (∀ᵐ x ∂R, x.1.life = ⊤ ∧ x.1 ∈ N21_3.Cset) →
      (Prod.fst ⁻¹' ((fun r : Radial => (r.W, r.V, r.life,
        decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) ⁻¹' T) : Set DiskPair) =ᵐ[R] F ⁻¹' B := by
    intro R hR
    filter_upwards [hR] with x hx
    apply propext
    show ((x.1.W, x.1.V, x.1.life, decide (Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i))) ∈ T) ↔
      ((x.1.W, x.1.V, (⊤ : ℝ≥0∞), true) ∈ T)
    have hd : decide (Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i)) = true := decide_eq_true hx.2
    rw [hx.1, hd]
  rw [setIntegral_congr_set (hAB hP), setIntegral_congr_set (hAB hQ)]
  have hpast : ∀ (R : Measure DiskPair) (t : ℝ≥0) (B : Set ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ))),
      F ⁻¹' (st t ⁻¹' B) = Prod.fst ⁻¹' ((fun r : Radial => r.past t) ⁻¹'
        ((fun p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ => (p.1, p.2.1)) ⁻¹' B)) := fun _ _ _ => rfl
  refine setIntegral_eq_of_pi hF hF (hi P φ) (hi Q φ) hSpi hgen ?_ ?_ hB
  · simpa using h φ 0 univ MeasurableSet.univ
  · rintro _ ⟨t, B, hB, rfl⟩
    rw [hpast P]
    exact h φ t _ ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hB)

/-! ### Equivariance under full turns -/

/-- Turning as a measurable equivalence. -/
def turnE (c : ℝ) : Radial ≃ᵐ Radial where
  toFun := turnR c
  invFun := turnR (-c)
  left_inv r := by rw [turnR_turnR, add_neg_cancel, turnR_zero]
  right_inv r := by rw [turnR_turnR, neg_add_cancel, turnR_zero]
  measurable_toFun := measurable_turnR c
  measurable_invFun := measurable_turnR (-c)

theorem harmonic_turn (hq : 0 < q) (m : ℤ) (z : ℂ) :
    (CircleWord.reciprocal (w + 2*π*m) (v + 2*π*m) ρ).harmonic q C z =
      (CircleWord.reciprocal w v ρ).harmonic q C z - m * ((ρ + 2) * π / Real.sqrt q) := by
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  show C - (w + 2*π*m + (∑ i : (N20_1R.a1 _ _ ρ 1).Idx, _)/2)/Real.sqrt q -
      2/Real.sqrt q * (1-z*cis (-(w + 2*π*m))).arg -
        ∑ i : (N20_1R.a1 (w + 2*π*m) (v + 2*π*m) ρ 1).Idx, _ =
    C - (w + (∑ i : (N20_1R.a1 _ _ ρ 1).Idx, _)/2)/Real.sqrt q -
      2/Real.sqrt q * (1-z*cis (-w)).arg - (∑ i : (N20_1R.a1 w v ρ 1).Idx, _) - _
  rw [N20_1R.sum_eq, N20_1R.sum_eq, N20_1R.sum_eq, N20_1R.sum_eq]
  show C - (w + 2*π*m + (ρ * (v + 2*π*m))/2)/Real.sqrt q -
      2/Real.sqrt q * (1-z*cis (-(w + 2*π*m))).arg -
        ρ/Real.sqrt q * (1-z*cis (-(v + 2*π*m))).arg =
    C - (w + (ρ * v)/2)/Real.sqrt q - 2/Real.sqrt q * (1-z*cis (-w)).arg -
      ρ/Real.sqrt q * (1-z*cis (-v)).arg - _
  rw [cis_neg_add_turn, cis_neg_add_turn]
  field_simp
  ring

theorem against_turn (hq : 0 < q) (m : ℤ) (φ : DiskTest) :
    against ((CircleWord.reciprocal (w + 2*π*m) (v + 2*π*m) ρ).harmonic q C) φ =
      against ((CircleWord.reciprocal w v ρ).harmonic q C) φ
        - m * ((ρ + 2) * π / Real.sqrt q) * mass φ := by
  have hi : Integrable fun z => (CircleWord.reciprocal w v ρ).harmonic q C z * φ z := by
    refine integrable_mul_test ?_ φ
    rw [N21_1Pair.points_diskWin]
    exact (N21_1.harmonic_harmonic _ q C).continuousOn
  unfold against
  simp only [harmonic_turn hq, sub_mul]
  rw [integral_sub hi ((integrable_test φ).const_mul _), integral_const_mul]
  rfl

theorem mean_turn (hq : 0 < q) (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) (m : ℤ)
    {M M' : Radial → ℝ≥0 → DiskField}
    (h : KernelData q b C L (CircleWord.reciprocal w v ρ) M)
    (h' : KernelData q b C L (CircleWord.reciprocal (w + 2*π*m) (v + 2*π*m) ρ) M')
    (φ : DiskTest) (t : ℝ≥0) :
    ∀ᵐ r ∂radial q (b/Real.sqrt q) (CircleWord.reciprocal w v ρ),
      M' (turnR (2*π*m) r) t φ = M r t φ - m * ((ρ + 2) * π / Real.sqrt q) * mass φ := by
  have := h.prob
  have := h'.prob
  let S : CircleWord → ℕ → Radial → ℝ := fun a => predictableSum
    (fun r t => against (r.poisson t) φ) (fun t r => r.innovation a q b t) (fun _ => (t : ℝ≥0∞))
  have h1 : TendstoInMeasure (radial q (b/Real.sqrt q) (CircleWord.reciprocal w v ρ))
      (S (CircleWord.reciprocal w v ρ)) atTop
      (fun r => against ((CircleWord.reciprocal w v ρ).harmonic q C) φ - M r t φ) := by
    rw [← h.fst]
    exact tendstoInMeasure_fst ((h.mart _ (recordStop_const t)).1 φ)
  have h2 : TendstoInMeasure (radial q (b/Real.sqrt q)
      (CircleWord.reciprocal (w + 2*π*m) (v + 2*π*m) ρ))
      (S (CircleWord.reciprocal (w + 2*π*m) (v + 2*π*m) ρ)) atTop
      (fun r => against ((CircleWord.reciprocal (w + 2*π*m) (v + 2*π*m) ρ).harmonic q C) φ
        - M' r t φ) := by
    rw [← h'.fst]
    exact tendstoInMeasure_fst ((h'.mart _ (recordStop_const t)).1 φ)
  have h3 : TendstoInMeasure (radial q (b/Real.sqrt q) (CircleWord.reciprocal w v ρ))
      (S (CircleWord.reciprocal w v ρ)) atTop
      (fun r => against ((CircleWord.reciprocal (w + 2*π*m) (v + 2*π*m) ρ).harmonic q C) φ
        - M' (turnR (2*π*m) r) t φ) := by
    intro ε hε
    refine (h2 ε hε).congr fun n => ?_
    rw [radial_turn hρ hx]
    refine ((turnE (2*π*m)).map_apply _).trans (congrArg _ ?_)
    ext r
    show _ ≤ edist (S _ n (turnR (2*π*m) r)) _ ↔ _ ≤ edist (S _ n r) _
    have e : S (CircleWord.reciprocal (w + 2*π*m) (v + 2*π*m) ρ) n (turnR (2*π*m) r) =
        S (CircleWord.reciprocal w v ρ) n r := by
      have e1 : ∀ s, (turnR (2*π*m) r).innovation
          (CircleWord.reciprocal (w + 2*π*m) (v + 2*π*m) ρ) q b s =
            r.innovation (CircleWord.reciprocal w v ρ) q b s :=
        fun s => innovation_turn (k := 1) r (2*π*m) q b s
      simp only [S, predictableSum, poisson_turn, e1]
    rw [e]
    rfl
  filter_upwards [tendstoInMeasure_ae_unique h1 h3] with r hr
  rw [against_turn hq] at hr
  linarith

/-- **The disk kernels under full turns.** -/
theorem kernel_turn (hL : DiskKernels q b C L) (hq : 0 < q) (hρ : -2 < ρ)
    (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) (m : ℤ) :
    L (CircleWord.reciprocal (w + 2*π*m) (v + 2*π*m) ρ) =
      (L (CircleWord.reciprocal w v ρ)).map fun x =>
        (turnR (2*π*m) x.1, shift x.2 (-(m * ((ρ + 2) * π / Real.sqrt q)))) := by
  have hx' : (v + 2*π*m) + 2 * π - (w + 2*π*m) ∈ Icc 0 (2 * π) := by
    rwa [show (v + 2*π*m) + 2 * π - (w + 2*π*m) = v + 2 * π - w by ring]
  obtain ⟨M, h⟩ := exists_kernelData hL hρ hx
  obtain ⟨M', h'⟩ := exists_kernelData hL hρ hx'
  have := h.prob
  have := h'.prob
  set d : ℝ := m * ((ρ + 2) * π / Real.sqrt q) with hd
  let Φ : DiskPair → DiskPair := fun x => (turnR (2*π*m) x.1, shift x.2 (-d))
  have hΦ : Measurable Φ := ((measurable_turnR _).comp measurable_fst).prodMk
    ((N25_2.measurable_add_fld _).comp measurable_snd)
  have hgood : ∀ᵐ r ∂radial q (b/Real.sqrt q) (CircleWord.reciprocal w v ρ),
      r.life = ⊤ ∧ r ∈ N21_3.Cset := by
    filter_upwards [ae_recip (q := q) (μ := b/Real.sqrt q) hρ hx] with r hr
    exact ⟨hr.1, hr.2.1, hr.2.2.1⟩
  have hgood' : ∀ᵐ r ∂radial q (b/Real.sqrt q) (CircleWord.reciprocal (w + 2*π*m) (v + 2*π*m) ρ),
      r.life = ⊤ ∧ r ∈ N21_3.Cset := by
    filter_upwards [ae_recip (q := q) (μ := b/Real.sqrt q) hρ hx'] with r hr
    exact ⟨hr.1, hr.2.1, hr.2.2.1⟩
  have : IsProbabilityMeasure ((L (CircleWord.reciprocal w v ρ)).map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  refine diskPair_ext (Q := (L (CircleWord.reciprocal w v ρ)).map Φ) ?_ ?_ fun φ t B hB => ?_
  · rw [← h'.fst] at hgood'
    exact ae_of_ae_map measurable_fst.aemeasurable hgood'
  · have hS : MeasurableSet {x : DiskPair | x.1.life = ⊤ ∧ x.1 ∈ N21_3.Cset} :=
      measurable_fst ((OneUnique.measurable_life (measurableSet_singleton _)).inter
        N21_3.measurableSet_Cset)
    refine (ae_map_iff hΦ.aemeasurable hS).2 ?_
    rw [← h.fst] at hgood
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hgood] with x hx
    exact ⟨hx.1, (continuous_turnR_iff _ _).2 hx.2⟩
  have hm : Measurable fun r : Radial => r.past t := N20_1Z.measurable_past t
  have hset : Φ ⁻¹' (Prod.fst ⁻¹' ((fun r : Radial => r.past t) ⁻¹' B)) =
      Prod.fst ⁻¹' ((fun r : Radial => r.past t) ⁻¹' (turnP (2*π*m) ⁻¹' B)) := by
    ext x
    show (turnR (2*π*m) x.1).past t ∈ B ↔ turnP (2*π*m) (x.1.past t) ∈ B
    rw [past_turnR]
  rw [h'.char_past φ t hB, setIntegral_map (f := fun x : DiskPair => cis (x.2 φ))
    (measurable_fst (hm hB))
    ((measurable_cis_pair φ).comp measurable_snd).aestronglyMeasurable hΦ.aemeasurable, hset]
  have e1 : ∀ x : DiskPair, cis ((Φ x).2 φ) = cis (x.2 φ) * cis (-d * mass φ) := by
    intro x
    show cis (shift x.2 (-d) φ) = _
    rw [shift_apply, N21_2.cis_add]
  simp only [e1]
  rw [integral_mul_const, h.char_past φ t (measurable_turnP _ hB), ← integral_mul_const,
    radial_turn hρ hx, setIntegral_map (hm hB) (by
      rw [← radial_turn hρ hx]; exact h'.pastChar_meas φ t) (measurable_turnR _).aemeasurable]
  have hset2 : turnR (2*π*m) ⁻¹' ((fun r : Radial => r.past t) ⁻¹' B) =
      (fun r : Radial => r.past t) ⁻¹' (turnP (2*π*m) ⁻¹' B) := by
    ext r
    show (turnR (2*π*m) r).past t ∈ B ↔ turnP (2*π*m) (r.past t) ∈ B
    rw [past_turnR]
  rw [hset2]
  refine setIntegral_congr_ae (hm (measurable_turnP _ hB)) ?_
  filter_upwards [mean_turn hq hρ hx m h h' φ t] with r hr _
  unfold pastChar charGaussian
  rw [hr, residual_turn, ← hd]
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N21_2Fin
