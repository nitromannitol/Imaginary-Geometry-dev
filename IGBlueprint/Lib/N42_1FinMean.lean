import IGBlueprint.Lib.N42_1FinKnow
import IGBlueprint.Lib.N4_1KernelLaw
import IGBlueprint.Lib.N4_5M
import IGBlueprint.S02Field

/-!
# Node 42.1: the conditional mean at a stop is read by the record

For a stopping time `S ≤ life` of the driving filtration of a signed coupling and a stopping time
`R < life`, the conditional mean of `h φ` given the driving filtration at `S ∧ R` is known from the
record of the stage at `S` (`condExp_min_known`). On `{R < S}` this is `Knows.stop_lt`; on `{S ≤ R}`
the mean is the limit of the predictable sums at `S`, whose coefficients are read before `S` and whose
increments are values at `S` of the continuous noise.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N2_3 InteractingSLE IGBlueprint.Lib.N2_2Integrand
  IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Adapt

variable {Ω : Type} {𝓜 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {q : ℝ} {w : Word}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The smaller of two times. -/
def minT (S R : Ω → ℝ≥0∞) : Ω → ℝ≥0∞ := fun ω => min (S ω) (R ω)

theorem stop_min {𝓓 : Filtration ℝ≥0 mΩ} {S R : Ω → ℝ≥0∞} (hS : IsStoppingTime 𝓓 S)
    (hR : IsStoppingTime 𝓓 R) : IsStoppingTime 𝓓 (minT S R) := hS.min hR

theorem stop_const (𝓓 : Filtration ℝ≥0 mΩ) (v : ℝ≥0) :
    IsStoppingTime 𝓓 (fun _ => (v : ℝ≥0∞)) := isStoppingTime_const 𝓓 v

omit mΩ in
theorem stopped_eq (u : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess u τ t ω = u (cutT t (τ ω)) ω := by
  show u (WithTop.untopA (min ((t : ℝ≥0) : WithTop ℝ≥0) (τ ω))) ω = _
  generalize τ ω = s
  induction s using ENNReal.recTopCoe with
  | top =>
    rw [cutT_top]
    show u (WithTop.untopA (min ((t : ℝ≥0) : WithTop ℝ≥0) (⊤ : WithTop ℝ≥0))) ω = _
    rw [min_top_right]
    rfl
  | coe s =>
    rw [cutT_coe]
    show u (WithTop.untopA (min ((t : ℝ≥0) : WithTop ℝ≥0) ((s : ℝ≥0) : WithTop ℝ≥0))) ω = _
    rw [← WithTop.coe_min]
    rfl

/-- The stopped noise is read by the driving filtration. -/
theorem exists_noise (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (r : RecordedDrive w X)
    {R : ℕ → Ω → ℝ≥0∞} (hR : ∀ n, IsStoppingTime (driveInfo P w X r) (R n))
    (hRl : ∀ᵐ ω ∂P, ∀ n, R n ω < (X ω).life)
    (hRt : ∀ᵐ ω ∂P, Tendsto (fun n => R n ω) atTop (𝓝 (X ω).life)) (v : ℝ≥0) :
    ∃ Y : Ω → ℝ, Measurable[driveInfo P w X r v] Y ∧
      ∀ᵐ ω ∂P, (v : ℝ≥0∞) < (X ω).life → Y ω = noiseC P B v ω := by
  have : IsProbabilityMeasure P := hC.1
  have hS : ∀ n, IsStoppingTime (driveInfo P w X r) (minT (R n) fun _ => (v : ℝ≥0∞)) := fun n =>
    stop_min (hR n) (stop_const _ v)
  have hSl : ∀ n, ∀ᵐ ω ∂P, minT (R n) (fun _ => (v : ℝ≥0∞)) ω < (X ω).life := fun n => by
    filter_upwards [hRl] with ω hω
    exact (min_le_left _ _).trans_lt (hω n)
  have h1 : ∀ n, AEStronglyMeasurable[driveInfo P w X r v]
      (stoppedProcess (noiseC P B) (minT (R n) fun _ => (v : ℝ≥0∞)) v) P := fun n =>
    (aesm_stoppedNoise hC hq r (hS n) (hSl n) v).mono
      ((hS n).measurableSpace_le_of_le_const fun ω => min_le_right _ _)
  have h2 : ∀ᵐ ω ∂P, Tendsto (fun n => stoppedProcess (noiseC P B) (minT (R n) fun _ => (v : ℝ≥0∞)) v ω)
      atTop (𝓝 (noiseC P B (cutT v (X ω).life) ω)) := by
    filter_upwards [hRl, hRt] with ω h3 h4
    have e : ∀ n, stoppedProcess (noiseC P B) (minT (R n) fun _ => (v : ℝ≥0∞)) v ω =
        noiseC P B (cutT v (R n ω)) ω := fun n => by
      rw [stopped_eq]
      congr 1
      simp only [cutT, minT]
      rw [min_comm (R n ω), ← min_assoc, min_self]
    simp only [e]
    refine ((continuous_noiseC hC ω).tendsto _).comp ?_
    have h5 : Tendsto (fun n => min (v : ℝ≥0∞) (R n ω)) atTop (𝓝 (min (v : ℝ≥0∞) (X ω).life)) :=
      tendsto_const_nhds.min h4
    exact (ENNReal.tendsto_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).comp h5
  obtain ⟨Y, hY, hYe⟩ := aesm_tendsto ((driveInfo P w X r).le v) h1 h2
  refine ⟨Y, hY.measurable, ?_⟩
  filter_upwards [hYe] with ω h3 h4
  rw [← h3, cutT_of_lt h4.le]

/-- **The noise at the stop is read by the record.** -/
theorem noise_known (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ready)
    (r : RecordedDrive w X) {S : Ω → ℝ≥0∞} (hSl : ∀ᵐ ω ∂P, S ω ≤ (X ω).life)
    (hK : Knows P (driveInfo P w X r) S 𝓜) (t : ℝ≥0) :
    AEStronglyMeasurable[𝓜] (fun ω => noiseC P B (cutT t (S ω)) ω) P := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨R, hR, hRae⟩ := N2_2.announced_of_coupling hq hw hC r
  have hY := exists_noise hC hq r hR (hRae.mono fun ω h n => (h.2.1 n).1) (hRae.mono fun ω h => h.2.2)
  choose Y hYm hYe using hY
  refine hK.stopVal (c := 0) hYm (ae_of_all _ fun ω => continuous_noiseC hC ω) (fun v => ?_) ?_ t
  · filter_upwards [hYe v, hSl] with ω h1 h2 h3
    exact h1 (h3.trans_le h2)
  · have h0 : ∀ᵐ ω ∂P, B 0 ω = 0 := hC.2.1.1.1.1.eval_zero_ae_eq_zero
    filter_upwards [h0] with ω h1
    simp only [noiseC, WholeField.noiseOn, h1, ite_self]

theorem aesm_sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable[𝓜] (f i) P) :
    AEStronglyMeasurable[𝓜] (fun ω => ∑ i ∈ s, f i ω) P :=
  aesm_fun_sum _ hf

/-- **The limit of the predictable sums at `S ∧ R`, on `{S ≤ R}`, is read by the record at `S`.** -/
theorem ilimF_known (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ready)
    (r : RecordedDrive w X) {S R : Ω → ℝ≥0∞} (hS : IsStoppingTime (driveInfo P w X r) S)
    (hR : IsStoppingTime (driveInfo P w X r) R)
    (hSl : ∀ᵐ ω ∂P, S ω ≤ (X ω).life)
    (hK : Knows P (driveInfo P w X r) S 𝓜) (φ : HTest) :
    AEStronglyMeasurable[𝓜] ({ω | S ω ≤ R ω}.indicator
      (ilimF hC (isStoppingTime_filt hC r (stop_min hS hR)) φ)) P := by
  have : IsProbabilityMeasure P := hC.1
  have hφm : Measurable (φ : ℂ → ℝ) := φ.continuous.measurable
  have hcoef : ∀ n i, StronglyMeasurable[driveInfo P w X r (gridT n i)]
      fun ω => N2_2Avg.avgB n (integrand P X φ ω) i := fun n i => by
    have e : (fun ω => N2_2Avg.avgB n (integrand P X φ ω) i) =
        fun ω => -N2_2Avg.avgB n (testPk (drvW X) (drvζ X) (goodSet P X) φ ω) i := by
      funext ω
      simp only [N2_2Avg.avgB, integrand, intervalIntegral.integral_neg, neg_div]
    rw [e]
    exact (stronglyMeasurable_avgB_testPk (contOn_goodSet hC) (adaptedBefore_drive r) (goodSet_drive hC r)
      hφm n i).neg
  have hE : MeasurableSet[𝓜] {ω | S ω ≤ R ω} := by
    have h1 := hK.stop_lt hR (A := univ) MeasurableSet.univ
    rw [univ_inter] at h1
    have e : {ω | S ω ≤ R ω} = {ω | R ω < S ω}ᶜ := by ext ω; simp
    rw [e]; exact h1.compl
  set G : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range ((n + 1) ^ 2),
    {ω | ((gridT n i : ℝ≥0) : ℝ≥0∞) < S ω}.indicator (fun ω => N2_2Avg.avgB n (integrand P X φ ω) i) ω *
      (noiseC P B (cutT (gridT n (i + 1)) (S ω)) ω - noiseC P B (cutT (gridT n i) (S ω)) ω) with hG
  have hGm : ∀ n, AEStronglyMeasurable[𝓜] (G n) P := fun n => by
    refine aesm_sum _ fun i _ => ?_
    exact (hK.cut_real (hcoef n i).measurable).stronglyMeasurable.aestronglyMeasurable.mul
      ((noise_known hC hq hw r hSl hK _).sub (noise_known hC hq hw r hSl hK _))
  have hval : ∀ (t : ℝ≥0) (ω : Ω), S ω ≤ R ω →
      stoppedProcess (noiseC P B) (minT S R) t ω = noiseC P B (cutT t (S ω)) ω := by
    intro t ω hω
    rw [stopped_eq]
    rw [minT, min_eq_left hω]
  have hpred : ∀ n, {ω | S ω ≤ R ω}.indicator
      (predSum (stoppedProcess (noiseC P B) (minT S R)) (integrand P X φ) n) =
      {ω | S ω ≤ R ω}.indicator (G n) := by
    intro n
    funext ω
    by_cases hω : S ω ≤ R ω
    · rw [indicator_of_mem (show ω ∈ {ω | S ω ≤ R ω} from hω),
        indicator_of_mem (show ω ∈ {ω | S ω ≤ R ω} from hω)]
      simp only [predSum, elemSum, coef, hG]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hval _ ω hω, hval _ ω hω]
      by_cases hlt : ((gridT n i : ℝ≥0) : ℝ≥0∞) < S ω
      · rw [indicator_of_mem (show ω ∈ {ω | ((gridT n i : ℝ≥0) : ℝ≥0∞) < S ω} from hlt)]
      · rw [indicator_of_notMem (show ω ∉ {ω | ((gridT n i : ℝ≥0) : ℝ≥0∞) < S ω} from hlt), zero_mul]
        have h1 : S ω ≤ ((gridT n i : ℝ≥0) : ℝ≥0∞) := not_lt.1 hlt
        have h2 : S ω ≤ ((gridT n (i + 1) : ℝ≥0) : ℝ≥0∞) :=
          h1.trans (ENNReal.coe_le_coe.2 (gridT_mono n (Nat.le_succ i)))
        rw [cutT_of_ge h1, cutT_of_ge h2, sub_self, mul_zero]
    · rw [indicator_of_notMem (show ω ∉ {ω | S ω ≤ R ω} from hω),
        indicator_of_notMem (show ω ∉ {ω | S ω ≤ R ω} from hω)]
  have hlim := (ilimF_spec hC (isStoppingTime_filt hC r (stop_min hS hR)) φ).2.2
  refine aesm_of_tendstoInMeasure (f := fun n => {ω | S ω ≤ R ω}.indicator (G n)) (fun n => ?_) ?_
  · obtain ⟨g, hg, hge⟩ := hGm n
    refine ⟨{ω | S ω ≤ R ω}.indicator g, hg.indicator hE, ?_⟩
    filter_upwards [hge] with ω hω
    by_cases h1 : ω ∈ {ω | S ω ≤ R ω}
    · rw [indicator_of_mem h1, indicator_of_mem h1, hω]
    · rw [indicator_of_notMem h1, indicator_of_notMem h1]
  · intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim ε hε)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq] at hω ⊢
    rw [← hpred n] at hω
    by_cases hω' : S ω ≤ R ω
    · rwa [indicator_of_mem (show ω ∈ {ω | S ω ≤ R ω} from hω'),
        indicator_of_mem (show ω ∈ {ω | S ω ≤ R ω} from hω')] at hω
    · rw [indicator_of_notMem (show ω ∉ {ω | S ω ≤ R ω} from hω'),
        indicator_of_notMem (show ω ∉ {ω | S ω ≤ R ω} from hω'), edist_self] at hω
      exact absurd hω (not_le.2 hε)

theorem integrable_field (hC : SignedCoupling q w P F X B h) (φ : HTest) :
    Integrable (fun ω => h ω φ) P := by
  have : IsProbabilityMeasure P := hC.1
  have hcent := gff_centred (q := q) (w := w) hC
  have h1 : Integrable (fun ω => (h ω - meanD w q) φ) P :=
    (hcent.process.gaussian.hasGaussianLaw_eval φ).memLp_two.integrable one_le_two
  refine (h1.add (integrable_const (meanD w q φ))).congr (Eventually.of_forall fun ω => ?_)
  simp

/-- **The conditional mean at `S ∧ R` is read by the record at `S`.** -/
theorem condExp_min_known (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ready)
    (r : RecordedDrive w X) {S R : Ω → ℝ≥0∞} (hS : IsStoppingTime (driveInfo P w X r) S)
    (hR : IsStoppingTime (driveInfo P w X r) R)
    (hSl : ∀ᵐ ω ∂P, S ω ≤ (X ω).life) (hRl : ∀ᵐ ω ∂P, R ω < (X ω).life)
    (hK : Knows P (driveInfo P w X r) S 𝓜) (φ : HTest) :
    AEStronglyMeasurable[𝓜] (P[fun ω => h ω φ | (stop_min hS hR).measurableSpace]) P := by
  have : IsProbabilityMeasure P := hC.1
  have hτl : ∀ᵐ ω ∂P, minT S R ω < (X ω).life := by
    filter_upwards [hRl] with ω hω
    exact (min_le_right _ _).trans_lt hω
  obtain ⟨-, r', -, hstop⟩ := n2_2 q w hq hw.1 P F X B h hC
  obtain ⟨-, -, -, M, hG, hFM⟩ := hstop (minT S R) (stop_min hS hR) hτl
  have hopen : ∀ᵐ ω ∂P, IsOpen (H \ (H ∩ (X ω).track (minT S R ω).toNNReal)) ∧
      H \ (H ∩ (X ω).track (minT S R ω).toNNReal) ⊆ QuantumZipper.H := by
    filter_upwards [hC.2.2, hτl] with ω h1 h2
    exact N4_5M.offAt_open h1 h2
  have hmean : P[fun ω => h ω φ | (stop_min hS hR).measurableSpace] =ᵐ[P] fun ω => M ω φ :=
    N4_5M.condExp_of_greenGiven hG hopen φ (integrable_field hC φ)
  -- the mean is the constant minus the limit of the predictable sums
  have hE := N4_1Kernel.ev_of_coupling hC
  have hf := isStoppingTime_filt hC r (stop_min hS hR)
  have h1 := N4_1Kernel.tendsto_predictableSum_ev hE hf φ
  have h2 : N4_1Diff.ilimF hE hf φ =ᵐ[P] ilimF hC hf φ :=
    tendstoInMeasure_ae_unique (N4_1Diff.ilimF_spec hE hf φ).2.2 (ilimF_spec hC hf φ).2.2
  have h3 := tendstoInMeasure_ae_unique (hFM.1 φ) h1
  have hM : P[fun ω => h ω φ | (stop_min hS hR).measurableSpace] =ᵐ[P]
      fun ω => against (w.mean q) φ - ilimF hC hf φ ω := by
    filter_upwards [hmean, h2, h3] with ω a1 a2 a3
    rw [a1, ← a2, ← a3]
    ring
  -- the two events
  have hlt : MeasurableSet[𝓜] {ω | R ω < S ω} := by
    have h1 := hK.stop_lt hR (A := univ) MeasurableSet.univ
    rwa [univ_inter] at h1
  have hle : MeasurableSet[𝓜] {ω | S ω ≤ R ω} := by
    have e : {ω | S ω ≤ R ω} = {ω | R ω < S ω}ᶜ := by ext ω; simp
    rw [e]; exact hlt.compl
  have a1 := hK.stop_lt_real (stop_min hS hR)
    (stronglyMeasurable_condExp (μ := P) (f := fun ω => h ω φ)).aestronglyMeasurable
  have a2 := ilimF_known hC hq hw r hS hR hSl hK φ
  have a3 : AEStronglyMeasurable[𝓜] ({ω | S ω ≤ R ω}.indicator fun _ => against (w.mean q) φ) P :=
    ((@stronglyMeasurable_const Ω ℝ 𝓜 _ (against (w.mean q) φ)).indicator hle).aestronglyMeasurable
  refine (a1.add (a3.sub a2)).congr ?_
  filter_upwards [hM] with ω b1
  simp only [Pi.add_apply, Pi.sub_apply]
  by_cases hω : S ω ≤ R ω
  · have h4 : ω ∉ {ω | minT S R ω < S ω} := by simp [minT, hω]
    rw [indicator_of_notMem h4, indicator_of_mem (show ω ∈ {ω | S ω ≤ R ω} from hω),
      indicator_of_mem (show ω ∈ {ω | S ω ≤ R ω} from hω), b1, zero_add]
  · have h4 : ω ∈ {ω | minT S R ω < S ω} := by
      have := not_le.1 hω
      simp [minT, this]
    rw [indicator_of_mem h4, indicator_of_notMem (show ω ∉ {ω | S ω ≤ R ω} from hω),
      indicator_of_notMem (show ω ∉ {ω | S ω ≤ R ω} from hω), sub_self, add_zero]

end IGBlueprint.Lib.N42_1Fin
