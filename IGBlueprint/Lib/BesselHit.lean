import InteractingSLE.Stochastic.Bessel.Existence
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Bessel paths: scaling and returns to `0` at arbitrarily small times

The route of (2b) in node 6.2 (card 014):
* `IsBesselPath.comp_mul`, `IsBesselPath.scale`: Brownian scaling of Bessel paths, pathwise;
* `ae_besselProc_scale`: the Bessel process of the rescaled Brownian motion is the rescaled
  Bessel process, almost surely (pathwise uniqueness);
* `ae_forall_of_scale`: a monotone family of events with constant probability that covers almost
  everything has full probability at every scale;
* `ae_zero_early_of`: returns to `0` at arbitrarily small times from the scale invariance of the
  law, measurability and one return to `0` at a positive time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace IGBlueprint.Lib.BesselHit

open InteractingSLE.Bessel

/-! ## Pathwise scaling -/

theorem toNNReal_mul_coe (l : ℝ≥0) (s : ℝ) : ((l : ℝ) * s).toNNReal = l * s.toNNReal := by
  rw [Real.toNNReal_mul l.coe_nonneg, Real.toNNReal_coe]

/-- Time change of a Bessel path: `t ↦ X (l t)` is a Bessel path with drift `l c`. -/
theorem IsBesselPath.comp_mul {c x : ℝ} {b X : ℝ≥0 → ℝ} {l : ℝ≥0} (hl : 0 < l)
    (h : IsBesselPath c x b X) :
    IsBesselPath ((l : ℝ) * c) x (fun t => b (l * t)) (fun t => X (l * t)) := by
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hl' : (l : ℝ) ≠ 0 := hlR.ne'
  have hY' : ∀ s : ℝ, X (((l : ℝ) * s).toNNReal) = X (l * s.toNNReal) := fun s => by
    rw [toNNReal_mul_coe]
  have e2 : ∀ t : ℝ≥0, ((l * t : ℝ≥0) : ℝ) / (l : ℝ) = (t : ℝ) := fun t => by
    rw [NNReal.coe_mul, mul_div_cancel_left₀ _ hl']
  refine ⟨h.1.comp (continuous_const.mul continuous_id), fun t => h.2.1 _, ?_, fun t => ?_,
    fun t => ?_⟩
  · have hset : {s : ℝ | 0 ≤ s ∧ X (l * s.toNNReal) = 0} =
        (fun s => (l : ℝ) * s) ⁻¹' {u : ℝ | 0 ≤ u ∧ X u.toNNReal = 0} := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_preimage, hY', mul_nonneg_iff_of_pos_left hlR]
    show volume {s : ℝ | 0 ≤ s ∧ X (l * s.toNNReal) = 0} = 0
    rw [hset, Real.volume_preimage_mul_left hl', h.2.2.1, mul_zero]
  · have h1 := (h.2.2.2.1 (l * t)).comp_mul_left (c := (l : ℝ))
    rw [zero_div, e2] at h1
    simpa only [hY'] using h1
  · have hI : ∫ s in (0 : ℝ)..t, (l : ℝ) * c / X (l * s.toNNReal)
        = ∫ u in (0 : ℝ)..((l * t : ℝ≥0) : ℝ), c / X u.toNNReal := by
      have h2 := intervalIntegral.integral_comp_mul_left (fun u : ℝ => c / X u.toNNReal)
        (a := 0) (b := t) hl'
      simp only [hY', mul_zero, smul_eq_mul] at h2
      calc ∫ s in (0 : ℝ)..t, (l : ℝ) * c / X (l * s.toNNReal)
          = (l : ℝ) * ∫ s in (0 : ℝ)..t, c / X (l * s.toNNReal) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun s _ => ?_
            simp only [mul_div_assoc]
        _ = _ := by rw [h2, NNReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hl', one_mul]
    show X (l * t) = x + b (l * t) + ∫ s in (0 : ℝ)..(t : ℝ), (l : ℝ) * c / X (l * s.toNNReal)
    rw [hI]
    exact h.2.2.2.2 (l * t)

/-- Brownian scaling of a Bessel path from `0`: `t ↦ X (l t) / √l` is a Bessel path with the
same drift, driven by `t ↦ b (l t) / √l`. -/
theorem IsBesselPath.scale {c : ℝ} {b X : ℝ≥0 → ℝ} {l : ℝ≥0} (hl : 0 < l)
    (h : IsBesselPath c 0 b X) :
    IsBesselPath c 0 (fun t => (√(l : ℝ))⁻¹ * b (l * t))
      (fun t => (√(l : ℝ))⁻¹ * X (l * t)) := by
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hσ : 0 < (√(l : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hlR)
  have h2 := (IsBesselPath.comp_mul hl h).const_mul hσ
  have e : ((√(l : ℝ))⁻¹) ^ 2 * ((l : ℝ) * c) = c := by
    rw [inv_pow, Real.sq_sqrt l.coe_nonneg, ← mul_assoc, inv_mul_cancel₀ hlR.ne', one_mul]
  rw [e, mul_zero] at h2
  exact h2

/-- Zeros of the rescaled path before `δ` are zeros of the path before `l δ`. -/
theorem exists_zero_scale_iff {X : ℝ≥0 → ℝ} {l : ℝ≥0} (hl : 0 < l) (δ : ℝ) :
    (∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ (√(l : ℝ))⁻¹ * X (l * t) = 0) ↔
      ∃ u : ℝ≥0, 0 < u ∧ (u : ℝ) < l * δ ∧ X u = 0 := by
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hσ : (√(l : ℝ))⁻¹ ≠ 0 := (inv_pos.2 (Real.sqrt_pos.2 hlR)).ne'
  constructor
  · rintro ⟨t, ht, htδ, hX⟩
    refine ⟨l * t, mul_pos hl ht, ?_, (mul_eq_zero.1 hX).resolve_left hσ⟩
    rw [NNReal.coe_mul]
    exact mul_lt_mul_of_pos_left htδ hlR
  · rintro ⟨u, hu, huδ, hX⟩
    refine ⟨l⁻¹ * u, mul_pos (inv_pos.2 hl) hu, ?_, ?_⟩
    · rw [NNReal.coe_mul, NNReal.coe_inv, inv_mul_lt_iff₀ hlR]
      exact huδ
    · rw [mul_inv_cancel_left₀ hl.ne', hX, mul_zero]

/-! ## The Bessel process of the rescaled Brownian motion -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {c : ℝ}

/-- The rescaled Brownian motion `t ↦ B (l t) / √l`. -/
def scaleBM (l : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => (√(l : ℝ))⁻¹ * B (l * t) ω

theorem isPreBrownianReal_scaleBM (hB : IsPreBrownianReal B P) {l : ℝ≥0} (hl : 0 < l) :
    IsPreBrownianReal (scaleBM l B) P :=
  hB.smul hl.ne'

theorem continuous_scaleBM (hBc : ∀ ω, Continuous (B · ω)) (l : ℝ≥0) (ω : Ω) :
    Continuous (scaleBM l B · ω) :=
  continuous_const.mul ((hBc ω).comp (continuous_const.mul continuous_id))

theorem measurable_scaleBM (hBm : ∀ r, Measurable (B r)) (l : ℝ≥0) (r : ℝ≥0) :
    Measurable (scaleBM l B r) :=
  (hBm _).const_mul _

/-- The Bessel process driven by the rescaled Brownian motion is the rescaled Bessel process. -/
theorem ae_besselProc_scale (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) (hc : 0 < c) {l : ℝ≥0} (hl : 0 < l) :
    ∀ᵐ ω ∂P, ∀ t, besselProc c 0 (scaleBM l B) t ω =
      (√(l : ℝ))⁻¹ * besselProc c 0 B (l * t) ω := by
  have hY : ∀ᵐ ω ∂P, IsBesselPath c 0 (fun t => scaleBM l B t ω)
      (fun t => (√(l : ℝ))⁻¹ * besselProc c 0 B (l * t) ω) := by
    filter_upwards [ae_isBesselPath hB hBc hBm hc le_rfl] with ω hω
    exact IsBesselPath.scale hl hω
  filter_upwards [ae_eq_besselProc_of_isBesselPath (isPreBrownianReal_scaleBM hB hl)
    (continuous_scaleBM hBc l) (measurable_scaleBM hBm l) hc le_rfl
    (Y := fun t ω => (√(l : ℝ))⁻¹ * besselProc c 0 B (l * t) ω) hY] with ω hω
  exact fun t => (hω t).symm

/-! ## Events of a zero before a time -/

/-- The event that the path `Z ω` vanishes at some time in `(0, δ)`. -/
def zeroBefore (Z : Ω → ℝ≥0 → ℝ) (δ : ℝ) : Set Ω :=
  {ω | ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ Z ω t = 0}

theorem zeroBefore_mono (Z : Ω → ℝ≥0 → ℝ) {δ δ' : ℝ} (h : δ ≤ δ') :
    zeroBefore Z δ ⊆ zeroBefore Z δ' := by
  rintro ω ⟨t, ht, htδ, hz⟩
  exact ⟨t, ht, htδ.trans_le h, hz⟩

/-- A monotone family of events with constant probability whose union is almost everything has
probability one at every positive scale. -/
theorem ae_forall_of_scale [IsProbabilityMeasure P] (A : ℝ → Set Ω)
    (hmono : ∀ δ δ' : ℝ, 0 < δ → δ ≤ δ' → A δ ⊆ A δ')
    (hmeas : ∀ δ : ℝ, 0 < δ → NullMeasurableSet (A δ) P)
    (hscale : ∀ δ : ℝ, 0 < δ → P (A δ) = P (A 1))
    (hev : ∀ᵐ ω ∂P, ∃ δ : ℝ, 0 < δ ∧ ω ∈ A δ) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ω ∈ A δ := by
  set U : ℕ → Set Ω := fun n => A ((n : ℝ) + 1) with hUdef
  have hU : Monotone U := fun n m hnm =>
    hmono _ _ (by positivity) (by
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      linarith)
  have hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ n, U n := by
    filter_upwards [hev] with ω ⟨δ, hδ, hω⟩
    obtain ⟨n, hn⟩ := exists_nat_ge δ
    exact mem_iUnion.2 ⟨n, hmono δ _ hδ (by linarith) hω⟩
  have h0 : P (⋃ n, U n)ᶜ = 0 := mem_ae_iff.1 hcover
  have hfull : P (⋃ n, U n) = 1 := by
    apply le_antisymm prob_le_one
    calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
      _ ≤ P (⋃ n, U n) + P (⋃ n, U n)ᶜ := measure_univ_le_add_compl _
      _ = P (⋃ n, U n) := by rw [h0, add_zero]
  have hp : P (A 1) = 1 := by
    rw [← hfull, hU.measure_iUnion]
    refine le_antisymm (le_iSup_of_le 0 ?_) (iSup_le fun n => (hscale _ (by positivity)).le)
    show P (A 1) ≤ P (A (((0 : ℕ) : ℝ) + 1))
    norm_num
  have hA : ∀ δ : ℝ, 0 < δ → ∀ᵐ ω ∂P, ω ∈ A δ := fun δ hδ =>
    mem_ae_iff.2 ((prob_compl_eq_zero_iff₀ (hmeas δ hδ)).2 ((hscale δ hδ).trans hp))
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, ω ∈ A (1 / ((n : ℝ) + 1)) :=
    ae_all_iff.2 fun n => hA _ (by positivity)
  filter_upwards [hall] with ω hω δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  exact hmono _ _ (by positivity) hn.le (hω n)

/-- Returns to `0` at arbitrarily small times, from scale invariance, measurability and one
return at a positive time. -/
theorem ae_zero_early_of_scale [IsProbabilityMeasure P] (Z : Ω → ℝ≥0 → ℝ)
    (hmeas : ∀ δ : ℝ, 0 < δ → NullMeasurableSet (zeroBefore Z δ) P)
    (hscale : ∀ δ : ℝ, 0 < δ → P (zeroBefore Z δ) = P (zeroBefore Z 1))
    (hev : ∀ᵐ ω ∂P, ∃ t : ℝ≥0, 0 < t ∧ Z ω t = 0) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ Z ω t = 0 := by
  refine ae_forall_of_scale (zeroBefore Z) (fun δ δ' _ h => zeroBefore_mono Z h) hmeas hscale ?_
  filter_upwards [hev] with ω ⟨t, ht, hz⟩
  exact ⟨(t : ℝ) + 1, by positivity, t, ht, by linarith, hz⟩

/-- The Bessel process driven by `B`, as a random path. -/
def besselZ (c : ℝ) (B : ℝ≥0 → Ω → ℝ) : Ω → ℝ≥0 → ℝ := fun ω t => besselProc c 0 B t ω

/-- Rescaling the Brownian motion rescales the zero events. -/
theorem measure_zeroBefore_scaleBM (hB : IsPreBrownianReal B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ r, Measurable (B r)) (hc : 0 < c) {l : ℝ≥0}
    (hl : 0 < l) (δ : ℝ) :
    P (zeroBefore (besselZ c (scaleBM l B)) δ) = P (zeroBefore (besselZ c B) (l * δ)) := by
  refine measure_congr ?_
  filter_upwards [ae_besselProc_scale hB hBc hBm hc hl] with ω hω
  show (∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ besselProc c 0 (scaleBM l B) t ω = 0) =
    ∃ u : ℝ≥0, 0 < u ∧ (u : ℝ) < l * δ ∧ besselProc c 0 B u ω = 0
  simp only [hω]
  exact propext (exists_zero_scale_iff (X := fun u => besselProc c 0 B u ω) hl δ)

/-- **(2b) from the law of Brownian motion and one return**: a Bessel process from `0` returns to
`0` at arbitrarily small times, provided the probability of a zero before `δ` depends only on the
law of the driving Brownian motion (`hlaw`, used for the rescaled motion), the zero events are
null-measurable and the process returns to `0` at some positive time almost surely. -/
theorem ae_zero_early_of [IsProbabilityMeasure P] (hB : IsPreBrownianReal B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ r, Measurable (B r)) (hc : 0 < c)
    (hlaw : ∀ l : ℝ≥0, 0 < l →
      P (zeroBefore (besselZ c (scaleBM l B)) 1) = P (zeroBefore (besselZ c B) 1))
    (hmeas : ∀ δ : ℝ, 0 < δ → NullMeasurableSet (zeroBefore (besselZ c B) δ) P)
    (hrec : ∀ᵐ ω ∂P, ∃ t : ℝ≥0, 0 < t ∧ besselProc c 0 B t ω = 0) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ besselProc c 0 B t ω = 0 := by
  refine ae_zero_early_of_scale (besselZ c B) hmeas (fun δ hδ => ?_) hrec
  have hl : (0 : ℝ≥0) < δ.toNNReal := Real.toNNReal_pos.2 hδ
  have h1 := measure_zeroBefore_scaleBM hB hBc hBm hc hl 1
  rw [Real.coe_toNNReal δ hδ.le, mul_one] at h1
  rw [← h1, hlaw _ hl]

/-! ## Measurability of the zero events -/

/-- Left end of the `m`-th compact time window `[lo δ m, δ - lo δ m]` inside `(0, δ)`. -/
def lo (δ : ℝ) (m : ℕ) : ℝ := δ / ((m : ℝ) + 2)

theorem lo_pos {δ : ℝ} (hδ : 0 < δ) (m : ℕ) : 0 < lo δ m := by
  unfold lo
  positivity

/-- A countable description of a zero in `(0, δ)`, through rational times. -/
def zeroBeforeQ (Z : Ω → ℝ≥0 → ℝ) (δ : ℝ) : Set Ω :=
  ⋃ m : ℕ, ⋂ n : ℕ, ⋃ q : ℚ, {ω | (lo δ m ≤ (q : ℝ) ∧ (q : ℝ) ≤ δ - lo δ m) ∧
    Z ω ((q : ℝ).toNNReal) < 1 / ((n : ℝ) + 1)}

theorem measurableSet_zeroBeforeQ {Z : Ω → ℝ≥0 → ℝ} (hZ : ∀ t, Measurable fun ω => Z ω t)
    (δ : ℝ) : MeasurableSet (zeroBeforeQ Z δ) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
    (MeasurableSet.const _).inter (measurableSet_lt (hZ _) measurable_const)

omit [MeasurableSpace Ω] in
theorem mem_zeroBeforeQ_of {Z : Ω → ℝ≥0 → ℝ} {ω : Ω} {δ : ℝ} (hc : Continuous (Z ω))
    (h : ω ∈ zeroBefore Z δ) : ω ∈ zeroBeforeQ Z δ := by
  obtain ⟨t, ht, htδ, hz⟩ := h
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have he : 0 < min (t : ℝ) (δ - t) := lt_min ht' (by linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (δ / min (t : ℝ) (δ - t))
  have hlo : lo δ m < min (t : ℝ) (δ - t) := by
    have h1 : δ < m * min (t : ℝ) (δ - t) := (div_lt_iff₀ he).1 hm
    unfold lo
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hlo1 : lo δ m < t := lt_of_lt_of_le hlo (min_le_left _ _)
  have hlo2 : lo δ m < δ - t := lt_of_lt_of_le hlo (min_le_right _ _)
  refine mem_iUnion.2 ⟨m, mem_iInter.2 fun n => ?_⟩
  have hg : Continuous fun s : ℝ => Z ω s.toNNReal := hc.comp continuous_real_toNNReal
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hgt : Z ω ((t : ℝ).toNNReal) < 1 / ((n : ℝ) + 1) := by
    rw [Real.toNNReal_coe, hz]
    exact hn
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
    ((hg.tendsto (t : ℝ)).eventually (gt_mem_nhds hgt))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (lo δ m) ((t : ℝ) - η) <
      min (δ - lo δ m) ((t : ℝ) + η) from
    max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
  have hq1' := max_lt_iff.1 hq1
  have hq2' := lt_min_iff.1 hq2
  have hd : dist (q : ℝ) t < η := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact mem_iUnion.2 ⟨q, show ((lo δ m ≤ (q : ℝ) ∧ (q : ℝ) ≤ δ - lo δ m) ∧
    Z ω ((q : ℝ).toNNReal) < 1 / ((n : ℝ) + 1)) from ⟨⟨hq1'.1.le, hq2'.1.le⟩, hball hd⟩⟩

omit [MeasurableSpace Ω] in
theorem mem_zeroBefore_of {Z : Ω → ℝ≥0 → ℝ} {ω : Ω} {δ : ℝ} (hδ : 0 < δ)
    (hc : Continuous (Z ω)) (hnn : ∀ t, 0 ≤ Z ω t) (h : ω ∈ zeroBeforeQ Z δ) :
    ω ∈ zeroBefore Z δ := by
  obtain ⟨m, hm⟩ := mem_iUnion.1 h
  have hm' : ∀ n : ℕ, ∃ q : ℚ, (lo δ m ≤ (q : ℝ) ∧ (q : ℝ) ≤ δ - lo δ m) ∧
      Z ω ((q : ℝ).toNNReal) < 1 / ((n : ℝ) + 1) :=
    fun n => mem_iUnion.1 (mem_iInter.1 hm n)
  choose q hqI hqZ using hm'
  have hg : Continuous fun s : ℝ => Z ω s.toNNReal := hc.comp continuous_real_toNNReal
  obtain ⟨t, htI, φ, hφ, hlim⟩ := (isCompact_Icc (a := lo δ m) (b := δ - lo δ m)).tendsto_subseq
    (x := fun n => (q n : ℝ)) (fun n => hqI n)
  have h1 : Tendsto (fun n => Z ω ((q (φ n) : ℝ).toNNReal)) atTop (𝓝 (Z ω t.toNNReal)) :=
    (hg.tendsto t).comp hlim
  have h2 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hle : Z ω t.toNNReal ≤ 0 := le_of_tendsto_of_tendsto' h1 h2 fun n => (hqZ (φ n)).le
  have hgt : Z ω t.toNNReal = 0 := le_antisymm hle (hnn _)
  have hlo := lo_pos hδ m
  have ht0 : 0 < t := lt_of_lt_of_le hlo htI.1
  have htδ : t < δ := lt_of_le_of_lt htI.2 (by linarith)
  refine ⟨t.toNNReal, Real.toNNReal_pos.2 ht0, ?_, hgt⟩
  rw [Real.coe_toNNReal t ht0.le]
  exact htδ

/-- The zero events of an almost surely continuous nonnegative process are null-measurable. -/
theorem nullMeasurableSet_zeroBefore {Z : Ω → ℝ≥0 → ℝ} (hZ : ∀ t, Measurable fun ω => Z ω t)
    (hcont : ∀ᵐ ω ∂P, Continuous (Z ω) ∧ ∀ t, 0 ≤ Z ω t) {δ : ℝ} (hδ : 0 < δ) :
    NullMeasurableSet (zeroBefore Z δ) P := by
  refine (measurableSet_zeroBeforeQ hZ δ).nullMeasurableSet.congr ?_
  filter_upwards [hcont] with ω hω
  exact propext ⟨mem_zeroBefore_of hδ hω.1 hω.2, mem_zeroBeforeQ_of hω.1⟩

theorem measurable_besselZ (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ r, Measurable (B r))
    (hc : 0 < c) (t : ℝ≥0) : Measurable fun ω => besselZ c B ω t :=
  (besselProc_measurable (x := 0) (natFilt hBm) (natFilt_adapted hBm) hBc hc t).mono
    ((natFilt hBm).le t) le_rfl

/-- **(2b) from the law of Brownian motion and one return**, with the measurability proved. -/
theorem ae_zero_early (hB : IsPreBrownianReal B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ r, Measurable (B r)) (hc : 0 < c)
    (hlaw : ∀ l : ℝ≥0, 0 < l →
      P (zeroBefore (besselZ c (scaleBM l B)) 1) = P (zeroBefore (besselZ c B) 1))
    (hrec : ∀ᵐ ω ∂P, ∃ t : ℝ≥0, 0 < t ∧ besselProc c 0 B t ω = 0) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ besselProc c 0 B t ω = 0 := by
  haveI := hB.isGaussianProcess.isProbabilityMeasure
  refine ae_zero_early_of hB hBc hBm hc hlaw (fun δ hδ => ?_) hrec
  refine nullMeasurableSet_zeroBefore (measurable_besselZ hBc hBm hc) ?_ hδ
  filter_upwards [ae_isBesselPath hB hBc hBm hc le_rfl] with ω hω
  exact ⟨hω.1, hω.2.1⟩

/-! ## The law of the zero events depends only on the law of the Brownian motion -/

omit [MeasurableSpace Ω] in
/-- The path of `B` as a continuous map. -/
def toC (B : ℝ≥0 → Ω → ℝ) (hBc : ∀ ω, Continuous (B · ω)) (ω : Ω) : C(ℝ≥0, ℝ) :=
  ⟨fun t => B t ω, hBc ω⟩

theorem measurable_toC (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ r, Measurable (B r)) :
    Measurable (toC B hBc) :=
  ContinuousMap.measurable_iff_eval.2 fun t => hBm t

/-- The canonical process on the space of continuous paths. -/
def canon : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t f => f t

theorem continuous_canon (f : C(ℝ≥0, ℝ)) : Continuous (canon · f) := f.continuous

theorem measurable_canon (t : ℝ≥0) : Measurable (canon t) := ContinuousMap.measurable_eval t

theorem measurable_coeC : Measurable (fun f : C(ℝ≥0, ℝ) => (f : ℝ≥0 → ℝ)) :=
  Measurable.of_eval fun t => ContinuousMap.measurable_eval t

theorem measurableSpace_C_eq :
    (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ≥0, ℝ)) =
      MeasurableSpace.comap (fun f : C(ℝ≥0, ℝ) => (f : ℝ≥0 → ℝ)) MeasurableSpace.pi := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  unfold MeasurableSpace.pi
  rw [MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp]
  rfl

/-- Measures on continuous paths are determined by their laws as functions. -/
theorem measure_C_ext {ν₁ ν₂ : Measure C(ℝ≥0, ℝ)}
    (h : ν₁.map (fun f : C(ℝ≥0, ℝ) => (f : ℝ≥0 → ℝ)) =
      ν₂.map (fun f : C(ℝ≥0, ℝ) => (f : ℝ≥0 → ℝ))) : ν₁ = ν₂ := by
  ext S hS
  have hS' : MeasurableSet[MeasurableSpace.comap (fun f : C(ℝ≥0, ℝ) => (f : ℝ≥0 → ℝ))
      MeasurableSpace.pi] S := by
    rw [← measurableSpace_C_eq]
    exact hS
  obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hS'
  rw [← Measure.map_apply measurable_coeC hT, h, Measure.map_apply measurable_coeC hT]

/-- Two pre-Brownian motions have the same law as random functions. -/
theorem map_path_eq {B B' : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hB' : IsPreBrownianReal B' P) (hBm : ∀ r, Measurable (B r))
    (hBm' : ∀ r, Measurable (B' r)) :
    P.map (fun ω => (B · ω)) = P.map (fun ω => (B' · ω)) := by
  haveI := hB.isGaussianProcess.isProbabilityMeasure
  rw [map_eq_iff_forall_finset_map_restrict_eq
    (Measurable.of_eval (f := fun ω t => B t ω) hBm).aemeasurable
    (Measurable.of_eval (f := fun ω t => B' t ω) hBm').aemeasurable]
  intro I
  rw [(hB.hasLaw I).map_eq, (hB'.hasLaw I).map_eq]

/-- Under the law of a pre-Brownian motion with continuous paths, the canonical process is
pre-Brownian. -/
theorem isPreBrownianReal_canon (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) : IsPreBrownianReal canon (P.map (toC B hBc)) := by
  refine ⟨fun I => ?_⟩
  have hm : Measurable (fun f : C(ℝ≥0, ℝ) => I.restrict fun x => canon x f) :=
    (Finset.measurable_restrict I).comp measurable_coeC
  refine ⟨hm.aemeasurable, ?_⟩
  rw [Measure.map_map hm (measurable_toC hBc hBm)]
  exact (hB.hasLaw I).map_eq

/-- The probability of a zero before `δ`, computed on the space of continuous paths. -/
theorem measure_zeroBefore_eq_map (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    P (zeroBefore (besselZ c B) δ) = (P.map (toC B hBc)) (zeroBefore (besselZ c canon) δ) := by
  have hμ : IsPreBrownianReal canon (P.map (toC B hBc)) := isPreBrownianReal_canon hB hBc hBm
  have hnull : NullMeasurableSet (zeroBefore (besselZ c canon) δ) (P.map (toC B hBc)) := by
    refine nullMeasurableSet_zeroBefore (measurable_besselZ continuous_canon measurable_canon hc)
      ?_ hδ
    filter_upwards [ae_isBesselPath hμ continuous_canon measurable_canon hc le_rfl] with f hf
    exact ⟨hf.1, hf.2.1⟩
  rw [Measure.map_apply₀ (measurable_toC hBc hBm).aemeasurable hnull]
  rfl

/-- **Law invariance** (the input `hlaw`): rescaling the Brownian motion does not change the
probability of a zero before time `1`. -/
theorem measure_zeroBefore_scaleBM_eq (hB : IsPreBrownianReal B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ r, Measurable (B r)) (hc : 0 < c) {l : ℝ≥0}
    (hl : 0 < l) :
    P (zeroBefore (besselZ c (scaleBM l B)) 1) = P (zeroBefore (besselZ c B) 1) := by
  have hB' := isPreBrownianReal_scaleBM hB hl
  have hBc' := continuous_scaleBM hBc l
  have hBm' := measurable_scaleBM hBm l
  have heq : P.map (toC (scaleBM l B) hBc') = P.map (toC B hBc) := by
    apply measure_C_ext
    rw [Measure.map_map measurable_coeC (measurable_toC hBc' hBm'),
      Measure.map_map measurable_coeC (measurable_toC hBc hBm)]
    exact map_path_eq hB' hB hBm' hBm
  rw [measure_zeroBefore_eq_map hB' hBc' hBm' hc one_pos,
    measure_zeroBefore_eq_map hB hBc hBm hc one_pos, heq]

/-- **(2b) from one return**: a Bessel process of drift `c > 0` from `0` which returns to `0` at
some positive time almost surely returns to `0` at arbitrarily small times almost surely. -/
theorem ae_zero_early_of_rec (hB : IsPreBrownianReal B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ r, Measurable (B r)) (hc : 0 < c)
    (hrec : ∀ᵐ ω ∂P, ∃ t : ℝ≥0, 0 < t ∧ besselProc c 0 B t ω = 0) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ besselProc c 0 B t ω = 0 :=
  ae_zero_early hB hBc hBm hc (fun _ hl => measure_zeroBefore_scaleBM_eq hB hBc hBm hc hl) hrec

end IGBlueprint.Lib.BesselHit
