import IGBlueprint.Lib.BoundaryPointFlow
import IGBlueprint.Lib.ExtMillerWuMart
import IGBlueprint.Lib.ExtMillerWuIto
import InteractingSLE.Spec.Sec2.T24BrPullback
import InteractingSLE.Spec.ZhanGT4.A1DualComap
import InteractingSLE.Spec.ZhanGT4.A1AsmG0

/-!
# A fixed boundary point: the estimate

`g'(y)^a (g(y) - W)^{s/κ} (g(y) - g(0⁺))^{s r1/(2κ)}` with `s = κ - 8 - 2 (r1 + ry)` is a local
martingale under `SLE_κ(r1, ry)`. At a time when `x` has just been swallowed it is at least
`(y - x)^(-a)`, and it starts at `y^(-a)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.Ito InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.ExtMillerWu
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.BoundaryPoint

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- A process set to zero from the lifetime on. -/
def mask (τ : Ω → ℝ≥0∞) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if (t : ℝ≥0∞) < τ ω then X t ω else 0

theorem measurable_mask {τ : Ω → ℝ≥0∞} {X : ℝ≥0 → Ω → ℝ}
    (hτ : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < τ ω}) (hX : AdaptedBefore 𝓕 τ X)
    (t : ℝ≥0) : Measurable[𝓕 t] (mask τ X t) := by
  intro A hA
  have : mask τ X t ⁻¹' A = {ω | (t : ℝ≥0∞) < τ ω ∧ X t ω ∈ A} ∪
      ({ω | (t : ℝ≥0∞) < τ ω}ᶜ ∩ {_ω | (0 : ℝ) ∈ A}) := by
    ext ω
    by_cases h : (t : ℝ≥0∞) < τ ω <;> simp [mask, h]
  rw [this]
  exact (hX t A hA).union ((hτ t).compl.inter (MeasurableSet.const _))

/-- `{s < τ}` is progressive. -/
theorem measurable_before {τ : Ω → ℝ≥0∞}
    (hτ : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < τ ω}) (i : ℝ≥0) :
    MeasurableSet[@Prod.instMeasurableSpace (Iic i) Ω _ (𝓕 i)]
      {p : Iic i × Ω | ((p.1 : ℝ≥0) : ℝ≥0∞) < τ p.2} := by
  letI : MeasurableSpace Ω := 𝓕 i
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have e : {p : Iic i × Ω | ((p.1 : ℝ≥0) : ℝ≥0∞) < τ p.2} =
      (⋃ r ∈ D ∩ Iic i, {p : Iic i × Ω | (p.1 : ℝ≥0) < r ∧ (r : ℝ≥0∞) < τ p.2}) ∪
        {p : Iic i × Ω | (p.1 : ℝ≥0) = i ∧ (i : ℝ≥0∞) < τ p.2} := by
    ext ⟨⟨s, hs⟩, ω⟩
    simp only [mem_setOf_eq, mem_union, mem_iUnion, exists_prop]
    constructor
    · intro h
      rcases (mem_Iic.1 hs).eq_or_lt with h1 | h1
      · exact Or.inr ⟨h1, h1 ▸ h⟩
      · have : (s : ℝ≥0∞) < min (τ ω) i := lt_min h (ENNReal.coe_lt_coe.2 h1)
        obtain ⟨r0, hr0, hr0'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 this
        obtain ⟨r, hrD, hr⟩ := hDd.exists_between (ENNReal.coe_lt_coe.1 hr0)
        have hrt : (r : ℝ≥0∞) < min (τ ω) i := (ENNReal.coe_lt_coe.2 hr.2).trans hr0'
        exact Or.inl ⟨r, ⟨hrD, (ENNReal.coe_lt_coe.1 (hrt.trans_le (min_le_right _ _))).le⟩,
          hr.1, hrt.trans_le (min_le_left _ _)⟩
    · rintro (⟨r, -, h1, h2⟩ | ⟨h1, h2⟩)
      · exact (ENNReal.coe_lt_coe.2 h1).trans h2
      · rw [h1]; exact h2
  rw [e]
  have h1 : Measurable fun p : Iic i × Ω => (p.1 : ℝ≥0) := measurable_subtype_coe.comp measurable_fst
  refine MeasurableSet.union (MeasurableSet.biUnion (hDc.mono inter_subset_left) fun r hr => ?_) ?_
  · exact (measurableSet_lt h1 measurable_const).inter (measurable_snd (𝓕.mono hr.2 _ (hτ r)))
  · exact (measurableSet_eq_fun h1 measurable_const).inter (measurable_snd (hτ i))

set_option maxHeartbeats 800000 in
theorem progressive_mask {τ : Ω → ℝ≥0∞} {X : ℝ≥0 → Ω → ℝ}
    (hτ : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < τ ω}) (hX : AdaptedBefore 𝓕 τ X)
    (hc : ∀ ω, ContinuousOn (X · ω) {t : ℝ≥0 | (t : ℝ≥0∞) < τ ω}) :
    IsStronglyProgressive 𝓕 (mask τ X) := by
  intro i
  have hbef := measurable_before hτ i
  letI : MeasurableSpace Ω := 𝓕 i
  set d : ℕ → ℝ≥0 → ℝ≥0 := fun n s => (⌊s * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n with hd
  have hdle : ∀ n s, d n s ≤ s := fun n s => by
    rw [hd]
    exact (div_le_iff₀ (by positivity)).2 (Nat.floor_le zero_le)
  have hdlim : ∀ s : ℝ≥0, Tendsto (fun n => d n s) atTop (𝓝 s) := fun s => by
    rw [← NNReal.tendsto_coe]
    have := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (s : ℝ)) s.coe_nonneg).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, hd, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_ofNat]
    exact rfl
  set g : ℕ → Iic i × Ω → ℝ := fun n p =>
    if ((p.1 : ℝ≥0) : ℝ≥0∞) < τ p.2 then mask τ X (min (d n p.1) i) p.2 else 0 with hg
  have hgm : ∀ n, Measurable (g n) := fun n => by
    have hF : Measurable fun q : ℕ × Ω => mask τ X (min ((q.1 : ℝ≥0) / 2 ^ n) i) q.2 :=
      measurable_from_prod_countable_right fun k =>
        show Measurable (mask τ X (min ((k : ℝ≥0) / 2 ^ n) i)) from
          (measurable_mask (mΩ := mΩ) hτ hX (min ((k : ℝ≥0) / 2 ^ n) i)).mono
            (𝓕.mono (min_le_right _ _)) le_rfl
    have hk : Measurable fun p : Iic i × Ω => (⌊(p.1 : ℝ≥0) * 2 ^ n⌋₊, p.2) :=
      (Nat.measurable_floor.comp
        ((measurable_subtype_coe.comp measurable_fst).mul_const _)).prodMk measurable_snd
    have ek : g n = fun p : Iic i × Ω => if ((p.1 : ℝ≥0) : ℝ≥0∞) < τ p.2 then
        (fun q : ℕ × Ω => mask τ X (min ((q.1 : ℝ≥0) / 2 ^ n) i) q.2)
          (⌊(p.1 : ℝ≥0) * 2 ^ n⌋₊, p.2) else 0 := by
      simp only [hg, hd]
    rw [ek]
    exact Measurable.ite hbef (hF.comp hk) measurable_const
  refine stronglyMeasurable_of_tendsto atTop (fun n => (hgm n).stronglyMeasurable)
    (tendsto_pi_nhds.2 fun p => ?_)
  obtain ⟨⟨s, hs⟩, ω⟩ := p
  show Tendsto (fun n => g n (⟨s, hs⟩, ω)) atTop (𝓝 (mask τ X s ω))
  by_cases h : (s : ℝ≥0∞) < τ ω
  · have hlt : ∀ n, ((d n s : ℝ≥0) : ℝ≥0∞) < τ ω := fun n =>
      (ENNReal.coe_le_coe.2 (hdle n s)).trans_lt h
    have e : ∀ n, g n (⟨s, hs⟩, ω) = X (d n s) ω := fun n => by
      simp only [hg, if_pos h, min_eq_left ((hdle n s).trans hs), mask, if_pos (hlt n)]
    simp only [e, mask, if_pos h]
    exact (hc ω s h).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hdlim s, Eventually.of_forall hlt⟩)
  · have e : ∀ n, g n (⟨s, hs⟩, ω) = 0 := fun n => by simp only [hg, if_neg h]
    simp only [e, mask, if_neg h]
    exact tendsto_const_nhds

theorem ii_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (v : E) :
    IntervalIntegrable (fun s => f s • v) volume a b :=
  ⟨Integrable.smul_const hf.1 v, Integrable.smul_const hf.2 v⟩

/-- The evolution, with the path properties at every sample point. -/
structure Good (κ r1 ry y : ℝ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin 0 → ℝ≥0 → Ω → ℝ) (VR : Fin 2 → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) :
    Prop where
  bm : IsFilteredBrownianReal 𝓕 B P
  Bc : ∀ ω, Continuous (B · ω)
  B0 : ∀ ω, B 0 ω = 0
  aW : AdaptedBefore 𝓕 ζ W
  aV : ∀ i, AdaptedBefore 𝓕 ζ (VR i)
  path : ∀ ω, IsIntegratedSLEPath κ ![] ![0, y] ![] ![r1, ry] (W · ω) (fun i t => VL i t ω)
    (fun i t => VR i t ω) (B · ω) (ζ ω)

/-- What one sample path satisfies up to a time before the lifetime. -/
structure Facts (r1 ry y k t : ℝ) (w u z b : ℝ → ℝ) : Prop where
  uc : ContinuousOn u (Icc 0 t)
  zc : ContinuousOn z (Icc 0 t)
  u0 : ∀ r ∈ Icc 0 t, 0 ≤ u r
  uz : ∀ r ∈ Icc 0 t, u r ≤ z r
  iu : IntervalIntegrable (fun s => (u s)⁻¹) volume 0 t
  iz : IntervalIntegrable (fun s => (z s)⁻¹) volume 0 t
  ue : ∀ r ∈ Icc 0 t, u r = (∫ s in (0 : ℝ)..r, 2 / u s) - w r
  ze : ∀ r ∈ Icc 0 t, z r = y - w r + ∫ s in (0 : ℝ)..r, 2 / z s
  we : ∀ r ∈ Icc 0 t, w r = k * b r - r1 * (∫ s in (0 : ℝ)..r, (u s)⁻¹) -
    ry * ∫ s in (0 : ℝ)..r, (z s)⁻¹
  ne : ∀ᵐ s, s ∈ Ioc 0 t → u s ≠ 0

variable {κ r1 ry y x : ℝ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin 0 → ℝ≥0 → Ω → ℝ}
  {VR : Fin 2 → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

/-- The distance to the image of `0⁺`. -/
def U (W : ℝ≥0 → Ω → ℝ) (VR : Fin 2 → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) : ℝ≥0 → Ω → ℝ :=
  mask ζ fun t ω => VR 0 t ω - W t ω

/-- The distance to the image of `y`. -/
def Z (W : ℝ≥0 → Ω → ℝ) (VR : Fin 2 → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) : ℝ≥0 → Ω → ℝ :=
  mask ζ fun t ω => VR 1 t ω - W t ω

namespace Good

variable (h : Good κ r1 ry y P 𝓕 W VL VR B ζ)

include h

theorem before (t : ℝ≥0) : MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ζ ω} := by
  simpa using h.aW t univ MeasurableSet.univ

theorem adapted_sub (i : Fin 2) : AdaptedBefore 𝓕 ζ (fun t ω => VR i t ω - W t ω) := by
  intro t A hA
  have h1 := measurable_mask h.before (h.aV i) t
  have h2 := measurable_mask h.before h.aW t
  have : {ω | (t : ℝ≥0∞) < ζ ω ∧ VR i t ω - W t ω ∈ A} = {ω | (t : ℝ≥0∞) < ζ ω} ∩
      (fun ω => mask ζ (VR i) t ω - mask ζ W t ω) ⁻¹' A := by
    ext ω
    by_cases hω : (t : ℝ≥0∞) < ζ ω <;> simp [mask, hω]
  rw [this]
  exact (h.before t).inter (h1.sub h2 hA)

theorem cont_sub (i : Fin 2) (ω : Ω) :
    ContinuousOn (fun t => VR i t ω - W t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} := by
  obtain ⟨-, -, -, hcw, -, hcv, -⟩ := h.path ω
  exact (hcv i).sub hcw

theorem progU : IsStronglyProgressive 𝓕 (U W VR ζ) :=
  progressive_mask h.before (h.adapted_sub 0) (h.cont_sub 0)

theorem progZ : IsStronglyProgressive 𝓕 (Z W VR ζ) :=
  progressive_mask h.before (h.adapted_sub 1) (h.cont_sub 1)

theorem facts (ω : Ω) {t : ℝ} (ht : 0 ≤ t) (htζ : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ ω) :
    Facts r1 ry y (√κ) t (fun s => W s.toNNReal ω) (fun s => U W VR ζ s.toNNReal ω)
      (fun s => Z W VR ζ s.toNNReal ω) (fun s => B s.toNNReal ω) := by
  obtain ⟨-, -, -, hcw, -, hcv, -, -, hwle, hmono, -, hiR, hweq, -, hvR, -, hcol, -⟩ := h.path ω
  have hlt : ∀ r ∈ Icc 0 t, ((r.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ ω := fun r hr =>
    (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hr.2)).trans_lt htζ
  have hr' : ∀ r ∈ Icc (0 : ℝ) t, ((r.toNNReal : ℝ≥0) : ℝ) = r := fun r hr =>
    Real.coe_toNNReal r hr.1
  have eu : ∀ r ∈ Icc 0 t, U W VR ζ r.toNNReal ω = VR 0 r.toNNReal ω - W r.toNNReal ω :=
    fun r hr => if_pos (hlt r hr)
  have ez : ∀ r ∈ Icc 0 t, Z W VR ζ r.toNNReal ω = VR 1 r.toNNReal ω - W r.toNNReal ω :=
    fun r hr => if_pos (hlt r hr)
  have hsub : ∀ r ∈ Icc 0 t, uIcc 0 r ⊆ Icc 0 t := fun r hr => by
    rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
  have hmaps : MapsTo Real.toNNReal (Icc 0 t) {s : ℝ≥0 | (s : ℝ≥0∞) < ζ ω} := fun r hr => hlt r hr
  have hci : ∀ i, ContinuousOn (fun s : ℝ => VR i s.toNNReal ω - W s.toNNReal ω) (Icc 0 t) :=
    fun i => ((hcv i).sub hcw).comp continuous_real_toNNReal.continuousOn hmaps
  have ht' : t ∈ Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  -- the integrals of the inverse distances
  have hint : ∀ (i : Fin 2) (f : ℝ → ℝ),
      (∀ r ∈ Icc 0 t, f r = VR i r.toNNReal ω - W r.toNNReal ω) →
      ∀ r ∈ Icc 0 t, IntervalIntegrable (fun s => (f s)⁻¹) volume 0 r ∧
        (∫ s in (0 : ℝ)..r, (W s.toNNReal ω - VR i s.toNNReal ω)⁻¹) =
          -∫ s in (0 : ℝ)..r, (f s)⁻¹ := by
    intro i f hf r hr
    have e : EqOn (fun s => (W s.toNNReal ω - VR i s.toNNReal ω)⁻¹) (fun s => -(f s)⁻¹)
        (uIcc 0 r) := fun s hs => by
      simp only
      rw [hf s (hsub r hr hs), ← inv_neg, neg_sub]
    constructor
    · have h1 := hiR r.toNNReal (hlt r hr) i
      rw [hr' r hr] at h1
      have h2 := (h1.congr (e.mono uIoc_subset_uIcc)).neg
      exact h2.congr fun s _ => by simp
    · rw [intervalIntegral.integral_congr e, intervalIntegral.integral_neg]
  have hiu := fun r hr => hint 0 (fun s => U W VR ζ s.toNNReal ω) eu r hr
  have hiz := fun r hr => hint 1 (fun s => Z W VR ζ s.toNNReal ω) ez r hr
  have hv : ∀ (i : Fin 2) (f : ℝ → ℝ),
      (∀ r ∈ Icc 0 t, f r = VR i r.toNNReal ω - W r.toNNReal ω) →
      ∀ r ∈ Icc 0 t, f r = (![0, y] : Fin 2 → ℝ) i + (∫ s in (0 : ℝ)..r, 2 / f s) -
        W r.toNNReal ω := by
    intro i f hf r hr
    have h1 : VR i r.toNNReal ω = (![0, y] : Fin 2 → ℝ) i +
        ∫ s in (0 : ℝ)..r, 2 / (VR i s.toNNReal ω - W s.toNNReal ω) := by
      have h2 := hvR r.toNNReal (hlt r hr) i
      rw [hr' r hr] at h2
      exact h2
    rw [hf r hr, h1]
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    show 2 / (VR i s.toNNReal ω - W s.toNNReal ω) = 2 / f s
    rw [hf s (hsub r hr hs)]
  refine ⟨(hci 0).congr eu, (hci 1).congr ez, fun r hr => ?_, fun r hr => ?_, (hiu t ht').1,
    (hiz t ht').1, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, ?_⟩
  · show 0 ≤ U W VR ζ r.toNNReal ω
    rw [eu r hr]; exact sub_nonneg.2 (hwle _ (hlt r hr) 0)
  · show U W VR ζ r.toNNReal ω ≤ Z W VR ζ r.toNNReal ω
    rw [eu r hr, ez r hr]
    exact sub_le_sub_right (hmono _ (hlt r hr) (show (0 : Fin 2) ≤ 1 by decide)) _
  · simpa using hv 0 (fun s => U W VR ζ s.toNNReal ω) eu r hr
  · have := hv 1 (fun s => Z W VR ζ s.toNNReal ω) ez r hr
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    show Z W VR ζ r.toNNReal ω = _
    rw [this]; ring
  · have h1 := hweq r.toNNReal (hlt r hr)
    rw [hr' r hr] at h1
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul] at h1
    show W r.toNNReal ω = _
    rw [h1, (hiu r hr).2, (hiz r hr).2]
    ring
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hcol 0)] with s hs hsI hu
    have hsI' : s ∈ Icc 0 t := Ioc_subset_Icc_self hsI
    refine hs ⟨hsI.1.le, hlt s hsI', ?_⟩
    have h1 : U W VR ζ s.toNNReal ω = 0 := hu
    rw [eu s hsI', sub_eq_zero] at h1
    exact h1.symm

end Good

/-- **A swallowing of `x` before `y`** passes through a time where `u` vanishes and `z - u` is small. -/
theorem exists_time {r1 ry y k t x : ℝ} {w u z b : ℝ → ℝ} (F : Facts r1 ry y k t w u z b)
    (ht : 0 ≤ t) (hx : 0 < x) (hxy : x < y) (hwc : ContinuousOn w (Icc 0 t)) (hw0 : w 0 = 0)
    (hy : Alive w y t) (hnx : ¬ Alive w x t) :
    ∃ τ ∈ Icc 0 t, ∃ m > 0, ∃ d > 0, u τ ≤ 0 ∧
      z τ - u τ ≤ (y - x) * Real.exp (-∫ s in (0 : ℝ)..τ, 2 / z s ^ 2) ∧
      (∀ r ∈ Icc 0 t, m ≤ z r) ∧ ∀ r ∈ Icc 0 τ, d ≤ z r - u r := by
  have hy0 : 0 < y := hx.trans hxy
  have h00 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  -- extend the driver continuously
  set w' : ℝ → ℝ := IccExtend ht (restrict (Icc 0 t) w) with hw'
  have hw'c : Continuous w' := (continuousOn_iff_continuous_restrict.1 hwc).Icc_extend'
  have hww : ∀ r ∈ Icc 0 t, w' r = w r := fun r hr => by
    rw [hw', IccExtend_of_mem ht _ hr]; rfl
  have hcongr : ∀ (p v : ℝ) (X : ℝ → ℝ), v ≤ t → (IsPosSol w p v X ↔ IsPosSol w' p v X) := by
    intro p v X hv
    refine and_congr_right fun _ => forall₂_congr fun s hs => ?_
    rw [hww s ⟨hs.1, hs.2.trans hv⟩]
  have hy' : Alive w' y t := by
    obtain ⟨X, hX⟩ := hy
    exact ⟨X, (hcongr y t X le_rfl).1 hX⟩
  have hnx' : ¬ Alive w' x t := fun ⟨X, hX⟩ => hnx ⟨X, (hcongr x t X le_rfl).2 hX⟩
  have hz0 : z 0 = y := by
    rw [F.ze 0 h00, intervalIntegral.integral_same, hw0]; ring
  have hu00 : u 0 = 0 := by
    rw [F.ue 0 h00, intervalIntegral.integral_same, hw0]; ring
  have hzpos : ∀ r ∈ Icc 0 t, 0 < z r :=
    pos_of_alive hw'c ht hy' F.zc hz0 hy0 fun r hr => by rw [hww r hr]; exact F.ze r hr
  obtain ⟨a1, ha1, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht) F.zc
  obtain ⟨a2, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht) F.zc
  obtain ⟨a3, -, hmaxw⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht) hwc
  set m := z a1 with hm
  have hm0 : 0 < m := hzpos a1 ha1
  set K := (z a2 - x + w a3) / m with hK
  set d := min ((y - x) * Real.exp (-K)) y with hd
  have hd0 : 0 < d := lt_min (mul_pos (sub_pos.2 hxy) (Real.exp_pos _)) hy0
  -- the estimates while `x` is alive
  have halive : ∀ v ∈ Icc 0 t, Alive w' x v → ∀ r ∈ Icc 0 v,
      u r ≤ cflow w' x r ∧ d ≤ z r - u r ∧
        z r - cflow w' x r ≤ (y - x) * Real.exp (-∫ s in (0 : ℝ)..r, 2 / z s ^ 2) := by
    intro v hv hxa r hr
    have hsub : Icc 0 v ⊆ Icc 0 t := Icc_subset_Icc_right hv.2
    have hX := hxa.isPosSol hw'c
    obtain ⟨c1, c2⟩ := compare (w := w') (u := u) (z := z) hv.1 hx hxy hX (F.uc.mono hsub)
      (F.zc.mono hsub) (fun q hq => F.u0 q (hsub hq)) (fun q hq => hzpos q (hsub hq))
      (F.iu.mono_set (by rw [uIcc_of_le hv.1, uIcc_of_le ht]; exact hsub))
      (fun q hq => by rw [hww q (hsub hq)]; exact F.ue q (hsub hq))
      (fun q hq => by rw [hww q (hsub hq)]; exact F.ze q (hsub hq))
    obtain ⟨d1, d2, d3⟩ := c2 r hr
    refine ⟨c1 r hr, ?_, d3⟩
    have hrt := hsub hr
    have hru : uIcc 0 r ⊆ Icc 0 v := by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
    have hX0 : ∀ q ∈ Icc 0 v, 0 < cflow w' x q := fun q hq => (hX.2 q hq).1
    have hiX : IntervalIntegrable (fun s => 2 / cflow w' x s) volume 0 r :=
      ((continuousOn_const.div hX.1 fun q hq => (hX0 q hq).ne').mono hru).intervalIntegrable
    have hizX : IntervalIntegrable (fun s => 2 / (z s * cflow w' x s)) volume 0 r :=
      ((continuousOn_const.div ((F.zc.mono hsub).mul hX.1) fun q hq =>
        (mul_pos (hzpos q (hsub hq)) (hX0 q hq)).ne').mono hru).intervalIntegrable
    have h1 : ∫ s in (0 : ℝ)..r, 2 / (z s * cflow w' x s) ≤
        ∫ s in (0 : ℝ)..r, m⁻¹ * (2 / cflow w' x s) := by
      refine intervalIntegral.integral_mono_on hr.1 hizX (hiX.const_mul _) fun s hs => ?_
      have hsv : s ∈ Icc 0 v := ⟨hs.1, hs.2.trans hr.2⟩
      have hmz : m ≤ z s := hmin (hsub hsv)
      have hXs := hX0 s hsv
      have e : m⁻¹ * (2 / cflow w' x s) = 2 / (m * cflow w' x s) := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_left zero_le_two (mul_pos hm0 hXs)
        (mul_le_mul_of_nonneg_right hmz hXs.le)
    have h2 : ∫ s in (0 : ℝ)..r, 2 / cflow w' x s = cflow w' x r - x + w r := by
      have := (hX.2 r hr).2
      rw [hww r hrt] at this
      linarith
    have h3 : ∫ s in (0 : ℝ)..r, 2 / (z s * cflow w' x s) ≤ K := by
      refine h1.trans ?_
      rw [intervalIntegral.integral_const_mul, h2, hK, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hm0.le)
      have h4 : z r ≤ z a2 := hmax hrt
      have h5 : w r ≤ w a3 := hmaxw hrt
      linarith
    calc d ≤ (y - x) * Real.exp (-K) := min_le_left _ _
      _ ≤ (y - x) * Real.exp (-∫ s in (0 : ℝ)..r, 2 / (z s * cflow w' x s)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h3)) (sub_pos.2 hxy).le
      _ = z r - cflow w' x r := d2.symm
      _ ≤ z r - u r := by linarith [c1 r hr]
  -- times at which `x` is nearly swallowed
  have hseq : ∀ n : ℕ, ∃ v ∈ Icc 0 t, Alive w' x v ∧ cflow w' x v < 1 / ((n : ℝ) + 1) := by
    intro n
    by_contra hc
    push Not at hc
    refine hnx' (Alive.of_forall_le_cflow hw'c (s := 0) (c := 1 / ((n : ℝ) + 1)) ?_ le_rfl
      (by positivity) fun v hv hva => hc v hv hva)
    refine alive_of_forall_lt hw'c le_rfl fun s hs => ?_
    have : s = 0 := le_antisymm hs.2 hs.1
    rw [this, hww 0 h00, hw0]; exact hx
  choose v hv hva hvc using hseq
  obtain ⟨τ, hτ, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hv
  have hlimw : Tendsto (v ∘ φ) atTop (𝓝[Icc 0 t] τ) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hv _⟩
  have hinv : Tendsto (fun n => 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hc2 : ContinuousOn (fun s => 2 / z s ^ 2) (Icc 0 t) :=
    continuousOn_const.div (F.zc.pow 2) fun r hr => (pow_pos (hzpos r hr) 2).ne'
  have hEc : ContinuousOn (fun r => (y - x) * Real.exp (-∫ s in (0 : ℝ)..r, 2 / z s ^ 2))
      (Icc 0 t) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun s => 2 / z s ^ 2) (a := 0) (b := t)
      (by rw [uIcc_of_le ht]; exact hc2.integrableOn_Icc)
    rw [uIcc_of_le ht] at this
    exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn this.neg)
  have huτ : u τ ≤ 0 := by
    refine le_of_tendsto_of_tendsto' ((F.uc τ hτ).tendsto.comp hlimw) hinv fun n => ?_
    have h1 := (halive _ (hv (φ n)) (hva (φ n)) _ ⟨(hv (φ n)).1, le_rfl⟩).1
    exact h1.trans (hvc (φ n)).le
  have hzτ : z τ - u τ ≤ (y - x) * Real.exp (-∫ s in (0 : ℝ)..τ, 2 / z s ^ 2) := by
    have h2 := ((hEc τ hτ).tendsto.comp hlimw).add hinv
    rw [add_zero] at h2
    refine le_of_tendsto_of_tendsto' (((F.zc.sub F.uc) τ hτ).tendsto.comp hlimw) h2 fun n => ?_
    have h1 := (halive _ (hv (φ n)) (hva (φ n)) _ ⟨(hv (φ n)).1, le_rfl⟩).2.2
    have h3 := F.u0 _ (hv (φ n))
    have h4 := hvc (φ n)
    simp only [Function.comp_apply, Pi.sub_apply]
    linarith
  refine ⟨τ, hτ, m, hm0, d, hd0, huτ, hzτ, fun r hr => hmin hr, fun r hr => ?_⟩
  have hlt : ∀ q ∈ Ico 0 τ, d ≤ z q - u q := by
    intro q hq
    obtain ⟨n, hn⟩ := (hlim.eventually (eventually_gt_nhds hq.2)).exists
    exact (halive _ (hv (φ n)) (hva (φ n)) q ⟨hq.1, hn.le⟩).2.1
  rcases hr.2.eq_or_lt with h1 | h1
  swap
  · exact hlt r ⟨hr.1, h1⟩
  rcases hτ.1.eq_or_lt with h2 | h2
  · rw [h1, ← h2, hz0, hu00, sub_zero]; exact min_le_right _ _
  have hcl : τ ∈ closure (Ico 0 τ) := by
    rw [closure_Ico h2.ne]; exact ⟨h2.le, le_rfl⟩
  have hcw : ContinuousWithinAt (fun s => z s - u s) (Ico 0 τ) τ :=
    ((F.zc.sub F.uc) τ hτ).mono fun q hq => ⟨hq.1, hq.2.le.trans hτ.2⟩
  rw [h1]
  exact le_of_tendsto_of_tendsto (b := 𝓝[Ico 0 τ] τ) (hb := mem_closure_iff_nhdsWithin_neBot.1 hcl)
    tendsto_const_nhds hcw (eventually_nhdsWithin_of_forall hlt)

/-! ### The stopping time -/

/-- `exp(-∫₀ˢ 2/z²)`, with `z` kept above `c`: this is `g_s'(y)` while `z ≥ c`. -/
def Ec (W : ℝ≥0 → Ω → ℝ) (VR : Fin 2 → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (c : ℝ) (ω : Ω)
    (s : ℝ≥0) : ℝ :=
  Real.exp (-∫ r in (0 : ℝ)..s, 2 / max (Z W VR ζ r.toNNReal ω) c ^ 2)

/-- Positive as long as the path is in the compact region and `x` is not nearly swallowed. -/
def Fn (W : ℝ≥0 → Ω → ℝ) (VR : Fin 2 → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (y x c : ℝ) (n : ℕ) (ω : Ω) (s : ℝ≥0) : ℝ :=
  min (min (Z W VR ζ s ω - c) (Z W VR ζ s ω - U W VR ζ s ω - c))
    (min (min ((n : ℝ) - s) ((n : ℝ) - |B s ω|))
      (max (U W VR ζ s ω) (Z W VR ζ s ω - U W VR ζ s ω - (y - x) * Ec W VR ζ c ω s)))

def Bad (W : ℝ≥0 → Ω → ℝ) (VR : Fin 2 → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (y x c : ℝ) (n : ℕ) (ω : Ω) : Set ℝ≥0 :=
  {s | ζ ω ≤ s ∨ Fn W VR B ζ y x c n ω s ≤ 0}

def stop (W : ℝ≥0 → Ω → ℝ) (VR : Fin 2 → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (y x c : ℝ) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  sInf (Bad W VR B ζ y x c n ω)

/-- The drift of `log (g'^a (g - g(0⁺))^q)`. -/
def drL (a q u z : ℝ) : ℝ := -2 * a * z⁻¹ ^ 2 - 2 * q * (z⁻¹ * u⁻¹)

/-- The drift of `z + √κ b`. -/
def drY (r1 ry u z : ℝ) : ℝ := (2 + ry) * z⁻¹ + r1 * u⁻¹

/-- Right end of a closed interval, by continuity. -/
theorem le_on_Icc_of_le_on_Ico {f g : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T)) (h0 : f 0 ≤ g 0) (h : ∀ t ∈ Ico 0 T, f t ≤ g t) :
    ∀ t ∈ Icc 0 T, f t ≤ g t := by
  intro t ht
  rcases (ht.1.trans ht.2).eq_or_lt with hT | hT
  · have : t = 0 := le_antisymm (hT ▸ ht.2) ht.1
    rw [this]; exact h0
  have hcl : closure (Ico (0 : ℝ) T) = Icc 0 T := closure_Ico hT.ne
  exact le_on_closure h (hcl ▸ hf) (hcl ▸ hg) (hcl.symm ▸ ht)

namespace Good

variable (h : Good κ r1 ry y P 𝓕 W VL VR B ζ)

include h

theorem measZ (i : Fin 2) (ω : Ω) : Measurable fun s : ℝ≥0 => mask ζ (fun t ω => VR i t ω - W t ω) s ω := by
  classical
  have ho : MeasurableSet {s : ℝ≥0 | (s : ℝ≥0∞) < ζ ω} :=
    measurableSet_lt (by fun_prop) measurable_const
  have := (h.cont_sub i ω).measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const ho
  have e : (fun s => mask ζ (fun t ω => VR i t ω - W t ω) s ω) =
      {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω}.piecewise (fun t => VR i t ω - W t ω) (fun _ => 0) := by
    funext s
    by_cases hs : (s : ℝ≥0∞) < ζ ω <;> simp [mask, Set.piecewise, hs]
  rw [e]
  exact this

theorem measU (ω : Ω) : Measurable fun s : ℝ≥0 => U W VR ζ s ω := h.measZ 0 ω

theorem measZZ (ω : Ω) : Measurable fun s : ℝ≥0 => Z W VR ζ s ω := h.measZ 1 ω

theorem Ec_adapted (c : ℝ) (t : ℝ≥0) : Measurable[𝓕 t] fun ω => Ec W VR ζ c ω t := by
  have hp : IsStronglyProgressive 𝓕 fun t ω => 2 / max (Z W VR ζ t ω) c ^ 2 := by
    intro i
    have hz : Measurable[@Prod.instMeasurableSpace (Iic i) Ω _ (𝓕 i)]
        fun p : Iic i × Ω => Z W VR ζ p.1 p.2 := (h.progZ i).measurable
    have hg : Measurable fun v : ℝ => 2 / max v c ^ 2 := by fun_prop
    exact (hg.comp hz).stronglyMeasurable
  have := Sys.int_adapted hp (g := fun ω r => 2 / max (Z W VR ζ r.toNNReal ω) c ^ 2)
    (fun ω r => by simp only [Real.toNNReal_coe]) t
  exact Real.measurable_exp.comp (measurable_neg.comp this)

theorem Fn_adapted (x c : ℝ) (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[𝓕 t] fun ω => Fn W VR B ζ y x c n ω s := by
  have hz : Measurable[𝓕 t] fun ω => Z W VR ζ s ω :=
    (measurable_mask h.before (h.adapted_sub 1) s).mono (𝓕.mono hst) le_rfl
  have hu : Measurable[𝓕 t] fun ω => U W VR ζ s ω :=
    (measurable_mask h.before (h.adapted_sub 0) s).mono (𝓕.mono hst) le_rfl
  have hb : Measurable[𝓕 t] fun ω => B s ω := (h.bm.2.1 s).mono (𝓕.mono hst) le_rfl
  have he : Measurable[𝓕 t] fun ω => Ec W VR ζ c ω s := (h.Ec_adapted c s).mono (𝓕.mono hst) le_rfl
  have hbn : Measurable[𝓕 t] fun ω => |B s ω| := measurable_norm.comp hb
  letI : MeasurableSpace Ω := 𝓕 t
  exact ((hz.sub measurable_const).min ((hz.sub hu).sub measurable_const)).min
    ((measurable_const.min (measurable_const.sub hbn)).min
      (hu.max ((hz.sub hu).sub (measurable_const.mul he))))

theorem Fn_contOn (x : ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ) (ω : Ω) {t1 : ℝ≥0} (ht1 : (t1 : ℝ≥0∞) < ζ ω) :
    ContinuousOn (Fn W VR B ζ y x c n ω) (Iic t1) := by
  have hsub : Iic t1 ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} := fun s hs =>
    (ENNReal.coe_le_coe.2 hs).trans_lt ht1
  have hm : ∀ i : Fin 2, ContinuousOn (fun s => mask ζ (fun t ω => VR i t ω - W t ω) s ω) (Iic t1) :=
    fun i => ((h.cont_sub i ω).mono hsub).congr fun s hs => if_pos (hsub hs)
  have hz : ContinuousOn (fun s => Z W VR ζ s ω) (Iic t1) := hm 1
  have hu : ContinuousOn (fun s => U W VR ζ s ω) (Iic t1) := hm 0
  have hb : ContinuousOn (fun s => B s ω) (Iic t1) := (h.Bc ω).continuousOn
  have hf : ContinuousOn (fun r : ℝ => 2 / max (Z W VR ζ r.toNNReal ω) c ^ 2) (Icc 0 (t1 : ℝ)) := by
    have hzr : ContinuousOn (fun r : ℝ => Z W VR ζ r.toNNReal ω) (Icc 0 (t1 : ℝ)) :=
      hz.comp continuous_real_toNNReal.continuousOn
        fun r hr => Real.toNNReal_le_iff_le_coe.2 hr.2
    exact ContinuousOn.div continuousOn_const
      (ContinuousOn.pow (ContinuousOn.sup hzr continuousOn_const) 2)
      fun r _ => (pow_pos (lt_max_of_lt_right hc) 2).ne'
  have he : ContinuousOn (fun s => Ec W VR ζ c ω s) (Iic t1) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun r : ℝ => 2 / max (Z W VR ζ r.toNNReal ω) c ^ 2) (a := 0) (b := (t1 : ℝ))
      (by rw [uIcc_of_le t1.coe_nonneg]; exact hf.integrableOn_Icc)
    rw [uIcc_of_le t1.coe_nonneg] at h1
    exact Real.continuous_exp.comp_continuousOn
      (ContinuousOn.neg (h1.comp NNReal.continuous_coe.continuousOn fun s hs =>
        ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩))
  have hzu : ContinuousOn (fun s => Z W VR ζ s ω - U W VR ζ s ω) (Iic t1) := ContinuousOn.sub hz hu
  have h1 : ContinuousOn (fun s => Z W VR ζ s ω - c) (Iic t1) := ContinuousOn.sub hz continuousOn_const
  have h2 : ContinuousOn (fun s => Z W VR ζ s ω - U W VR ζ s ω - c) (Iic t1) :=
    ContinuousOn.sub hzu continuousOn_const
  have h3 : ContinuousOn (fun s : ℝ≥0 => (n : ℝ) - s) (Iic t1) :=
    ContinuousOn.sub continuousOn_const NNReal.continuous_coe.continuousOn
  have h4 : ContinuousOn (fun s => (n : ℝ) - |B s ω|) (Iic t1) :=
    ContinuousOn.sub continuousOn_const (ContinuousOn.abs hb)
  have h5 : ContinuousOn
      (fun s => Z W VR ζ s ω - U W VR ζ s ω - (y - x) * Ec W VR ζ c ω s) (Iic t1) :=
    ContinuousOn.sub hzu (ContinuousOn.mul continuousOn_const he)
  exact ContinuousOn.inf (ContinuousOn.inf h1 h2)
    (ContinuousOn.inf (ContinuousOn.inf h3 h4) (ContinuousOn.sup hu h5))

theorem stop_mem (x : ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ) (ω : Ω) :
    stop W VR B ζ y x c n ω ∈ Bad W VR B ζ y x c n ω ∧ stop W VR B ζ y x c n ω ≤ n := by
  have hn : (n : ℝ≥0) ∈ Bad W VR B ζ y x c n ω := by
    refine Or.inr ?_
    refine (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans ?_))
    simp
  have hopen : IsOpen (Bad W VR B ζ y x c n ω)ᶜ := by
    refine isOpen_iff_mem_nhds.2 fun s0 hs0 => ?_
    simp only [Bad, mem_compl_iff, mem_setOf_eq, not_or, not_le] at hs0
    obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs0.1
    have hnhds : Iic r ∈ 𝓝 s0 := Iic_mem_nhds (ENNReal.coe_lt_coe.1 hr)
    have h1 := ((h.Fn_contOn x hc n ω hr').continuousAt hnhds).eventually
      (eventually_gt_nhds hs0.2)
    filter_upwards [h1, hnhds] with s hs hsr
    simp only [Bad, mem_compl_iff, mem_setOf_eq, not_or, not_le]
    exact ⟨(ENNReal.coe_le_coe.2 hsr).trans_lt hr', hs⟩
  exact ⟨(isOpen_compl_iff.1 hopen).csInf_mem ⟨_, hn⟩ (OrderBot.bddBelow _),
    csInf_le (OrderBot.bddBelow _) hn⟩

theorem stop_le_life (x c : ℝ) (n : ℕ) (ω : Ω) : (stop W VR B ζ y x c n ω : ℝ≥0∞) ≤ ζ ω := by
  rcases eq_or_ne (ζ ω) ⊤ with htop | htop
  · rw [htop]; exact le_top
  have hmem : (ζ ω).toNNReal ∈ Bad W VR B ζ y x c n ω := Or.inl (ENNReal.coe_toNNReal htop).ge
  calc (stop W VR B ζ y x c n ω : ℝ≥0∞) ≤ ((ζ ω).toNNReal : ℝ≥0∞) :=
        ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) hmem)
    _ = ζ ω := ENNReal.coe_toNNReal htop

theorem before_stop (x c : ℝ) (n : ℕ) (ω : Ω) {s : ℝ≥0} (hs : s < stop W VR B ζ y x c n ω) :
    (s : ℝ≥0∞) < ζ ω ∧ 0 < Fn W VR B ζ y x c n ω s := by
  have : s ∉ Bad W VR B ζ y x c n ω := notMem_of_lt_csInf hs (OrderBot.bddBelow _)
  simpa only [Bad, mem_setOf_eq, not_or, not_le] using this

theorem stop_isStopping (x : ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    IsStoppingTime 𝓕 fun ω => (stop W VR B ζ y x c n ω : WithTop ℝ≥0) := by
  intro t
  haveI : Nonempty (Iic t) := ⟨⟨0, mem_Iic.2 zero_le⟩⟩
  set d : ℕ → Iic t := TopologicalSpace.denseSeq (Iic t) with hd
  have e : {ω | (stop W VR B ζ y x c n ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
      {ω | (t : ℝ≥0∞) < ζ ω}ᶜ ∪ ({ω | (t : ℝ≥0∞) < ζ ω} ∩
        ⋂ k : ℕ, ⋃ m : ℕ, {ω | Fn W VR B ζ y x c n ω (d m) < 1 / ((k : ℝ) + 1)}) := by
    ext ω
    simp only [mem_setOf_eq, WithTop.coe_le_coe, mem_union, mem_compl_iff, mem_inter_iff,
      mem_iInter, mem_iUnion]
    by_cases ht : (t : ℝ≥0∞) < ζ ω
    swap
    · refine ⟨fun _ => Or.inl ht, fun _ => ?_⟩
      exact csInf_le (OrderBot.bddBelow _) (Or.inl (not_lt.1 ht))
    have hcont := h.Fn_contOn x hc n ω ht
    simp only [ht, not_true, false_or, true_and]
    constructor
    · intro hle k
      have hmem := (h.stop_mem x hc n ω).1
      have h0 : Fn W VR B ζ y x c n ω (stop W VR B ζ y x c n ω) ≤ 0 :=
        hmem.resolve_left (not_le.2 ((ENNReal.coe_le_coe.2 hle).trans_lt ht))
      have hopen : IsOpen {r : Iic t | Fn W VR B ζ y x c n ω r < 1 / ((k : ℝ) + 1)} :=
        isOpen_lt hcont.restrict continuous_const
      exact (TopologicalSpace.denseRange_denseSeq (Iic t)).exists_mem_open hopen
        ⟨⟨_, hle⟩, h0.trans_lt (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)⟩
    · intro hk
      have hK : IsCompact (Iic t) := by
        have e0 : Iic t = Icc 0 t := by
          ext s
          simp
        rw [e0]
        exact isCompact_Icc
      obtain ⟨r, hr, hmin⟩ := hK.exists_isMinOn ⟨0, (zero_le : 0 ≤ t)⟩ hcont
      have h0 : Fn W VR B ζ y x c n ω r ≤ 0 := by
        by_contra hpos
        obtain ⟨k, hk'⟩ := exists_nat_one_div_lt (not_le.1 hpos)
        obtain ⟨m, hm⟩ := hk k
        exact absurd ((hmin (d m).2).trans_lt (hm.trans hk')) (lt_irrefl _)
      have hb : r ∈ Bad W VR B ζ y x c n ω := Or.inr h0
      exact (csInf_le (OrderBot.bddBelow (Bad W VR B ζ y x c n ω)) hb).trans (mem_Iic.1 hr)
  rw [e]
  refine (h.before t).compl.union ((h.before t).inter (MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun m => ?_))
  exact measurableSet_lt (h.Fn_adapted x c n (d m).2) measurable_const

end Good

/-! ### The martingale -/

/-- The value of `g'(y)^a z^p (z - u)^q` at the stopping time. -/
def atStop (κ r1 ry y x c : ℝ) (n : ℕ) (W : ℝ≥0 → Ω → ℝ) (VR : Fin 2 → ℝ≥0 → Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (p q a : ℝ) (ω : Ω) : ℝ :=
  Real.exp ((q * Real.log y + ∫ s in (0 : ℝ)..(stop W VR B ζ y x c n ω),
      drL a q (U W VR ζ s.toNNReal ω) (Z W VR ζ s.toNNReal ω)) +
    p * Real.log ((y + ∫ s in (0 : ℝ)..(stop W VR B ζ y x c n ω),
      drY r1 ry (U W VR ζ s.toNNReal ω) (Z W VR ζ s.toNNReal ω)) -
      √κ * B (stop W VR B ζ y x c n ω) ω))

theorem expect_atStop [IsProbabilityMeasure P] (h : Good κ r1 ry y P 𝓕 W VL VR B ζ) (hκ : 0 < κ)
    {c : ℝ} (hc : 0 < c) (hcy : c ≤ y) (x : ℝ) (n : ℕ) {p q a : ℝ}
    (h1 : -2 * a + p * (2 + ry) + κ * p * (p - 1) / 2 = 0) (h2 : -2 * q + p * r1 = 0)
    (hpq : p + q = -a) :
    Integrable (atStop κ r1 ry y x c n W VR B ζ p q a) P ∧
      ∫ ω, atStop κ r1 ry y x c n W VR B ζ p q a ω ∂P = y ^ (-a) := by
  have hy : 0 < y := hc.trans_le hcy
  set σ := stop W VR B ζ y x c n with hσdef
  have hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0) := h.stop_isStopping x hc n
  have hσt : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < (σ ω : ℝ≥0∞)} := fun t => by
    have : {ω | (t : ℝ≥0∞) < (σ ω : ℝ≥0∞)} = {ω | (σ ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}ᶜ := by
      ext ω
      simp only [mem_setOf_eq, ENNReal.coe_lt_coe, mem_compl_iff, WithTop.coe_le_coe, not_le]
    rw [this]; exact (hσ t).compl
  -- the drifts, cut at the stopping time
  set lLp : ℝ≥0 → Ω → ℝ := fun t ω =>
    if (t : ℝ≥0∞) < (σ ω : ℝ≥0∞) then drL a q (U W VR ζ t ω) (Z W VR ζ t ω) else 0 with hlLp
  set lYp : ℝ≥0 → Ω → ℝ := fun t ω =>
    if (t : ℝ≥0∞) < (σ ω : ℝ≥0∞) then drY r1 ry (U W VR ζ t ω) (Z W VR ζ t ω) else 0 with hlYp
  have hprog : ∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) → IsStronglyProgressive 𝓕
      fun t ω => if (t : ℝ≥0∞) < (σ ω : ℝ≥0∞) then f (U W VR ζ t ω) (Z W VR ζ t ω) else 0 := by
    intro f hf i
    have hu : Measurable[@Prod.instMeasurableSpace (Iic i) Ω _ (𝓕 i)]
        fun p : Iic i × Ω => U W VR ζ p.1 p.2 := (h.progU i).measurable
    have hz : Measurable[@Prod.instMeasurableSpace (Iic i) Ω _ (𝓕 i)]
        fun p : Iic i × Ω => Z W VR ζ p.1 p.2 := (h.progZ i).measurable
    exact (Measurable.ite (measurable_before (τ := fun ω => (σ ω : ℝ≥0∞)) hσt i)
      (hf.comp (hu.prodMk hz)) measurable_const).stronglyMeasurable
  have hfL : Measurable (Function.uncurry (drL a q)) := by unfold Function.uncurry drL; fun_prop
  have hfY : Measurable (Function.uncurry (drY r1 ry)) := by unfold Function.uncurry drY; fun_prop
  have hPL : IsStronglyProgressive 𝓕 lLp := hprog _ hfL
  have hPY : IsStronglyProgressive 𝓕 lYp := hprog _ hfY
  set lL : Ω → ℝ → ℝ := fun ω s => lLp s.toNNReal ω with hlL
  set lY : Ω → ℝ → ℝ := fun ω s => lYp s.toNNReal ω with hlY
  -- on one path, before the stopping time
  have hon : ∀ ω (t : ℝ), 0 ≤ t → t < (σ ω : ℝ) →
      Facts r1 ry y (√κ) t (fun s => W s.toNNReal ω) (fun s => U W VR ζ s.toNNReal ω)
        (fun s => Z W VR ζ s.toNNReal ω) (fun s => B s.toNNReal ω) ∧
      ∀ r ∈ Icc 0 t, c < Z W VR ζ r.toNNReal ω ∧
        c < Z W VR ζ r.toNNReal ω - U W VR ζ r.toNNReal ω ∧ |B r.toNNReal ω| < n := by
    intro ω t ht htσ
    have htσ' : t.toNNReal < σ ω := (Real.toNNReal_lt_iff_lt_coe ht).2 htσ
    refine ⟨h.facts ω ht (h.before_stop x c n ω htσ').1, fun r hr => ?_⟩
    have hr' : r.toNNReal < σ ω := (Real.toNNReal_le_toNNReal hr.2).trans_lt htσ'
    have hF := (h.before_stop x c n ω hr').2
    simp only [Fn, lt_min_iff] at hF
    exact ⟨by linarith [hF.1.1], by linarith [hF.1.2], by linarith [hF.2.1.2]⟩
  have hinvZ : ∀ ω (t : ℝ), 0 ≤ t → t < (σ ω : ℝ) →
      ∫ s in (0 : ℝ)..t, (Z W VR ζ s.toNNReal ω)⁻¹ ≤ t / c := by
    intro ω t ht htσ
    obtain ⟨Fc, hb⟩ := hon ω t ht htσ
    refine (intervalIntegral.integral_mono_on ht Fc.iz (intervalIntegrable_const (c := c⁻¹))
      fun r hr => inv_anti₀ hc (hb r hr).1.le).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, div_eq_mul_inv]
  have hinvU : ∀ ω (t : ℝ), 0 ≤ t → t < (σ ω : ℝ) →
      ∫ s in (0 : ℝ)..t, (U W VR ζ s.toNNReal ω)⁻¹ ≤ y / 2 + n / c := by
    intro ω t ht htσ
    obtain ⟨Fc, hb⟩ := hon ω t ht htσ
    have htt : t ∈ Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
    have e1 := Fc.ue t htt
    have e2 := Fc.ze t htt
    simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul] at e1 e2
    have h3 := (hb t htt).2.1
    have h4 := hinvZ ω t ht htσ
    have h5 : t / c ≤ n / c := by
      gcongr
      have : (σ ω : ℝ) ≤ n := by exact_mod_cast (h.stop_mem x hc n ω).2
      linarith
    linarith
  -- integrability up to the stopping time
  have hiU : ∀ ω, IntervalIntegrable (fun s => (U W VR ζ s.toNNReal ω)⁻¹) volume 0 (σ ω) := by
    intro ω
    rcases (σ ω).coe_nonneg.eq_or_lt with h0 | h0
    · rw [← h0]
    set bb : ℕ → ℝ := fun m => (σ ω : ℝ) - (σ ω : ℝ) * (1 / ((m : ℝ) + 2)) with hbb
    have hb1 : ∀ m, 0 ≤ bb m ∧ bb m < σ ω := fun m => by
      have h6 : 1 / ((m : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [m.cast_nonneg (α := ℝ)]
      have h7 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      exact ⟨sub_nonneg.2 (mul_le_of_le_one_right h0.le h6), sub_lt_self _ (mul_pos h0 h7)⟩
    have hbt : Tendsto bb atTop (𝓝 (σ ω : ℝ)) := by
      have h8 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
        refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun m => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have h10 := (h8.const_mul (σ ω : ℝ)).const_sub (σ ω : ℝ)
      rw [mul_zero, sub_zero] at h10
      exact h10
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h0.le]
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (I := y / 2 + n / c)
      (b := bb) (l := atTop) (fun m => ?_) hbt (Eventually.of_forall fun m => ?_)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hb1 m).1).1
        (hon ω _ (hb1 m).1 (hb1 m).2).1.iu
    · have h9 := hinvU ω _ (hb1 m).1 (hb1 m).2
      rw [intervalIntegral.integral_of_le (hb1 m).1] at h9
      refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_)) h9
      have hrt : r ∈ Icc 0 (bb m) := Ioc_subset_Icc_self hr
      exact Real.norm_of_nonneg (inv_nonneg.2 ((hon ω _ (hb1 m).1 (hb1 m).2).1.u0 r hrt))
  have hUint : ∀ ω, ∫ s in (0 : ℝ)..(σ ω), (U W VR ζ s.toNNReal ω)⁻¹ ≤ y / 2 + n / c := by
    intro ω
    have h0 := (σ ω).coe_nonneg
    have hcon := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun s => (U W VR ζ s.toNNReal ω)⁻¹) (a := 0) (b := (σ ω : ℝ))
      (((intervalIntegrable_iff' (by simp)).1 (hiU ω)))
    rw [uIcc_of_le h0] at hcon
    refine le_on_Icc_of_le_on_Ico hcon continuousOn_const ?_ (fun t ht => hinvU ω t ht.1 ht.2)
      _ ⟨h0, le_rfl⟩
    rw [intervalIntegral.integral_same]; positivity
  set A : ℝ := 2 * |a| / c ^ 2 + |2 + ry| / c with hA
  set Bd : ℝ := 2 * |q| / c + |r1| with hBd
  have hbd : ∀ ω (s : ℝ), 0 < s → s < (σ ω : ℝ) →
      |lL ω s| ≤ 2 * |a| / c ^ 2 + 2 * |q| / c * (U W VR ζ s.toNNReal ω)⁻¹ ∧
      |lY ω s| ≤ |2 + ry| / c + |r1| * (U W VR ζ s.toNNReal ω)⁻¹ := by
    intro ω s hs hsσ
    have hsσ' : s.toNNReal < σ ω := (Real.toNNReal_lt_iff_lt_coe hs.le).2 hsσ
    obtain ⟨Fc, hb⟩ := hon ω s hs.le hsσ
    have hss : s ∈ Icc (0 : ℝ) s := ⟨hs.le, le_rfl⟩
    have hz := (hb s hss).1
    have hu := inv_nonneg.2 (Fc.u0 s hss)
    have hzi : (Z W VR ζ s.toNNReal ω)⁻¹ ≤ c⁻¹ := inv_anti₀ hc hz.le
    have hzi0 : 0 ≤ (Z W VR ζ s.toNNReal ω)⁻¹ := inv_nonneg.2 (hc.trans hz).le
    have e1 : lL ω s = drL a q (U W VR ζ s.toNNReal ω) (Z W VR ζ s.toNNReal ω) := by
      simp only [hlL, hlLp, ENNReal.coe_lt_coe, if_pos hsσ']
    have e2 : lY ω s = drY r1 ry (U W VR ζ s.toNNReal ω) (Z W VR ζ s.toNNReal ω) := by
      simp only [hlY, hlYp, ENNReal.coe_lt_coe, if_pos hsσ']
    rw [e1, e2]
    unfold drL drY
    constructor
    · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (pow_nonneg hzi0 2), div_eq_mul_inv,
          ← inv_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hzi0 hzi 2) (by positivity)
      · rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (mul_nonneg hzi0 hu), div_eq_mul_inv,
          mul_assoc (2 * |q|)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzi hu) (by positivity)
    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hzi0, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hzi (abs_nonneg _)
      · rw [abs_mul, abs_of_nonneg hu]
  have hml : ∀ ω, Measurable (lL ω) ∧ Measurable (lY ω) := by
    intro ω
    have hu : Measurable fun s : ℝ => U W VR ζ s.toNNReal ω :=
      (h.measU ω).comp measurable_real_toNNReal
    have hz : Measurable fun s : ℝ => Z W VR ζ s.toNNReal ω :=
      (h.measZZ ω).comp measurable_real_toNNReal
    have hs : MeasurableSet {s : ℝ | (s.toNNReal : ℝ≥0∞) < (σ ω : ℝ≥0∞)} :=
      measurableSet_lt (by fun_prop) measurable_const
    exact ⟨Measurable.ite hs (hfL.comp (hu.prodMk hz)) measurable_const,
      Measurable.ite hs (hfY.comp (hu.prodMk hz)) measurable_const⟩
  have hzero : ∀ ω (s : ℝ), (σ ω : ℝ) ≤ s → lL ω s = 0 ∧ lY ω s = 0 := by
    intro ω s hs
    have : ¬ (s.toNNReal : ℝ≥0∞) < (σ ω : ℝ≥0∞) := by
      rw [ENNReal.coe_lt_coe, not_lt]
      exact Real.le_toNNReal_iff_coe_le ((σ ω).coe_nonneg.trans hs) |>.2 hs
    exact ⟨if_neg this, if_neg this⟩
  -- integrability
  have hint : ∀ ω (f : ℝ → ℝ) (C D : ℝ), Measurable f →
      (∀ s, 0 < s → s < (σ ω : ℝ) → |f s| ≤ C + D * (U W VR ζ s.toNNReal ω)⁻¹) →
      (∀ s, (σ ω : ℝ) ≤ s → f s = 0) → ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t := by
    intro ω f C D hf hb h0 t ht
    have hs0 := (σ ω).coe_nonneg
    have h1' : IntervalIntegrable f volume 0 (σ ω) := by
      refine IntervalIntegrable.mono_fun' (g := fun s => C + D * (U W VR ζ s.toNNReal ω)⁻¹)
        (intervalIntegrable_const.add ((hiU ω).const_mul D)) hf.aestronglyMeasurable ?_
      rw [uIoc_of_le hs0, Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [Measure.ae_ne volume (σ ω : ℝ)] with s hne hs
      exact hb s hs.1 (lt_of_le_of_ne hs.2 hne)
    rcases le_total t (σ ω) with hle | hle
    · exact h1'.mono_set (by
        rw [uIcc_of_le ht, uIcc_of_le hs0]; exact Icc_subset_Icc_right hle)
    · refine h1'.trans ((IntervalIntegrable.zero (a := (σ ω : ℝ)) (b := t) (μ := volume)).congr
        fun s hs => ?_)
      rw [uIoc_of_le hle] at hs
      exact (h0 s hs.1.le).symm
  have hiL : ∀ ω (t : ℝ), 0 ≤ t → IntervalIntegrable (lL ω) volume 0 t := fun ω =>
    hint ω _ _ _ (hml ω).1 (fun s hs hs' => (hbd ω s hs hs').1) (fun s hs => (hzero ω s hs).1)
  have hiY : ∀ ω (t : ℝ), 0 ≤ t → IntervalIntegrable (lY ω) volume 0 t := fun ω =>
    hint ω _ _ _ (hml ω).2 (fun s hs hs' => (hbd ω s hs hs').2) (fun s hs => (hzero ω s hs).2)
  set Kb : ℝ := A * n + Bd * (y / 2 + n / c) with hKbd
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ Bd := by positivity
  have hsum : ∀ ω, ∫ s in (0 : ℝ)..(σ ω), (|lL ω s| + |lY ω s|) ≤ Kb := by
    intro ω
    have hs0 := (σ ω).coe_nonneg
    have hdom : IntervalIntegrable (fun s => A + Bd * (U W VR ζ s.toNNReal ω)⁻¹) volume 0 (σ ω) :=
      intervalIntegrable_const.add ((hiU ω).const_mul Bd)
    refine (intervalIntegral.integral_mono_ae_restrict hs0
      ((hiL ω _ hs0).abs.add (hiY ω _ hs0).abs) hdom ?_).trans ?_
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [Measure.ae_ne volume (σ ω : ℝ), Measure.ae_ne volume (0 : ℝ)]
        with s hne hne0 hs
      have h3 := hbd ω s (lt_of_le_of_ne hs.1 (Ne.symm hne0)) (lt_of_le_of_ne hs.2 hne)
      refine (add_le_add h3.1 h3.2).trans (le_of_eq ?_)
      rw [hA, hBd]; ring
    · rw [intervalIntegral.integral_add intervalIntegrable_const ((hiU ω).const_mul Bd),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
        sub_zero, hKbd, mul_comm (σ ω : ℝ)]
      have : (σ ω : ℝ) ≤ n := by exact_mod_cast (h.stop_mem x hc n ω).2
      exact add_le_add (mul_le_mul_of_nonneg_left this hA0)
        (mul_le_mul_of_nonneg_left (hUint ω) hB0)
  -- the three coordinates
  set v1 : Co := (1, 0, 0) with hv1
  set v2 : Co := (0, 1, 1) with hv2
  set lam : ℝ → Ω → Co := fun s ω => lL ω s • v1 + lY ω s • v2 with hlam
  set Λ0 : Co := (q * Real.log y, y, y) with hΛ0
  set Λ : ℝ≥0 → Ω → Co := fun t ω =>
    Λ0 + ((∫ s in (0 : ℝ)..t, lL ω s) • v1 + (∫ s in (0 : ℝ)..t, lY ω s) • v2) with hΛ
  have hΛco : ∀ t ω, Λ t ω = (q * Real.log y + ∫ s in (0 : ℝ)..t, lL ω s,
      y + ∫ s in (0 : ℝ)..t, lY ω s, y + ∫ s in (0 : ℝ)..t, lY ω s) := by
    intro t ω
    simp only [hΛ, hΛ0, hv1, hv2, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk,
      add_zero, zero_add]
  have hΛint : ∀ ω (t : ℝ≥0), Λ t ω = Λ 0 ω + ∫ s in (0 : ℝ)..t, lam s ω := by
    intro ω t
    have h0 : Λ 0 ω = Λ0 := by
      simp only [hΛ, NNReal.coe_zero, intervalIntegral.integral_same, zero_smul, add_zero]
    rw [h0]
    simp only [hΛ, hlam]
    rw [intervalIntegral.integral_add (ii_smul (hiL ω t t.coe_nonneg) v1)
      (ii_smul (hiY ω t t.coe_nonneg) v2), intervalIntegral.integral_smul_const,
      intervalIntegral.integral_smul_const]
  have hcut : ∀ ω (f : ℝ → ℝ), (∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t) →
      (∀ s, (σ ω : ℝ) ≤ s → f s = 0) → ∀ t : ℝ≥0,
      ∫ s in (0 : ℝ)..(min t (σ ω) : ℝ≥0), f s = ∫ s in (0 : ℝ)..t, f s := by
    intro ω f hf h0 t
    rcases le_total t (σ ω) with hle | hle
    · rw [min_eq_left hle]
    rw [min_eq_right hle]
    have hle' : (σ ω : ℝ) ≤ t := NNReal.coe_le_coe.2 hle
    have h2' : ∫ s in (σ ω : ℝ)..t, f s = 0 := by
      refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs => h0 s ?_)
      rw [uIoc_of_le hle'] at hs
      exact hs.1.le
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf _ (σ ω).coe_nonneg)
      ((hf _ (σ ω).coe_nonneg).symm.trans (hf _ t.coe_nonneg)), h2', add_zero]
  have hΛm : ∀ t, Measurable[𝓕 t] fun ω => Λ (min t (σ ω)) ω := by
    intro t
    have e : (fun ω => Λ (min t (σ ω)) ω) = fun ω => Λ t ω := by
      funext ω
      simp only [hΛ]
      rw [hcut ω _ (hiL ω) (fun s hs => (hzero ω s hs).1),
        hcut ω _ (hiY ω) (fun s hs => (hzero ω s hs).2)]
    rw [e]
    have m1 : Measurable[𝓕 t] fun ω => ∫ s in (0 : ℝ)..t, lL ω s :=
      Sys.int_adapted hPL (g := lL) (fun ω r => by simp only [hlL, Real.toNNReal_coe]) t
    have m2 : Measurable[𝓕 t] fun ω => ∫ s in (0 : ℝ)..t, lY ω s :=
      Sys.int_adapted hPY (g := lY) (fun ω r => by simp only [hlY, Real.toNNReal_coe]) t
    simp only [hΛco]
    exact (measurable_const.add m1).prodMk
      ((measurable_const.add m2).prodMk (measurable_const.add m2))
  -- the compact region
  have hstay : ∀ ω (t : ℝ≥0), t ≤ σ ω → c ≤ (y + ∫ s in (0 : ℝ)..t, lY ω s) - √κ * B t ω ∧
      |B t ω| ≤ n := by
    intro ω t ht
    have hs0 := (σ ω).coe_nonneg
    have hcon := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := lY ω) (a := 0) (b := (σ ω : ℝ)) ((intervalIntegrable_iff' (by simp)).1 (hiY ω _ hs0))
    rw [uIcc_of_le hs0] at hcon
    have hBc : Continuous fun s : ℝ => B s.toNNReal ω := (h.Bc ω).comp continuous_real_toNNReal
    have hlt : ∀ s ∈ Ico (0 : ℝ) (σ ω), c ≤ (y + ∫ r in (0 : ℝ)..s, lY ω r) - √κ * B s.toNNReal ω
        ∧ |B s.toNNReal ω| ≤ n := by
      intro s hs
      obtain ⟨Fc, hb⟩ := hon ω s hs.1 hs.2
      have hss : s ∈ Icc (0 : ℝ) s := ⟨hs.1, le_rfl⟩
      have e : ∫ r in (0 : ℝ)..s, lY ω r = (2 + ry) * (∫ r in (0 : ℝ)..s, (Z W VR ζ r.toNNReal ω)⁻¹)
          + r1 * ∫ r in (0 : ℝ)..s, (U W VR ζ r.toNNReal ω)⁻¹ := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (Fc.iz.const_mul _) (Fc.iu.const_mul _)]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume (σ ω : ℝ)] with r _ hr
        rw [uIoc_of_le hs.1] at hr
        have hr' : r.toNNReal < σ ω :=
          (Real.toNNReal_lt_iff_lt_coe hr.1.le).2 (hr.2.trans_lt hs.2)
        simp only [hlY, hlYp, ENNReal.coe_lt_coe, if_pos hr', drY]
      have e2 := Fc.ze s hss
      have e3 := Fc.we s hss
      simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul] at e2
      refine ⟨?_, (hb s hss).2.2.le⟩
      have := (hb s hss).1.le
      rw [e]
      refine this.trans (le_of_eq ?_)
      linear_combination e2 - e3
    have ht' : (t : ℝ) ∈ Icc (0 : ℝ) (σ ω) := ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩
    have h00 : c ≤ (y + ∫ r in (0 : ℝ)..(0 : ℝ), lY ω r) - √κ * B (0 : ℝ).toNNReal ω ∧
        |B (0 : ℝ).toNNReal ω| ≤ n := by
      rw [intervalIntegral.integral_same, Real.toNNReal_zero, h.B0 ω]
      simpa using hcy
    have h3 := le_on_Icc_of_le_on_Ico (f := fun _ => c)
      (g := fun s => (y + ∫ r in (0 : ℝ)..s, lY ω r) - √κ * B s.toNNReal ω) continuousOn_const
      ((continuousOn_const.add hcon).sub (continuousOn_const.mul hBc.continuousOn)) h00.1
      (fun s hs => (hlt s hs).1) _ ht'
    have h4 := le_on_Icc_of_le_on_Ico (g := fun _ => (n : ℝ))
      (f := fun s => |B s.toNNReal ω|) hBc.abs.continuousOn continuousOn_const h00.2
      (fun s hs => (hlt s hs).2) _ ht'
    simp only [Real.toNNReal_coe] at h3 h4
    exact ⟨h3, h4⟩
  have hbound : ∀ ω (t : ℝ≥0), t ≤ σ ω → |∫ s in (0 : ℝ)..t, lL ω s| ≤ Kb ∧
      |∫ s in (0 : ℝ)..t, lY ω s| ≤ Kb := by
    intro ω t ht
    have ht0 := t.coe_nonneg
    have hle : (t : ℝ) ≤ σ ω := NNReal.coe_le_coe.2 ht
    have key : ∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 (σ ω) →
        (∀ s, |f s| ≤ |lL ω s| + |lY ω s|) → |∫ s in (0 : ℝ)..t, f s| ≤ Kb := by
      intro f hf hfle
      have h5 : IntervalIntegrable (fun s => |lL ω s| + |lY ω s|) volume 0 (σ ω) :=
        (hiL ω _ (σ ω).coe_nonneg).abs.add (hiY ω _ (σ ω).coe_nonneg).abs
      refine (intervalIntegral.abs_integral_le_integral_abs ht0).trans (le_trans ?_ (hsum ω))
      refine le_trans (intervalIntegral.integral_mono_on ht0
        ((hf.mono_set ?_).abs) (h5.mono_set ?_) fun s _ => hfle s)
        (intervalIntegral.integral_mono_interval le_rfl ht0 hle
          (Eventually.of_forall fun s => add_nonneg (abs_nonneg _) (abs_nonneg _)) h5)
      all_goals
        rw [uIcc_of_le ht0, uIcc_of_le (σ ω).coe_nonneg]; exact Icc_subset_Icc_right hle
    exact ⟨key _ (hiL ω _ (σ ω).coe_nonneg) (fun s => le_add_of_nonneg_right (abs_nonneg _)),
      key _ (hiY ω _ (σ ω).coe_nonneg) (fun s => le_add_of_nonneg_left (abs_nonneg _))⟩
  set R : ℝ := |q * Real.log y| + y + Kb + n with hR
  have hKb0 : 0 ≤ Kb := by positivity
  have hK : ∀ ω (t : ℝ≥0), t ≤ σ ω → (Λ t ω, B t ω) ∈ Kset (√κ) c R := by
    intro ω t ht
    obtain ⟨b1, b2⟩ := hbound ω t ht
    obtain ⟨s1, s2⟩ := hstay ω t ht
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have hq0 := abs_nonneg (q * Real.log y)
    have c1 : |q * Real.log y + ∫ s in (0 : ℝ)..t, lL ω s| ≤ R := by
      refine (abs_add_le _ _).trans ?_
      rw [hR]; linarith
    have c2 : |y + ∫ s in (0 : ℝ)..t, lY ω s| ≤ R := by
      refine (abs_add_le _ _).trans ?_
      rw [hR, abs_of_pos hy]; linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hΛco, Prod.norm_def, Prod.norm_def, Prod.norm_def]
      refine max_le (max_le c1 (max_le c2 c2)) ?_
      show |B t ω| ≤ R
      rw [hR]; linarith
    · rw [hΛco]; exact s1
    · rw [hΛco]; exact s1
  have hKU : Kset (√κ) c R ⊆ Upos (√κ) := fun P hP =>
    ⟨hc.trans_le hP.2.1, hc.trans_le hP.2.2⟩
  -- the drift vanishes
  have hdrift : ∀ ω (s : ℝ), 0 < s → s < (σ ω : ℝ) →
      itoGen (Phi (√κ) p 0) (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω) = 0 := by
    intro ω s hs hsσ
    have hsσ' : s.toNNReal < σ ω := (Real.toNNReal_lt_iff_lt_coe hs.le).2 hsσ
    rw [itoGen_Phi (hKU (hK ω _ hsσ'.le))]
    have hZ : (Λ s.toNNReal ω).2.1 - √κ * B s.toNNReal ω = Z W VR ζ s.toNNReal ω := by
      rw [hΛco]
      show (y + ∫ r in (0 : ℝ)..(s.toNNReal : ℝ), lY ω r) - √κ * B s.toNNReal ω = _
      rw [Real.coe_toNNReal s hs.le]
      obtain ⟨Fc, -⟩ := hon ω s hs.le hsσ
      have hss : s ∈ Icc (0 : ℝ) s := ⟨hs.le, le_rfl⟩
      have e : ∫ r in (0 : ℝ)..s, lY ω r = (2 + ry) * (∫ r in (0 : ℝ)..s, (Z W VR ζ r.toNNReal ω)⁻¹)
          + r1 * ∫ r in (0 : ℝ)..s, (U W VR ζ r.toNNReal ω)⁻¹ := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (Fc.iz.const_mul _) (Fc.iu.const_mul _)]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume (σ ω : ℝ)] with r _ hr
        rw [uIoc_of_le hs.le] at hr
        have hr' : r.toNNReal < σ ω :=
          (Real.toNNReal_lt_iff_lt_coe hr.1.le).2 (hr.2.trans_lt hsσ)
        simp only [hlY, hlYp, ENNReal.coe_lt_coe, if_pos hr', drY]
      have e2 := Fc.ze s hss
      have e3 := Fc.we s hss
      simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul] at e2
      rw [e]
      linear_combination -e2 + e3
    have e1 : (lam s ω).1 = drL a q (U W VR ζ s.toNNReal ω) (Z W VR ζ s.toNNReal ω) := by
      simp only [hlam, hv1, hv2, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero,
        add_zero, hlL, hlLp, ENNReal.coe_lt_coe, if_pos hsσ']
    have e2 : (lam s ω).2.1 = drY r1 ry (U W VR ζ s.toNNReal ω) (Z W VR ζ s.toNNReal ω) := by
      simp only [hlam, hv1, hv2, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
        smul_eq_mul, mul_one, mul_zero, zero_add, hlY, hlYp, ENNReal.coe_lt_coe, if_pos hsσ']
    simp only [hZ, e1, e2, Real.sq_sqrt hκ.le, zero_mul, zero_div, add_zero, mul_zero]
    refine mul_eq_zero_of_right _ ?_
    unfold drL drY
    linear_combination (Z W VR ζ s.toNNReal ω)⁻¹ ^ 2 * h1 +
      ((Z W VR ζ s.toNNReal ω)⁻¹ * (U W VR ζ s.toNNReal ω)⁻¹) * h2
  have hlami : ∀ ω, IntervalIntegrable (lam · ω) volume 0 (σ ω) := fun ω =>
    (ii_smul (hiL ω _ (σ ω).coe_nonneg) v1).add (ii_smul (hiY ω _ (σ ω).coe_nonneg) v2)
  have hnorm : ∀ ω, ∫ s in (0 : ℝ)..(σ ω), ‖lam s ω‖ ≤ Kb := by
    intro ω
    have hs0 := (σ ω).coe_nonneg
    refine (intervalIntegral.integral_mono_on hs0 (hlami ω).norm
      ((hiL ω _ hs0).abs.add (hiY ω _ hs0).abs) fun s _ => ?_).trans (hsum ω)
    have e : lam s ω = (lL ω s, lY ω s, lY ω s) := by
      simp only [hlam, hv1, hv2, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk,
        add_zero, zero_add]
    rw [e, Prod.norm_def, Prod.norm_def]
    simp only [Real.norm_eq_abs, max_self]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have hmart := martingale_itoLocalized h.bm h.Bc (isOpen_Upos (√κ)) (contDiffOn_Phi (√κ) p 0)
    (isCompact_Kset (√κ) c R) hKU hσ (Λ := Λ) (lam := lam) hΛm hlami
    (fun ω t _ => hΛint ω t) hnorm hK
  set M : ℝ≥0 → Ω → ℝ := fun t ω => Phi (√κ) p 0 (Λ (min t (σ ω)) ω, B (min t (σ ω)) ω) -
    ∫ s in (0 : ℝ)..(min t (σ ω) : ℝ≥0),
      itoGen (Phi (√κ) p 0) (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω) with hM
  have hno : ∀ ω (t : ℝ≥0), ∫ s in (0 : ℝ)..(min t (σ ω) : ℝ≥0),
      itoGen (Phi (√κ) p 0) (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω) = 0 := by
    intro ω t
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards [Measure.ae_ne volume (σ ω : ℝ)] with s hne hs
    rw [uIoc_of_le (NNReal.coe_nonneg _)] at hs
    have h5 : s ≤ (σ ω : ℝ) := hs.2.trans (NNReal.coe_le_coe.2 (min_le_right _ _))
    exact hdrift ω s hs.1 (lt_of_le_of_ne h5 hne)
  have hM0 : ∀ ω, M 0 ω = y ^ (-a) := by
    intro ω
    have h6 : min 0 (σ ω) = 0 := min_eq_left zero_le
    simp only [hM, hno, sub_zero]
    rw [h6, hΛco, h.B0 ω]
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero, Phi, mul_zero, sub_zero,
      zero_mul]
    rw [Real.rpow_def_of_pos hy, ← hpq]
    congr 1
    ring
  have hMn : ∀ ω, M n ω = atStop κ r1 ry y x c n W VR B ζ p q a ω := by
    intro ω
    have h6 : min (n : ℝ≥0) (σ ω) = σ ω := min_eq_right (h.stop_mem x hc n ω).2
    have hs0 := (σ ω).coe_nonneg
    have eL : ∫ s in (0 : ℝ)..(σ ω), lL ω s = ∫ s in (0 : ℝ)..(σ ω),
        drL a q (U W VR ζ s.toNNReal ω) (Z W VR ζ s.toNNReal ω) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (σ ω : ℝ)] with r hne hr
      rw [uIoc_of_le hs0] at hr
      have hr' : r.toNNReal < σ ω :=
        (Real.toNNReal_lt_iff_lt_coe hr.1.le).2 (lt_of_le_of_ne hr.2 hne)
      simp only [hlL, hlLp, ENNReal.coe_lt_coe, if_pos hr']
    have eY : ∫ s in (0 : ℝ)..(σ ω), lY ω s = ∫ s in (0 : ℝ)..(σ ω),
        drY r1 ry (U W VR ζ s.toNNReal ω) (Z W VR ζ s.toNNReal ω) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (σ ω : ℝ)] with r hne hr
      rw [uIoc_of_le hs0] at hr
      have hr' : r.toNNReal < σ ω :=
        (Real.toNNReal_lt_iff_lt_coe hr.1.le).2 (lt_of_le_of_ne hr.2 hne)
      simp only [hlY, hlYp, ENNReal.coe_lt_coe, if_pos hr']
    simp only [hM, hno, sub_zero]
    rw [h6, hΛco, eL, eY]
    simp only [Phi, zero_mul, add_zero, atStop, ← hσdef]
  have hMi := hmart.integrable n
  have hE := hmart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ n) (MeasurableSet.univ)
  rw [setIntegral_univ, setIntegral_univ] at hE
  change ∫ ω, M 0 ω ∂P = ∫ ω, M n ω ∂P at hE
  change Integrable (M n) P at hMi
  rw [integral_congr_ae (Eventually.of_forall hMn)] at hE
  rw [integral_congr_ae (Eventually.of_forall hM0), integral_const, probReal_univ, one_smul] at hE
  exact ⟨hMi.congr (Eventually.of_forall hMn), hE.symm⟩

/-! ### The estimate -/

theorem hit_le [IsProbabilityMeasure P] (h : Good κ r1 ry y P 𝓕 W VL VR B ζ) (hκ : 0 < κ)
    (hr1 : -2 < r1) (hr : κ / 2 - 4 < r1 + ry) (hx : 0 < x) (hxy : x < y) :
    P (HitsBefore W ζ x y) ≤ ENNReal.ofReal (((y - x) / y) ^ exponent κ r1 ry) := by
  have hy : 0 < y := hx.trans hxy
  have hyx : 0 < y - x := sub_pos.2 hxy
  set a := exponent κ r1 ry with ha
  have ha0 : 0 < a := exponent_pos hκ hr1 hr
  set p : ℝ := (κ - 8 - 2 * (r1 + ry)) / κ with hp
  set q : ℝ := (κ - 8 - 2 * (r1 + ry)) * r1 / (2 * κ) with hq
  have h1 : -2 * a + p * (2 + ry) + κ * p * (p - 1) / 2 = 0 := by
    rw [ha, hp, exponent]; field_simp; ring
  have h2 : -2 * q + p * r1 = 0 := by rw [hq, hp]; field_simp; ring
  have hpq : p + q = -a := by rw [ha, hp, hq, exponent]; field_simp; ring
  set c : ℕ → ℝ := fun n => y / ((n : ℝ) + 2) with hcd
  have hc : ∀ n, 0 < c n := fun n => by positivity
  have hcy : ∀ n, c n ≤ y := fun n =>
    div_le_self hy.le (by linarith [n.cast_nonneg (α := ℝ)])
  set A : ℕ → Set Ω := fun n =>
    {ω | (y - x) ^ (-a) ≤ atStop κ r1 ry y x (c n) n W VR B ζ p q a ω} with hA
  have hmarkov : ∀ n, P (A n) ≤ ENNReal.ofReal (((y - x) / y) ^ a) := by
    intro n
    obtain ⟨hi, he⟩ := expect_atStop h hκ (hc n) (hcy n) x n h1 h2 hpq
    have hm := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (f := atStop κ r1 ry y x (c n) n W VR B ζ p q a)
      (Eventually.of_forall fun ω => (Real.exp_pos _).le) hi ((y - x) ^ (-a))
    rw [he] at hm
    have h3 : 0 < (y - x) ^ (-a) := Real.rpow_pos_of_pos hyx _
    have h4 : P.real (A n) ≤ ((y - x) / y) ^ a := by
      have e : ((y - x) / y) ^ a = y ^ (-a) / (y - x) ^ (-a) := by
        rw [Real.div_rpow hyx.le hy.le, Real.rpow_neg hy.le, Real.rpow_neg hyx.le, inv_div_inv]
      rw [e, le_div_iff₀ h3, mul_comm]
      exact hm
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h4
  have hsub : HitsBefore W ζ x y ⊆ ⋃ N, ⋂ n ∈ Ici N, A n := by
    rintro ω ⟨s, hsζ, hay, hnx⟩
    obtain ⟨hw0, -, -, hcw, -⟩ := h.path ω
    have hs0 := s.coe_nonneg
    have hsζ' : (((s : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < ζ ω := by rwa [Real.toNNReal_coe]
    have F := h.facts ω hs0 hsζ'
    have hwc : ContinuousOn (fun u : ℝ => W u.toNNReal ω) (Icc 0 (s : ℝ)) :=
      hcw.comp continuous_real_toNNReal.continuousOn fun u hu =>
        (ENNReal.coe_le_coe.2 ((Real.toNNReal_le_iff_le_coe).2 hu.2)).trans_lt hsζ
    have hw00 : W (0 : ℝ).toNNReal ω = 0 := by rw [Real.toNNReal_zero]; exact hw0
    obtain ⟨τ, hτ, m, hm0, d, hd0, huτ, hzτ, hzm, hzd⟩ :=
      exists_time F hs0 hx hxy hwc hw00 hay hnx
    have hBc : Continuous fun u : ℝ => B u.toNNReal ω := (h.Bc ω).comp continuous_real_toNNReal
    obtain ⟨b1, -, hb1⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hs0)
      (hBc.abs.continuousOn (s := Icc 0 (s : ℝ)))
    set Mb := |B b1.toNNReal ω| with hMb
    have htend : Tendsto c atTop (𝓝 0) := by
      have h8 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun n => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have h9 := h8.const_mul y
      rw [mul_zero] at h9
      exact h9.congr fun n => by rw [hcd]; ring
    have hev : ∀ᶠ n : ℕ in atTop, c n < min m d ∧ (s : ℝ) < n ∧ Mb < n :=
      (htend.eventually (eventually_lt_nhds (lt_min hm0 hd0))).and
        ((tendsto_natCast_atTop_atTop.eventually_gt_atTop (s : ℝ)).and
          (tendsto_natCast_atTop_atTop.eventually_gt_atTop Mb))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => ?_⟩
    obtain ⟨hcm, hsn, hMn⟩ := hN n hn
    have hcm1 : c n < m := hcm.trans_le (min_le_left _ _)
    have hcd1 : c n < d := hcm.trans_le (min_le_right _ _)
    set τ' := τ.toNNReal with hτ'
    have hτ'c : (τ' : ℝ) = τ := Real.coe_toNNReal τ hτ.1
    have hτ's : τ' ≤ s := Real.toNNReal_le_iff_le_coe.2 hτ.2
    -- `g'` computed with the cut
    have hEc : ∀ t : ℝ≥0, (t : ℝ) ≤ τ → Ec W VR ζ (c n) ω t =
        Real.exp (-∫ r in (0 : ℝ)..t, 2 / Z W VR ζ r.toNNReal ω ^ 2) := by
      intro t ht
      unfold Ec
      congr 2
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le t.coe_nonneg] at hr
      have : m ≤ Z W VR ζ r.toNNReal ω := hzm r ⟨hr.1, hr.2.trans (ht.trans hτ.2)⟩
      simp only [max_eq_left (hcm1.le.trans this)]
    have hbadτ : τ' ∈ Bad W VR B ζ y x (c n) n ω := by
      refine Or.inr ((min_le_right _ _).trans ((min_le_right _ _).trans (max_le huτ ?_)))
      rw [hEc τ' hτ'c.le, hτ'c]
      exact sub_nonpos.2 hzτ
    set σ := stop W VR B ζ y x (c n) n ω with hσ
    have hστ : σ ≤ τ' := csInf_le (OrderBot.bddBelow _) hbadτ
    have hσs : (σ : ℝ) ≤ s := NNReal.coe_le_coe.2 (hστ.trans hτ's)
    have hστr : (σ : ℝ) ≤ τ := hτ'c ▸ NNReal.coe_le_coe.2 hστ
    have hσζ : (σ : ℝ≥0∞) < ζ ω := (ENNReal.coe_le_coe.2 (hστ.trans hτ's)).trans_lt hsζ
    have hmem := (h.stop_mem x (hc n) n ω).1
    have hF0 : Fn W VR B ζ y x (c n) n ω σ ≤ 0 := hmem.resolve_left (not_le.2 hσζ)
    have hσI : (σ : ℝ) ∈ Icc (0 : ℝ) s := ⟨σ.coe_nonneg, hσs⟩
    have eσ : (σ : ℝ).toNNReal = σ := Real.toNNReal_coe
    have hzσ : m ≤ Z W VR ζ σ ω := by simpa only [eσ] using hzm _ hσI
    have hdσ : d ≤ Z W VR ζ σ ω - U W VR ζ σ ω := by
      simpa only [eσ] using hzd (σ : ℝ) ⟨σ.coe_nonneg, hστr⟩
    have hBσ : |B σ ω| ≤ Mb := by simpa only [mem_setOf_eq, eσ, hMb] using hb1 hσI
    have hmax : max (U W VR ζ σ ω)
        (Z W VR ζ σ ω - U W VR ζ σ ω - (y - x) * Ec W VR ζ (c n) ω σ) ≤ 0 := by
      have p1 : 0 < Z W VR ζ σ ω - c n := by linarith
      have p2 : 0 < Z W VR ζ σ ω - U W VR ζ σ ω - c n := by linarith
      have p3 : (0 : ℝ) < n - σ := by
        have : (σ : ℝ) < n := hσs.trans_lt hsn
        linarith
      have p4 : (0 : ℝ) < n - |B σ ω| := by linarith
      unfold Fn at hF0
      rcases min_le_iff.1 hF0 with h5 | h5
      · exact absurd h5 (not_le.2 (lt_min p1 p2))
      rcases min_le_iff.1 h5 with h6 | h6
      · exact absurd h6 (not_le.2 (lt_min p3 p4))
      exact h6
    have huσ : U W VR ζ σ ω = 0 := by
      refine le_antisymm ((le_max_left _ _).trans hmax) ?_
      simpa only [eσ] using F.u0 _ hσI
    set I := ∫ r in (0 : ℝ)..σ, (Z W VR ζ r.toNNReal ω ^ 2)⁻¹ with hI
    have hzsmall : Z W VR ζ σ ω ≤ (y - x) * Real.exp (-(2 * I)) := by
      have h7 := sub_nonpos.1 ((le_max_right _ _).trans hmax)
      rw [huσ, sub_zero, hEc σ hστr] at h7
      simpa only [div_eq_mul_inv, intervalIntegral.integral_const_mul] using h7
    -- the value of the martingale there
    have hsubI : Icc (0 : ℝ) σ ⊆ Icc 0 (s : ℝ) := Icc_subset_Icc_right hσs
    have hu0σ : uIcc (0 : ℝ) σ ⊆ uIcc 0 (s : ℝ) := by
      rw [uIcc_of_le σ.coe_nonneg, uIcc_of_le hs0]; exact hsubI
    have hiu := F.iu.mono_set hu0σ
    have hiz := F.iz.mono_set hu0σ
    have hzpos : ∀ r ∈ Icc (0 : ℝ) σ, 0 < Z W VR ζ r.toNNReal ω := fun r hr =>
      hm0.trans_le (hzm r (hsubI hr))
    have hz0 : Z W VR ζ (0 : ℝ).toNNReal ω = y := by
      have h00 : (0 : ℝ) ∈ Icc 0 (s : ℝ) := ⟨le_rfl, hs0⟩
      rw [F.ze 0 h00, intervalIntegral.integral_same, hw00]; ring
    have hu00 : U W VR ζ (0 : ℝ).toNNReal ω = 0 := by
      have h00 : (0 : ℝ) ∈ Icc 0 (s : ℝ) := ⟨le_rfl, hs0⟩
      rw [F.ue 0 h00, intervalIntegral.integral_same, hw00]; ring
    have hD : ∀ r ∈ Icc (0 : ℝ) σ, Z W VR ζ r.toNNReal ω - U W VR ζ r.toNNReal ω =
        y + 2 * (∫ v in (0 : ℝ)..r, (Z W VR ζ v.toNNReal ω)⁻¹) -
          2 * ∫ v in (0 : ℝ)..r, (U W VR ζ v.toNNReal ω)⁻¹ := by
      intro r hr
      have e1 := F.ue r (hsubI hr)
      have e2 := F.ze r (hsubI hr)
      simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul] at e1 e2
      linarith
    have hlog : Real.log (Z W VR ζ σ ω) = Real.log y -
        2 * ∫ v in (0 : ℝ)..σ, (Z W VR ζ v.toNNReal ω)⁻¹ * (U W VR ζ v.toNNReal ω)⁻¹ := by
      have := log_eq (u := fun v : ℝ => U W VR ζ v.toNNReal ω)
        (z := fun v : ℝ => Z W VR ζ v.toNNReal ω) (y := y) (t := σ) (d := d) σ.coe_nonneg hd0 hiu hiz
        hD (fun r hr => hzd r ⟨hr.1, hr.2.trans hστr⟩)
        (by simp only [hz0, hu00, sub_zero])
        (by
          filter_upwards [F.ne] with v hv hvI
          exact ⟨hv ⟨hvI.1, hvI.2.trans hσs⟩, (hzpos v (Ioc_subset_Icc_self hvI)).ne'⟩)
      simpa only [eσ, huσ, sub_zero] using this
    have hz2c : ContinuousOn (fun v : ℝ => (Z W VR ζ v.toNNReal ω ^ 2)⁻¹) (uIcc 0 (σ : ℝ)) := by
      rw [uIcc_of_le σ.coe_nonneg]
      exact ((F.zc.mono hsubI).pow 2).inv₀ fun r hr => (pow_pos (hzpos r hr) 2).ne'
    have hzuc : IntervalIntegrable
        (fun v : ℝ => (Z W VR ζ v.toNNReal ω)⁻¹ * (U W VR ζ v.toNNReal ω)⁻¹) volume 0 σ := by
      refine hiu.continuousOn_mul ?_
      rw [uIcc_of_le σ.coe_nonneg]
      exact (F.zc.mono hsubI).inv₀ fun r hr => (hzpos r hr).ne'
    have eL : ∫ v in (0 : ℝ)..σ, drL a q (U W VR ζ v.toNNReal ω) (Z W VR ζ v.toNNReal ω) =
        -2 * a * I - 2 * q * ∫ v in (0 : ℝ)..σ,
          (Z W VR ζ v.toNNReal ω)⁻¹ * (U W VR ζ v.toNNReal ω)⁻¹ := by
      rw [hI, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hz2c.intervalIntegrable.const_mul _) (hzuc.const_mul _)]
      refine intervalIntegral.integral_congr fun v _ => ?_
      simp only [drL, inv_pow]
    have eY : (y + ∫ v in (0 : ℝ)..σ, drY r1 ry (U W VR ζ v.toNNReal ω) (Z W VR ζ v.toNNReal ω)) -
        √κ * B σ ω = Z W VR ζ σ ω := by
      have e : ∫ v in (0 : ℝ)..σ, drY r1 ry (U W VR ζ v.toNNReal ω) (Z W VR ζ v.toNNReal ω) =
          (2 + ry) * (∫ v in (0 : ℝ)..σ, (Z W VR ζ v.toNNReal ω)⁻¹)
            + r1 * ∫ v in (0 : ℝ)..σ, (U W VR ζ v.toNNReal ω)⁻¹ := by
        unfold drY
        rw [intervalIntegral.integral_add (hiz.const_mul _) (hiu.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have e2 := F.ze σ hσI
      have e3 := F.we σ hσI
      simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul] at e2
      simp only [eσ] at e2 e3
      rw [e]
      linear_combination -e2 + e3
    show (y - x) ^ (-a) ≤ atStop κ r1 ry y x (c n) n W VR B ζ p q a ω
    unfold atStop
    rw [← hσ, eL, eY, Real.rpow_def_of_pos hyx]
    refine Real.exp_le_exp.2 ?_
    have hzσ0 : 0 < Z W VR ζ σ ω := hm0.trans_le hzσ
    have h8 : Real.log (Z W VR ζ σ ω) ≤ Real.log (y - x) - 2 * I := by
      refine (Real.log_le_log hzσ0 hzsmall).trans_eq ?_
      rw [Real.log_mul hyx.ne' (Real.exp_ne_zero _), Real.log_exp]
      ring
    have h9 := mul_le_mul_of_nonneg_left h8 ha0.le
    have e10 : q * Real.log y + (-2 * a * I - 2 * q * ∫ v in (0 : ℝ)..σ,
          (Z W VR ζ v.toNNReal ω)⁻¹ * (U W VR ζ v.toNNReal ω)⁻¹) +
        p * Real.log (Z W VR ζ σ ω) = -2 * a * I - a * Real.log (Z W VR ζ σ ω) := by
      linear_combination -q * hlog + Real.log (Z W VR ζ σ ω) * hpq
    rw [e10]
    linarith
  have hmono : Monotone fun N => ⋂ n ∈ Ici N, A n := fun N M hNM =>
    biInter_subset_biInter_left (Ici_subset_Ici.2 hNM)
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le fun N => (measure_mono (biInter_subset_of_mem self_mem_Ici)).trans (hmarkov N)

/-- **The two-weight estimate at a fixed boundary point.** -/
theorem twoWeightHit_proved : TwoWeightHitStmt := by
  intro κ r1 ry y hκ hr1 hr hy Ω _ P _ 𝓕 W VL VR B ζ hE x hx hxy
  obtain ⟨hbm, haW, -, haV, hpath⟩ := hE
  have hgood : ∀ᵐ ω ∂P, Continuous (B · ω) ∧ B 0 ω = 0 ∧
      IsIntegratedSLEPath κ ![] ![0, y] ![] ![r1, ry] (W · ω) (fun i t => VL i t ω)
        (fun i t => VR i t ω) (B · ω) (ζ ω) := by
    filter_upwards [hbm.1.cont, hbm.1.toIsPreBrownianReal.eval_zero_ae_eq_zero, hpath]
      with ω h1 h2 h3 using ⟨h1, h2, h3⟩
  set N := toMeasurable P {ω | ¬ (Continuous (B · ω) ∧ B 0 ω = 0 ∧
    IsIntegratedSLEPath κ ![] ![0, y] ![] ![r1, ry] (W · ω) (fun i t => VL i t ω)
      (fun i t => VR i t ω) (B · ω) (ζ ω))} with hN
  have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hgood
  set G : Set Ω := Nᶜ with hG
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff]
    simpa only [hG, mem_compl_iff, not_not, setOf_mem_eq] using hN0
  have hGp : ∀ ω ∈ G, Continuous (B · ω) ∧ B 0 ω = 0 ∧
      IsIntegratedSLEPath κ ![] ![0, y] ![] ![r1, ry] (W · ω) (fun i t => VL i t ω)
        (fun i t => VR i t ω) (B · ω) (ζ ω) := fun ω hω => by
    by_contra hc
    exact hω (subset_toMeasurable _ _ hc)
  have hmp := InteractingSLE.Sec2.T24Bridge.measurePreserving_conull_subtype hGm hGae
  haveI : IsProbabilityMeasure (P.comap ((↑) : G → Ω)) := ⟨by
    rw [← preimage_univ (f := ((↑) : G → Ω)),
      hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet, measure_univ]⟩
  have hbm' := InteractingSLE.ZhanGT4.A1Dual.isFilteredBrownianReal_comap
    (π := ((↑) : G → Ω)) measurable_subtype_coe hmp.map_eq hbm
  have hpull : ∀ (X : ℝ≥0 → Ω → ℝ), AdaptedBefore 𝓕 ζ X → ∀ (t : ℝ≥0) (A : Set ℝ),
      MeasurableSet A → MeasurableSet[(𝓕 t).comap ((↑) : G → Ω)]
        {g : G | (t : ℝ≥0∞) < ζ g ∧ X t g ∈ A} := fun X hX t A hA => ⟨_, hX t A hA, rfl⟩
  have key := hit_le (P := P.comap ((↑) : G → Ω)) (W := fun t (g : G) => W t g)
    (VL := fun i t (g : G) => VL i t g) (VR := fun i t (g : G) => VR i t g)
    (B := fun t (g : G) => B t g) (ζ := fun g : G => ζ g) (x := x) (r1 := r1) (ry := ry) (y := y)
    ⟨hbm', fun g => (hGp g g.2).1, fun g => (hGp g g.2).2.1, hpull W haW,
      fun i => hpull (VR i) (haV i), fun g => (hGp g g.2).2.2⟩ hκ hr1 hr hx hxy
  refine le_trans (le_of_eq ?_) key
  show P (HitsBefore W ζ x y) =
    (P.comap ((↑) : G → Ω)) (((↑) : G → Ω) ⁻¹' HitsBefore W ζ x y)
  rw [comap_subtype_coe_apply hGm, Subtype.image_preimage_coe, inter_comm]
  refine (measure_inter_conull ?_).symm
  rw [hG, compl_compl]; exact hN0

theorem noAccumulation_proved : NoAccumulationStmt := noAccumulation_of_hit twoWeightHit_proved

end IGBlueprint.Lib.BoundaryPoint

#print axioms IGBlueprint.Lib.BoundaryPoint.twoWeightHit_proved
#print axioms IGBlueprint.Lib.BoundaryPoint.noAccumulation_proved
