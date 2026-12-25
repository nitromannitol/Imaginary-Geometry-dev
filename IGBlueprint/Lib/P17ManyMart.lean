import IGBlueprint.Lib.ExtMillerWuMart
import IGBlueprint.Lib.ExtMillerWuIto

/-!
# The martingale with a general further drift

`Y t = y + ∫ (b I + S) - √κ B t` with `I = 1 / Y` before the stopping time `σ`, and `S` any progressive process with bounded
integral. If `-2 a + p b + κ p (p - 1) / 2 = 0`, then `exp (∫ (-2 a I² - p I S)) Y ^ p` at time `σ` has mean `y ^ p`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.BoundaryPoint.Many

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.Ito InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.ExtMillerWu
open scoped NNReal ENNReal

/-- `{s < σ}` is progressive. -/
theorem manyBefore {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0}
    (hσ : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | t < σ ω}) (i : ℝ≥0) :
    MeasurableSet[@Prod.instMeasurableSpace (Iic i) Ω _ (𝓕 i)] {q : Iic i × Ω | (q.1 : ℝ≥0) < σ q.2} := by
  letI : MeasurableSpace Ω := 𝓕 i
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have e : {q : Iic i × Ω | (q.1 : ℝ≥0) < σ q.2} =
      (⋃ r ∈ D ∩ Iic i, {q : Iic i × Ω | (q.1 : ℝ≥0) < r ∧ r < σ q.2}) ∪ {q : Iic i × Ω | (q.1 : ℝ≥0) = i ∧ i < σ q.2} := by
    ext ⟨⟨s, hs⟩, ω⟩
    simp only [mem_setOf_eq, mem_union, mem_iUnion, exists_prop]
    constructor
    · intro h
      rcases (mem_Iic.1 hs).eq_or_lt with h1 | h1
      · exact Or.inr ⟨h1, h1 ▸ h⟩
      · obtain ⟨r, hrD, hr⟩ := hDd.exists_between (lt_min h h1)
        exact Or.inl ⟨r, ⟨hrD, (hr.2.trans_le (min_le_right _ _)).le⟩, hr.1, hr.2.trans_le (min_le_left _ _)⟩
    · rintro (⟨r, -, h1, h2⟩ | ⟨h1, h2⟩)
      · exact h1.trans h2
      · rw [h1]; exact h2
  rw [e]
  have h1 : Measurable fun q : Iic i × Ω => (q.1 : ℝ≥0) := measurable_subtype_coe.comp measurable_fst
  refine MeasurableSet.union (MeasurableSet.biUnion (hDc.mono inter_subset_left) fun r hr => ?_) ?_
  · exact (measurableSet_lt h1 measurable_const).inter (measurable_snd (𝓕.mono hr.2 _ (hσ r)))
  · exact (measurableSet_eq_fun h1 measurable_const).inter (measurable_snd (hσ i))

/-- The paths of a progressive process are measurable. -/
theorem manyPath {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → Ω → ℝ}
    (hf : IsStronglyProgressive 𝓕 f) (ω : Ω) : Measurable fun s : ℝ≥0 => f s ω := by
  intro A hA
  have e : (fun s => f s ω) ⁻¹' A = ⋃ n : ℕ, Subtype.val '' ((fun q : Iic (n : ℝ≥0) => f q ω) ⁻¹' A) := by
    ext s
    simp only [mem_preimage, mem_iUnion, mem_image]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_ge s
      exact ⟨n, ⟨s, hn⟩, h, rfl⟩
    · rintro ⟨n, q, h, rfl⟩
      exact h
  rw [e]
  refine MeasurableSet.iUnion fun n => measurableSet_Iic.subtype_image ?_
  have h2 : Measurable fun q : Iic (n : ℝ≥0) => f q ω := by
    letI : MeasurableSpace Ω := 𝓕 n
    have h1 : Measurable fun q : Iic (n : ℝ≥0) × Ω => f q.1 q.2 := (hf n).measurable
    exact h1.comp (measurable_id.prodMk measurable_const)
  exact h2 hA

theorem manySmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (v : E) : IntervalIntegrable (fun s => f s • v) volume a b :=
  ⟨Integrable.smul_const hf.1 v, Integrable.smul_const hf.2 v⟩

/-- The process `y + ∫ (b I + S) - √κ B`. -/
noncomputable def lineY {Ω : Type*} (κ y b : ℝ) (I S B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  y + (∫ s in (0 : ℝ)..t, (b * I s.toNNReal ω + S s.toNNReal ω)) - √κ * B t ω

theorem expect_line {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0)
    {κ y b a p c R : ℝ} (hκ : 0 < κ) (hc : 0 < c) (h1 : -2 * a + p * b + κ * p * (p - 1) / 2 = 0) (n : ℕ)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) (hσn : ∀ ω, σ ω ≤ n)
    {I S : ℝ≥0 → Ω → ℝ} (hI : IsStronglyProgressive 𝓕 I) (hS : IsStronglyProgressive 𝓕 S)
    (hIc : ∀ ω t, |I t ω| ≤ c⁻¹) (hSi : ∀ ω, IntervalIntegrable (fun s => S s.toNNReal ω) volume 0 (σ ω))
    (hSR : ∀ ω, ∫ s in (0 : ℝ)..σ ω, |S s.toNNReal ω| ≤ R) (hBn : ∀ ω, ∀ t ≤ σ ω, |B t ω| ≤ n)
    (hY : ∀ ω, ∀ t ≤ σ ω, c ≤ lineY κ y b I S B t ω) (hYI : ∀ ω, ∀ t < σ ω, I t ω = (lineY κ y b I S B t ω)⁻¹) :
    Integrable (fun ω => Real.exp (∫ s in (0 : ℝ)..σ ω, (-2 * a * I s.toNNReal ω ^ 2 - p * (I s.toNNReal ω * S s.toNNReal ω))) *
        lineY κ y b I S B (σ ω) ω ^ p) P ∧
      ∫ ω, Real.exp (∫ s in (0 : ℝ)..σ ω, (-2 * a * I s.toNNReal ω ^ 2 - p * (I s.toNNReal ω * S s.toNNReal ω))) *
        lineY κ y b I S B (σ ω) ω ^ p ∂P = y ^ p := by
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  have hσt : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | t < σ ω} := fun t => by
    have : {ω | t < σ ω} = {ω | (σ ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}ᶜ := by
      ext ω
      simp only [mem_setOf_eq, mem_compl_iff, WithTop.coe_le_coe, not_le]
    rw [this]; exact (hσ t).compl
  have hy : 0 < y := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    have := hY ω 0 zero_le
    simp only [lineY, NNReal.coe_zero, intervalIntegral.integral_same, hB0 ω, mul_zero, sub_zero, add_zero] at this
    exact hc.trans_le this
  have hp1 : ∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) → IsStronglyProgressive 𝓕
      fun t ω => if t < σ ω then f (I t ω) (S t ω) else 0 := by
    intro f hf i
    have hu : Measurable[@Prod.instMeasurableSpace (Iic i) Ω _ (𝓕 i)] fun q : Iic i × Ω => I q.1 q.2 := (hI i).measurable
    have hz : Measurable[@Prod.instMeasurableSpace (Iic i) Ω _ (𝓕 i)] fun q : Iic i × Ω => S q.1 q.2 := (hS i).measurable
    exact (Measurable.ite (manyBefore hσt i) (hf.comp (hu.prodMk hz)) measurable_const).stronglyMeasurable
  -- the drifts, cut at the stopping time
  set gL : ℝ → ℝ → ℝ := fun u v => -2 * a * u ^ 2 - p * (u * v) with hgL
  set gY : ℝ → ℝ → ℝ := fun u v => b * u + v with hgY
  have hPL := hp1 gL (by simp only [hgL, Function.uncurry_def]; fun_prop)
  have hPY := hp1 gY (by simp only [hgY, Function.uncurry_def]; fun_prop)
  set lL : Ω → ℝ → ℝ := fun ω s => if s.toNNReal < σ ω then gL (I s.toNNReal ω) (S s.toNNReal ω) else 0 with hlL
  set lY : Ω → ℝ → ℝ := fun ω s => if s.toNNReal < σ ω then gY (I s.toNNReal ω) (S s.toNNReal ω) else 0 with hlY
  have hmL : ∀ ω, Measurable (lL ω) := fun ω => (manyPath hPL ω).comp measurable_real_toNNReal
  have hmY : ∀ ω, Measurable (lY ω) := fun ω => (manyPath hPY ω).comp measurable_real_toNNReal
  have hzero : ∀ ω (s : ℝ), (σ ω : ℝ) ≤ s → lL ω s = 0 ∧ lY ω s = 0 := by
    intro ω s hs
    have : ¬ s.toNNReal < σ ω := not_lt.2 ((Real.le_toNNReal_iff_coe_le ((σ ω).coe_nonneg.trans hs)).2 hs)
    exact ⟨if_neg this, if_neg this⟩
  set A : ℝ := 2 * |a| * c⁻¹ ^ 2 + |b| * c⁻¹ with hA
  set D : ℝ := |p| * c⁻¹ + 1 with hD
  have hA0 : 0 ≤ A := by positivity
  have hD0 : 0 ≤ D := by positivity
  have hbd : ∀ ω (s : ℝ), |lL ω s| + |lY ω s| ≤ A + D * |S s.toNNReal ω| := by
    intro ω s
    by_cases h : s.toNNReal < σ ω
    · simp only [hlL, hlY, if_pos h, hgL, hgY]
      have hi := hIc ω s.toNNReal
      have hS0 := abs_nonneg (S s.toNNReal ω)
      have e1 : |-2 * a * I s.toNNReal ω ^ 2 - p * (I s.toNNReal ω * S s.toNNReal ω)| ≤
          2 * |a| * c⁻¹ ^ 2 + |p| * (c⁻¹ * |S s.toNNReal ω|) := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_neg, abs_two, abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hi 2) (by positivity)
        · rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi hS0) (abs_nonneg _)
      have e2 : |b * I s.toNNReal ω + S s.toNNReal ω| ≤ |b| * c⁻¹ + |S s.toNNReal ω| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
      refine (add_le_add e1 e2).trans (le_of_eq ?_)
      rw [hA, hD]; ring
    · simp only [hlL, hlY, if_neg h, abs_zero, add_zero]
      positivity
  have hdom : ∀ ω, IntervalIntegrable (fun s => A + D * |S s.toNNReal ω|) volume 0 (σ ω) := fun ω =>
    intervalIntegrable_const.add ((hSi ω).abs.const_mul D)
  have hint : ∀ ω (f : ℝ → ℝ), Measurable f → (∀ s, |f s| ≤ |lL ω s| + |lY ω s|) →
      (∀ s, (σ ω : ℝ) ≤ s → f s = 0) → ∀ t : ℝ, 0 ≤ t → IntervalIntegrable f volume 0 t := by
    intro ω f hf hb h0 t ht
    have hs0 := (σ ω).coe_nonneg
    have h1' : IntervalIntegrable f volume 0 (σ ω) :=
      IntervalIntegrable.mono_fun' (hdom ω) hf.aestronglyMeasurable
        (Eventually.of_forall fun s => (hb s).trans (hbd ω s))
    rcases le_total t (σ ω) with hle | hle
    · exact h1'.mono_set (by
        rw [uIcc_of_le ht, uIcc_of_le hs0]; exact Icc_subset_Icc_right hle)
    · refine h1'.trans ((IntervalIntegrable.zero (a := (σ ω : ℝ)) (b := t) (μ := volume)).congr fun s hs => ?_)
      rw [uIoc_of_le hle] at hs
      exact (h0 s hs.1.le).symm
  have hiL : ∀ ω (t : ℝ), 0 ≤ t → IntervalIntegrable (lL ω) volume 0 t := fun ω =>
    hint ω _ (hmL ω) (fun s => le_add_of_nonneg_right (abs_nonneg _)) (fun s hs => (hzero ω s hs).1)
  have hiY : ∀ ω (t : ℝ), 0 ≤ t → IntervalIntegrable (lY ω) volume 0 t := fun ω =>
    hint ω _ (hmY ω) (fun s => le_add_of_nonneg_left (abs_nonneg _)) (fun s hs => (hzero ω s hs).2)
  set Kb : ℝ := A * n + D * R with hKbd
  have hsum : ∀ ω, ∫ s in (0 : ℝ)..(σ ω), (|lL ω s| + |lY ω s|) ≤ Kb := by
    intro ω
    have hs0 := (σ ω).coe_nonneg
    refine (intervalIntegral.integral_mono_on hs0 ((hiL ω _ hs0).abs.add (hiY ω _ hs0).abs) (hdom ω)
      fun s _ => hbd ω s).trans ?_
    rw [intervalIntegral.integral_add intervalIntegrable_const ((hSi ω).abs.const_mul D),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, sub_zero, hKbd, mul_comm (σ ω : ℝ)]
    have : (σ ω : ℝ) ≤ n := by exact_mod_cast hσn ω
    exact add_le_add (mul_le_mul_of_nonneg_left this hA0) (mul_le_mul_of_nonneg_left (hSR ω) hD0)
  -- the uncut and the cut integrals agree up to the stopping time
  have hcutI : ∀ ω (g : ℝ → ℝ → ℝ) (t : ℝ≥0), t ≤ σ ω →
      ∫ s in (0 : ℝ)..t, (if s.toNNReal < σ ω then g (I s.toNNReal ω) (S s.toNNReal ω) else 0) =
        ∫ s in (0 : ℝ)..t, g (I s.toNNReal ω) (S s.toNNReal ω) := by
    intro ω g t ht
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (σ ω : ℝ)] with r hne hr
    rw [uIoc_of_le t.coe_nonneg] at hr
    have hr' : r.toNNReal < σ ω :=
      (Real.toNNReal_lt_iff_lt_coe hr.1.le).2 (lt_of_le_of_ne (hr.2.trans (NNReal.coe_le_coe.2 ht)) hne)
    rw [if_pos hr']
  have hline : ∀ ω (t : ℝ≥0), t ≤ σ ω → (y + ∫ s in (0 : ℝ)..t, lY ω s) - √κ * B t ω = lineY κ y b I S B t ω := by
    intro ω t ht
    simp only [lineY, hlY]
    rw [hcutI ω gY t ht]
  have hbound : ∀ ω (t : ℝ≥0), t ≤ σ ω → |∫ s in (0 : ℝ)..t, lL ω s| ≤ Kb ∧ |∫ s in (0 : ℝ)..t, lY ω s| ≤ Kb := by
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
  -- the three coordinates
  set v1 : Co := (1, 0, 0) with hv1
  set v2 : Co := (0, 1, 1) with hv2
  set lam : ℝ → Ω → Co := fun s ω => lL ω s • v1 + lY ω s • v2 with hlam
  set Λ0 : Co := (0, y, y) with hΛ0
  set Λ : ℝ≥0 → Ω → Co := fun t ω =>
    Λ0 + ((∫ s in (0 : ℝ)..t, lL ω s) • v1 + (∫ s in (0 : ℝ)..t, lY ω s) • v2) with hΛ
  have hΛco : ∀ t ω, Λ t ω = (∫ s in (0 : ℝ)..t, lL ω s, y + ∫ s in (0 : ℝ)..t, lY ω s, y + ∫ s in (0 : ℝ)..t, lY ω s) := by
    intro t ω
    simp only [hΛ, hΛ0, hv1, hv2, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add]
  have hΛint : ∀ ω (t : ℝ≥0), Λ t ω = Λ 0 ω + ∫ s in (0 : ℝ)..t, lam s ω := by
    intro ω t
    have h0 : Λ 0 ω = Λ0 := by
      simp only [hΛ, NNReal.coe_zero, intervalIntegral.integral_same, zero_smul, add_zero]
    rw [h0]
    simp only [hΛ, hlam]
    rw [intervalIntegral.integral_add (manySmul (hiL ω t t.coe_nonneg) v1) (manySmul (hiY ω t t.coe_nonneg) v2),
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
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
      rw [hcut ω _ (hiL ω) (fun s hs => (hzero ω s hs).1), hcut ω _ (hiY ω) (fun s hs => (hzero ω s hs).2)]
    rw [e]
    have m1 : Measurable[𝓕 t] fun ω => ∫ s in (0 : ℝ)..t, lL ω s :=
      Sys.int_adapted hPL (g := lL) (fun ω r => by simp only [hlL, Real.toNNReal_coe]) t
    have m2 : Measurable[𝓕 t] fun ω => ∫ s in (0 : ℝ)..t, lY ω s :=
      Sys.int_adapted hPY (g := lY) (fun ω r => by simp only [hlY, Real.toNNReal_coe]) t
    simp only [hΛco]
    exact m1.prodMk ((measurable_const.add m2).prodMk (measurable_const.add m2))
  set R' : ℝ := y + Kb + n with hR
  have hK : ∀ ω (t : ℝ≥0), t ≤ σ ω → (Λ t ω, B t ω) ∈ Kset (√κ) c R' := by
    intro ω t ht
    obtain ⟨b1, b2⟩ := hbound ω t ht
    have s1 : c ≤ (y + ∫ s in (0 : ℝ)..t, lY ω s) - √κ * B t ω := (hY ω t ht).trans_eq (hline ω t ht).symm
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have hKb0 : 0 ≤ Kb := (abs_nonneg _).trans b1
    have c1 : |∫ s in (0 : ℝ)..t, lL ω s| ≤ R' := by rw [hR]; linarith
    have c2 : |y + ∫ s in (0 : ℝ)..t, lY ω s| ≤ R' := by
      refine (abs_add_le _ _).trans ?_
      rw [hR, abs_of_pos hy]; linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hΛco, Prod.norm_def, Prod.norm_def, Prod.norm_def]
      refine max_le (max_le c1 (max_le c2 c2)) ?_
      show |B t ω| ≤ R'
      have := hBn ω t ht
      rw [hR]; linarith
    · rw [hΛco]; exact s1
    · rw [hΛco]; exact s1
  have hKU : Kset (√κ) c R' ⊆ Upos (√κ) := fun Q hQ => ⟨hc.trans_le hQ.2.1, hc.trans_le hQ.2.2⟩
  -- the drift vanishes
  have hdrift : ∀ ω (s : ℝ), 0 < s → s < (σ ω : ℝ) →
      itoGen (Phi (√κ) p 0) (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω) = 0 := by
    intro ω s hs hsσ
    have hsσ' : s.toNNReal < σ ω := (Real.toNNReal_lt_iff_lt_coe hs.le).2 hsσ
    rw [itoGen_Phi (hKU (hK ω _ hsσ'.le))]
    have hZ : (Λ s.toNNReal ω).2.1 - √κ * B s.toNNReal ω = lineY κ y b I S B s.toNNReal ω := by
      rw [hΛco]
      exact hline ω _ hsσ'.le
    have e1 : (lam s ω).1 = gL (I s.toNNReal ω) (S s.toNNReal ω) := by
      simp only [hlam, hv1, hv2, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero, add_zero, hlL, if_pos hsσ']
    have e2 : (lam s ω).2.1 = gY (I s.toNNReal ω) (S s.toNNReal ω) := by
      simp only [hlam, hv1, hv2, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
        smul_eq_mul, mul_one, mul_zero, zero_add, hlY, if_pos hsσ']
    simp only [hZ, e1, e2, Real.sq_sqrt hκ.le, zero_mul, zero_div, add_zero, mul_zero]
    refine mul_eq_zero_of_right _ ?_
    simp only [div_eq_mul_inv, ← inv_pow, ← hYI ω _ hsσ', hgL, hgY]
    linear_combination I s.toNNReal ω ^ 2 * h1
  have hlami : ∀ ω, IntervalIntegrable (lam · ω) volume 0 (σ ω) := fun ω =>
    (manySmul (hiL ω _ (σ ω).coe_nonneg) v1).add (manySmul (hiY ω _ (σ ω).coe_nonneg) v2)
  have hnorm : ∀ ω, ∫ s in (0 : ℝ)..(σ ω), ‖lam s ω‖ ≤ Kb := by
    intro ω
    have hs0 := (σ ω).coe_nonneg
    refine (intervalIntegral.integral_mono_on hs0 (hlami ω).norm
      ((hiL ω _ hs0).abs.add (hiY ω _ hs0).abs) fun s _ => ?_).trans (hsum ω)
    have e : lam s ω = (lL ω s, lY ω s, lY ω s) := by
      simp only [hlam, hv1, hv2, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add]
    rw [e, Prod.norm_def, Prod.norm_def]
    simp only [Real.norm_eq_abs, max_self]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have hmart := martingale_itoLocalized hB hBc (isOpen_Upos (√κ)) (contDiffOn_Phi (√κ) p 0)
    (isCompact_Kset (√κ) c R') hKU hσ (Λ := Λ) (lam := lam) hΛm hlami (fun ω t _ => hΛint ω t) hnorm hK
  set M : ℝ≥0 → Ω → ℝ := fun t ω => Phi (√κ) p 0 (Λ (min t (σ ω)) ω, B (min t (σ ω)) ω) -
    ∫ s in (0 : ℝ)..(min t (σ ω) : ℝ≥0), itoGen (Phi (√κ) p 0) (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω) with hM
  have hno : ∀ ω (t : ℝ≥0), ∫ s in (0 : ℝ)..(min t (σ ω) : ℝ≥0),
      itoGen (Phi (√κ) p 0) (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω) = 0 := by
    intro ω t
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards [Measure.ae_ne volume (σ ω : ℝ)] with s hne hs
    rw [uIoc_of_le (NNReal.coe_nonneg _)] at hs
    have h5 : s ≤ (σ ω : ℝ) := hs.2.trans (NNReal.coe_le_coe.2 (min_le_right _ _))
    exact hdrift ω s hs.1 (lt_of_le_of_ne h5 hne)
  have hM0 : ∀ ω, M 0 ω = y ^ p := by
    intro ω
    have h6 : min 0 (σ ω) = 0 := min_eq_left zero_le
    simp only [hM, hno, sub_zero]
    rw [h6, hΛco, hB0 ω]
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero, Phi, mul_zero, sub_zero, zero_mul, zero_add]
    rw [Real.rpow_def_of_pos hy, mul_comm]
  have hMn : ∀ ω, M n ω = Real.exp (∫ s in (0 : ℝ)..σ ω, (-2 * a * I s.toNNReal ω ^ 2 - p * (I s.toNNReal ω * S s.toNNReal ω))) *
        lineY κ y b I S B (σ ω) ω ^ p := by
    intro ω
    have h6 : min (n : ℝ≥0) (σ ω) = σ ω := min_eq_right (hσn ω)
    simp only [hM, hno, sub_zero]
    rw [h6, hΛco]
    simp only [Phi, zero_mul, add_zero]
    rw [hline ω _ le_rfl, Real.rpow_def_of_pos (hc.trans_le (hY ω _ le_rfl)), ← Real.exp_add, mul_comm p]
    congr 2
    exact hcutI ω gL (σ ω) le_rfl
  have hMi := hmart.integrable n
  have hE := hmart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ n) (MeasurableSet.univ)
  rw [setIntegral_univ, setIntegral_univ] at hE
  change ∫ ω, M 0 ω ∂P = ∫ ω, M n ω ∂P at hE
  change Integrable (M n) P at hMi
  rw [integral_congr_ae (Eventually.of_forall hMn)] at hE
  rw [integral_congr_ae (Eventually.of_forall hM0), integral_const, probReal_univ, one_smul] at hE
  exact ⟨hMi.congr (Eventually.of_forall hMn), hE.symm⟩

end IGBlueprint.Lib.BoundaryPoint.Many
