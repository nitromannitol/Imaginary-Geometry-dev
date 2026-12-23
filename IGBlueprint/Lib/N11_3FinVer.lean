import IGBlueprint.S11CompareData
import Mathlib.Probability.Kernel.Disintegration.Density

/-! # Node 11.3: one version of the densities for all pairs of measures

`Near M ν μ`: each of the two measures is at most `exp M` times the other one. `lg ν μ` is the logarithm of the limit
of the ratios of `ν` and `μ` on the cells of one fixed sequence of partitions, `good ν μ` the set where the limit
exists. So `lg ν μ` and `lg ν' μ` are close at every point of `good ν μ ∩ good ν' μ` when `ν` and `ν'` are close. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- The two measures agree up to the factor `exp M`. -/
def Near (M : ℝ) (ν μ : Measure X) : Prop :=
  ν ≤ ENNReal.ofReal (Real.exp M) • μ ∧ μ ≤ ENNReal.ofReal (Real.exp M) • ν

variable {M M' : ℝ} {ν ν' μ μ' : Measure X}

theorem ex_ne (M : ℝ) : ENNReal.ofReal (Real.exp M) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos M)).ne'

theorem Near.symm (h : Near M ν μ) : Near M μ ν := ⟨h.2, h.1⟩

theorem Near.refl (hM : 0 ≤ M) (μ : Measure X) : Near M μ μ := by
  have h : μ ≤ ENNReal.ofReal (Real.exp M) • μ := by
    refine Measure.le_iff'.2 fun s => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    refine le_mul_of_one_le_left (zero_le) ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hM)
  exact ⟨h, h⟩

theorem Near.apply (h : Near M ν μ) (s : Set X) : ν s ≤ ENNReal.ofReal (Real.exp M) * μ s := by
  have := Measure.le_iff'.1 h.1 s
  rwa [Measure.smul_apply, smul_eq_mul] at this

theorem Near.of_le (h1 : ∀ s, MeasurableSet s → ν s ≤ ENNReal.ofReal (Real.exp M) * μ s)
    (h2 : ∀ s, MeasurableSet s → μ s ≤ ENNReal.ofReal (Real.exp M) * ν s) : Near M ν μ :=
  ⟨Measure.le_iff.2 fun s hs => by rw [Measure.smul_apply, smul_eq_mul]; exact h1 s hs,
    Measure.le_iff.2 fun s hs => by rw [Measure.smul_apply, smul_eq_mul]; exact h2 s hs⟩

theorem Near.trans {ρ : Measure X} (h : Near M ν μ) (h' : Near M' μ ρ) : Near (M + M') ν ρ := by
  have e : ENNReal.ofReal (Real.exp (M + M')) = ENNReal.ofReal (Real.exp M) * ENNReal.ofReal (Real.exp M') := by
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  refine .of_le (fun s _ => ?_) fun s _ => ?_
  · rw [e, mul_assoc]
    exact (h.apply s).trans (mul_le_mul_right (h'.apply s) _)
  · rw [e, mul_comm (ENNReal.ofReal _), mul_assoc]
    exact (h'.symm.apply s).trans (mul_le_mul_right (h.symm.apply s) _)

theorem Near.mono (h : Near M ν μ) (hM : M ≤ M') : Near M' ν μ := by
  have e : ENNReal.ofReal (Real.exp M) ≤ ENNReal.ofReal (Real.exp M') := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hM)
  exact .of_le (fun s _ => (h.apply s).trans (mul_le_mul_left e _)) fun s _ =>
    (h.symm.apply s).trans (mul_le_mul_left e _)

theorem Near.map (h : Near M ν μ) {f : X → Y} (hf : Measurable f) : Near M (ν.map f) (μ.map f) :=
  .of_le (fun s hs => by rw [Measure.map_apply hf hs, Measure.map_apply hf hs]; exact h.apply _) fun s hs => by
    rw [Measure.map_apply hf hs, Measure.map_apply hf hs]; exact h.symm.apply _

theorem Near.restrict (h : Near M ν μ) (A : Set X) : Near M (ν.restrict A) (μ.restrict A) :=
  .of_le (fun s hs => by rw [Measure.restrict_apply hs, Measure.restrict_apply hs]; exact h.apply _) fun s hs => by
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs]; exact h.symm.apply _

theorem Near.ac (h : Near M ν μ) : ν ≪ μ := Measure.AbsolutelyContinuous.mk fun s _ hs => by
  have := h.apply s
  rwa [hs, mul_zero, nonpos_iff_eq_zero] at this

theorem Near.finite (h : Near M ν μ) [IsFiniteMeasure μ] : IsFiniteMeasure ν :=
  ⟨(h.apply univ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩

/-- A bounded logarithmic density. -/
theorem Near.of_log {g : X → ℝ} (h : logDensity ν μ g) (hM : ∀ᵐ x ∂μ, |g x| ≤ M) : Near M ν μ := by
  obtain ⟨hg, -, he⟩ := h
  have hm : Measurable fun x => ENNReal.ofReal ((Real.exp ∘ g) x) :=
    (Real.measurable_exp.comp hg).ennreal_ofReal
  refine .of_le (fun s hs => ?_) fun s hs => ?_
  · rw [he, weight, withDensity_apply _ hs, ← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae hM] with x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ((le_abs_self _).trans hx))
  · rw [he, weight, withDensity_apply _ hs, ← lintegral_const_mul _ hm]
    calc μ s = ∫⁻ _ in s, 1 ∂μ := by simp
      _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hM] with x hx
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), Function.comp_apply, ← Real.exp_add, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
        linarith [neg_abs_le (g x)]

/-! ### The ratios on the cells -/

variable [CountablyGenerated X]

/-- The ratio on the cell of `x` in the partition `n`. -/
def rt (ν μ : Measure X) (n : ℕ) (x : X) : ℝ :=
  (ν (countablePartitionSet n x) / μ (countablePartitionSet n x)).toReal

/-- The points where the ratios converge. -/
def good (ν μ : Measure X) : Set X :=
  {x | (∀ n, μ (countablePartitionSet n x) ≠ 0) ∧ ∃ L, Tendsto (fun n => rt ν μ n x) atTop (𝓝 L)}

/-- The version of the logarithmic density. -/
def lg (ν μ : Measure X) (x : X) : ℝ := Real.log (limsup (fun n => rt ν μ n x) atTop)

theorem rt_bd [IsFiniteMeasure μ] (h : Near M ν μ) {n : ℕ} {x : X} (hx : μ (countablePartitionSet n x) ≠ 0) :
    Real.exp (-M) ≤ rt ν μ n x ∧ rt ν μ n x ≤ Real.exp M := by
  have := h.finite
  have e1 := h.apply (countablePartitionSet n x)
  have e2 := h.symm.apply (countablePartitionSet n x)
  unfold rt
  set s := countablePartitionSet n x
  have hf : μ s ≠ ⊤ := measure_ne_top _ _
  have hf' : ν s ≠ ⊤ := measure_ne_top _ _
  have hp : 0 < (μ s).toReal := ENNReal.toReal_pos hx hf
  have r1 : (ν s).toReal ≤ Real.exp M * (μ s).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) e1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at this
  have r2 : (μ s).toReal ≤ Real.exp M * (ν s).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf') e2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at this
  rw [ENNReal.toReal_div]
  refine ⟨?_, by rwa [div_le_iff₀ hp]⟩
  rw [le_div_iff₀ hp, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact r2

theorem lg_eq {x : X} {L : ℝ} (h : Tendsto (fun n => rt ν μ n x) atTop (𝓝 L)) : lg ν μ x = Real.log L := by
  rw [lg, h.limsup_eq]

/-- The kernels of the two measures on one point. -/
def ker (ν : Measure X) : Kernel Unit (X × Unit) := Kernel.const Unit (ν.map fun x => (x, ()))

instance [IsFiniteMeasure ν] : IsFiniteKernel (ker ν) := by unfold ker; infer_instance

theorem ker_fst (ν : Measure X) : Kernel.fst (ker ν) = Kernel.const Unit ν := by
  ext a s hs
  have hm : Measurable fun x : X => (x, ()) := by fun_prop
  rw [Kernel.fst_apply, ker, Kernel.const_apply, Kernel.const_apply, Measure.map_map measurable_fst hm]
  show ν.map id s = _
  rw [Measure.map_id]

theorem ker_apply (ν : Measure X) {s : Set X} (hs : MeasurableSet s) : ker ν () (s ×ˢ univ) = ν s := by
  have hm : Measurable fun x : X => (x, ()) := by fun_prop
  rw [ker, Kernel.const_apply, Measure.map_apply hm (hs.prod MeasurableSet.univ)]
  congr 1
  ext x; simp

theorem rt_process (ν μ : Measure X) (n : ℕ) (x : X) :
    rt ν μ n x = Kernel.densityProcess (ker ν) (Kernel.const Unit μ) n () x univ := by
  rw [Kernel.densityProcess, rt, ker_apply _ (measurableSet_countablePartitionSet n x), Kernel.const_apply]

theorem measurable_lg (ν μ : Measure X) : Measurable (lg ν μ) := by
  refine Real.measurable_log.comp (Measurable.limsup fun n => ?_)
  have := Kernel.measurable_densityProcess_right (ker ν) (Kernel.const Unit μ) n () MeasurableSet.univ
  rwa [show (fun x => Kernel.densityProcess (ker ν) (Kernel.const Unit μ) n () x univ) = rt ν μ n from
    funext fun x => (rt_process ν μ n x).symm] at this

theorem ae_cell (μ : Measure X) : ∀ᵐ x ∂μ, ∀ n, μ (countablePartitionSet n x) ≠ 0 := by
  rw [ae_all_iff]
  intro n
  have h : {x | ¬ μ (countablePartitionSet n x) ≠ 0} ⊆ ⋃ s ∈ {s ∈ countablePartition X n | μ s = 0}, s := fun x hx => by
    refine mem_iUnion₂.2 ⟨countablePartitionSet n x, ⟨countablePartitionSet_mem n x, not_not.1 hx⟩, mem_countablePartitionSet n x⟩
  refine measure_mono_null h ((measure_biUnion_null_iff ?_).2 fun s hs => hs.2)
  exact ((finite_countablePartition X n).subset (sep_subset _ _)).countable

/-- **The version is a density.** -/
theorem lg_spec [IsFiniteMeasure μ] (h : Near M ν μ) :
    logDensity ν μ (lg ν μ) ∧ (∀ᵐ x ∂μ, x ∈ good ν μ) ∧ ∀ x ∈ good ν μ, |lg ν μ x| ≤ M := by
  have := h.finite
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-M)) with hc
  have hc0 : c ≠ 0 := ex_ne _
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle : c • ν ≤ μ := Measure.le_iff.2 fun s _ => by
    rw [Measure.smul_apply, smul_eq_mul]
    calc c * ν s ≤ c * (ENNReal.ofReal (Real.exp M) * μ s) := mul_le_mul_right (h.apply s) _
      _ = μ s := by
        rw [← mul_assoc, hc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          ENNReal.ofReal_one, one_mul]
  have : IsFiniteMeasure (c • ν) := ⟨(hle univ).trans_lt (measure_lt_top _ _)⟩
  have hk : Kernel.fst (ker (c • ν)) ≤ Kernel.const Unit μ := by
    rw [ker_fst]; exact fun _ => hle
  have hsc : ∀ n x, rt (c • ν) μ n x = Real.exp (-M) * rt ν μ n x := fun n x => by
    rw [rt, rt, Measure.smul_apply, smul_eq_mul, mul_div_assoc, ENNReal.toReal_mul, hc, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  set f : X → ℝ := fun x => Kernel.density (ker (c • ν)) (Kernel.const Unit μ) () x univ with hf
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => rt ν μ n x) atTop (𝓝 (Real.exp M * f x)) := by
    have h1 := Kernel.tendsto_m_density hk () (s := univ) MeasurableSet.univ
    rw [Kernel.const_apply] at h1
    filter_upwards [h1] with x hx
    have h2 := (hx.congr fun n => ((rt_process _ _ n x).symm.trans (hsc n x))).const_mul (Real.exp M)
    refine h2.congr fun n => ?_
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hgood : ∀ᵐ x ∂μ, x ∈ good ν μ := by
    filter_upwards [hlim, ae_cell μ] with x h1 h2 using ⟨h2, _, h1⟩
  have hL : ∀ x ∈ good ν μ, ∀ L, Tendsto (fun n => rt ν μ n x) atTop (𝓝 L) → Real.exp (-M) ≤ L ∧ L ≤ Real.exp M :=
    fun x hx L hL => ⟨ge_of_tendsto' hL fun n => (rt_bd h (hx.1 n)).1, le_of_tendsto' hL fun n => (rt_bd h (hx.1 n)).2⟩
  refine ⟨⟨measurable_lg ν μ, ⟨h.ac, h.symm.ac⟩, ?_⟩, hgood, fun x hx => ?_⟩
  · refine Measure.ext fun s hs => ?_
    have h1 := Kernel.setLIntegral_density hk () (s := univ) MeasurableSet.univ hs
    rw [Kernel.const_apply, ker_apply _ hs, Measure.smul_apply, smul_eq_mul] at h1
    rw [weight, withDensity_apply _ hs]
    have h2 : ∀ᵐ x ∂μ.restrict s, ENNReal.ofReal ((Real.exp ∘ lg ν μ) x) = ENNReal.ofReal (Real.exp M) * ENNReal.ofReal (f x) := by
      filter_upwards [ae_restrict_of_ae hlim, ae_restrict_of_ae hgood] with x h1 h2
      have h3 := (hL x h2 _ h1).1
      rw [Function.comp_apply, lg_eq h1, Real.exp_log ((Real.exp_pos _).trans_le h3), ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [lintegral_congr_ae h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, ← mul_assoc, hc,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  · obtain ⟨-, L, hl⟩ := id hx
    obtain ⟨a, b⟩ := hL x hx L hl
    have hp : 0 < L := (Real.exp_pos _).trans_le a
    rw [lg_eq hl, abs_le]
    exact ⟨(Real.le_log_iff_exp_le hp).2 a, (Real.log_le_iff_le_exp hp).2 b⟩

/-- **The versions of close measures are close at every common good point.** -/
theorem lg_close [IsFiniteMeasure μ] (h : Near M' ν' μ) (hd : Near M ν ν') :
    ∀ x ∈ good ν μ ∩ good ν' μ, |lg ν μ x - lg ν' μ x| ≤ M := by
  rintro x ⟨⟨h1, L, hL⟩, -, L', hL'⟩
  have i1 := h.finite
  have i2 := hd.finite
  have h0 : ∀ n, ν' (countablePartitionSet n x) ≠ 0 := fun n e => h1 n (h.symm.ac e)
  have hp : ∀ n, 0 < rt ν' μ n x := fun n => (Real.exp_pos _).trans_le (rt_bd h (h1 n)).1
  have hr : ∀ n, rt ν μ n x = rt ν ν' n x * rt ν' μ n x := fun n => by
    unfold rt
    rw [← ENNReal.toReal_mul, ← mul_div_assoc, ENNReal.div_mul_cancel (h0 n) (measure_ne_top _ _)]
  have hb := fun n => rt_bd hd (h0 n)
  have hLp' : 0 < L' := (Real.exp_pos _).trans_le (ge_of_tendsto' hL' fun n => (rt_bd h (h1 n)).1)
  have a1 : Real.exp (-M) * L' ≤ L := le_of_tendsto_of_tendsto' (hL'.const_mul _) hL fun n => by
    rw [hr n]; exact mul_le_mul_of_nonneg_right (hb n).1 (hp n).le
  have a2 : L ≤ Real.exp M * L' := le_of_tendsto_of_tendsto' hL (hL'.const_mul _) fun n => by
    rw [hr n]; exact mul_le_mul_of_nonneg_right (hb n).2 (hp n).le
  have hLp : 0 < L := lt_of_lt_of_le (by positivity) a1
  have b1 := Real.log_le_log (by positivity) a1
  have b2 := Real.log_le_log hLp a2
  rw [Real.log_mul (Real.exp_pos _).ne' hLp'.ne', Real.log_exp] at b1 b2
  rw [lg_eq hL, lg_eq hL', abs_le]
  constructor <;> linarith

end IGBlueprint.Lib.N11_3Fin
