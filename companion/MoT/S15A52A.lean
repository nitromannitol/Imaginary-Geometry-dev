import MoT.Anc11Def

/-!
# 15.A52, part A: transfer of a limit through a trivial germ (last paragraph of the proof of Lemma `l:armzoom`)

`μ` is the law of the model, `ν` another law which on the observations `F n` differs from `μ` by `o(1)` in total variation. `T (q, b)` is a quantity
which can be read from each observation `F n` on an event `S n` of success, and under `μ` the success is certain for large `b`. If `b` is uniform on
`[N, 2N]`, the means of `T` under `ν` and `μ` have the same limit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.TV (tvDist)
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A52

open MoT.Anc

theorem height_prob {N : ℝ} (hN : 0 < N) : IsProbabilityMeasure (heightLaw N) := by
  refine cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Icc]; simpa using by linarith
  · rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top

theorem height_ge (N : ℝ) : ∀ᵐ b ∂heightLaw N, N ≤ b :=
  (ae_cond_mem measurableSet_Icc).mono fun _ h => h.1

/-- A supremum of differences which is small makes the integrals of bounded functions close. -/
theorem tv_le {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ A, MeasurableSet A → |ν.real A - μ.real A| ≤ ε) : (tvDist ν μ).toReal ≤ ε := by
  refine ENNReal.toReal_le_of_le_ofReal hε (iSup₂_le fun A hA => ?_)
  have h1 := abs_le.1 (h A hA)
  refine max_le ?_ ?_
  · rw [tsub_le_iff_right, ← ofReal_measureReal (μ := ν), ← ofReal_measureReal (μ := μ), ← ENNReal.ofReal_add hε measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith [h1.2])
  · rw [tsub_le_iff_right, ← ofReal_measureReal (μ := ν), ← ofReal_measureReal (μ := μ), ← ENNReal.ofReal_add hε measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith [h1.1])

theorem int_close {Ω : Type} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {G : MeasurableSpace Ω}
    (hG : G ≤ mΩ) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 < C) (h : ∀ A, MeasurableSet[G] A → |ν.real A - μ.real A| ≤ ε) {g : Ω → ℝ}
    (hg : Measurable[G] g) (hb : ∀ x, |g x| ≤ C) : |∫ x, g x ∂ν - ∫ x, g x ∂μ| ≤ 2 * C * ε := by
  have h1 : (@tvDist Ω G (ν.trim hG) (μ.trim hG)).toReal ≤ ε := by
    refine @tv_le Ω G _ _ ⟨by rw [trim_measurableSet_eq hG MeasurableSet.univ]; exact measure_univ⟩
      ⟨by rw [trim_measurableSet_eq hG MeasurableSet.univ]; exact measure_univ⟩ ε hε fun A hA => ?_
    rw [measureReal_def, measureReal_def, trim_measurableSet_eq hG hA, trim_measurableSet_eq hG hA]
    exact h A hA
  have h2 := @QuantumZipper.TV.abs_integral_sub_le Ω G (ν.trim hG) (μ.trim hG) (isFiniteMeasure_trim hG) (isFiniteMeasure_trim hG)
    (fun x => C⁻¹ * g x) (hg.const_mul _) (fun x => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hC), inv_mul_le_iff₀ hC, mul_one]; exact hb x)
  rw [← integral_trim hG (hg.const_mul _).stronglyMeasurable, ← integral_trim hG (hg.const_mul _).stronglyMeasurable, integral_const_mul,
    integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hC), inv_mul_le_iff₀ hC] at h2
  nlinarith

section Core

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The probability of failure, given the data. -/
def fail (S : Set (Ω × ℝ)) (N : ℝ) (q : Ω) : ℝ := (heightLaw N).real {b | (q, b) ∉ S}

omit mΩ in
theorem fail_mem {S : Set (Ω × ℝ)} {N : ℝ} (hN : 0 < N) (q : Ω) : 0 ≤ fail S N q ∧ fail S N q ≤ 1 := by
  have := height_prob hN
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

omit mΩ in
theorem fail_meas {G : MeasurableSpace Ω} {S : Set (Ω × ℝ)} (hS : MeasurableSet[G.prod inferInstance] S) {N : ℝ} (hN : 0 < N) :
    Measurable[G] (fail S N) := by
  have := height_prob hN
  exact (@measurable_measure_prodMk_left Ω ℝ G _ (heightLaw N) _ _ (@MeasurableSet.compl _ _ (G.prod inferInstance) hS)).ennreal_toReal

theorem fail_tendsto {S : Set (Ω × ℝ)} (hSm : MeasurableSet S)
    (h : ∀ᵐ q ∂μ, ∀ᶠ b in atTop, (q, b) ∈ S) : Tendsto (fun N => ∫ q, fail S N q ∂μ) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂μ := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN using (fail_meas hSm hN).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact ae_of_all _ fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (fail_mem hN q).1]; exact (fail_mem hN q).2
  · filter_upwards [h] with q hq
    obtain ⟨B, hB⟩ := eventually_atTop.1 hq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop B] with N hN
    have : heightLaw N {b | (q, b) ∉ S} = 0 := by
      have h1 : ∀ᵐ b ∂heightLaw N, (q, b) ∈ S := (height_ge N).mono fun b hb => hB b (hN.trans hb)
      exact h1
    simp [fail, measureReal_def, this]

/-- What one reads on the event `S`, against the quantity itself. -/
theorem read_err {P : Measure Ω} [IsProbabilityMeasure P] {S : Set (Ω × ℝ)} (hSm : MeasurableSet S) {T R : Ω × ℝ → ℝ} {C N : ℝ} (hN : 0 < N)
    (hC : 0 < C) (hT : ∀ q, |T q| ≤ C) (hR : ∀ q, |R q| ≤ C) (hTm : AEStronglyMeasurable T (P.prod (heightLaw N))) (hRm : Measurable R)
    (h : ∀ᵐ q ∂P, ∀ b, (q, b) ∈ S → T (q, b) = R (q, b)) :
    |∫ q, T q ∂P.prod (heightLaw N) - ∫ q, R q ∂P.prod (heightLaw N)| ≤ 2 * C * ∫ q, fail S N q ∂P := by
  have := height_prob hN
  have i1 : Integrable T (P.prod (heightLaw N)) := Integrable.of_bound hTm C (ae_of_all _ hT)
  have i2 : Integrable R (P.prod (heightLaw N)) := Integrable.of_bound hRm.aestronglyMeasurable C (ae_of_all _ hR)
  have hi : Integrable (Sᶜ.indicator (1 : Ω × ℝ → ℝ)) (P.prod (heightLaw N)) := (integrable_const (1 : ℝ)).indicator hSm.compl
  have e : ∫ q, fail S N q ∂P = ∫ q, Sᶜ.indicator (1 : Ω × ℝ → ℝ) q ∂P.prod (heightLaw N) := by
    rw [integral_prod _ hi]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have : (fun b => Sᶜ.indicator (1 : Ω × ℝ → ℝ) (q, b)) = {b | (q, b) ∉ S}.indicator 1 := rfl
    have h2 : MeasurableSet {b | (q, b) ∉ S} := measurable_prodMk_left hSm.compl
    simp only [this]
    exact (integral_indicator_one h2).symm
  rw [← integral_sub i1 i2, e, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae (i1.sub i2).abs (hi.const_mul _) ?_)
  have h1 : ∀ᵐ q ∂P.prod (heightLaw N), ∀ b, (q.1, b) ∈ S → T (q.1, b) = R (q.1, b) := Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [h1] with q hq
  by_cases hs : q ∈ S
  · have := hq q.2 hs
    simp [hs, this]
  · have h2 := abs_le.1 (hT q)
    have h3 := abs_le.1 (hR q)
    simp only [indicator_of_mem (show q ∈ Sᶜ from hs), Pi.one_apply, mul_one]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The transfer.** -/
theorem transfer {F : ℕ → MeasurableSpace Ω} (hF : ∀ n, F n ≤ mΩ)
    (hTV : Tendsto (fun n => ⨆ A : {A : Set Ω // MeasurableSet[F n] A}, |ν.real A.1 - μ.real A.1|) atTop (𝓝 0))
    {T : Ω × ℝ → ℝ} {C : ℝ} (hC : 0 < C) (hT : ∀ q, |T q| ≤ C)
    (hTμ : ∀ N, 0 < N → AEStronglyMeasurable T (μ.prod (heightLaw N))) (hTν : ∀ N, 0 < N → AEStronglyMeasurable T (ν.prod (heightLaw N)))
    {R : ℕ → Ω × ℝ → ℝ} {S : ℕ → Set (Ω × ℝ)} (hRm : ∀ n, Measurable[(F n).prod inferInstance] (R n)) (hR : ∀ n q, |R n q| ≤ C)
    (hSm : ∀ n, MeasurableSet[(F n).prod inferInstance] (S n))
    (hμ : ∀ n, ∀ᵐ q ∂μ, ∀ b, (q, b) ∈ S n → T (q, b) = R n (q, b)) (hν : ∀ n, ∀ᵐ q ∂ν, ∀ b, (q, b) ∈ S n → T (q, b) = R n (q, b))
    (hS : ∀ δ > 0, ∀ᶠ n in atTop, ∀ᶠ N in atTop, ∫ q, fail (S n) N q ∂μ ≤ δ) :
    Tendsto (fun N => ∫ q, T q ∂ν.prod (heightLaw N) - ∫ q, T q ∂μ.prod (heightLaw N)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ := ε / (16 * C) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨n, h1, h2⟩ := ((hS δ hδ0).and (hTV.eventually (gt_mem_nhds hδ0))).exists
  have hle : ∀ A, MeasurableSet[F n] A → |ν.real A - μ.real A| ≤ δ := fun A hA => by
    refine le_trans (le_ciSup (f := fun A : {A : Set Ω // MeasurableSet[F n] A} => |ν.real A.1 - μ.real A.1|) ⟨1, ?_⟩ ⟨A, hA⟩) h2.le
    rintro _ ⟨B, rfl⟩
    exact abs_le.2 ⟨by linarith [measureReal_nonneg (μ := ν) (s := B.1), measureReal_le_one (μ := μ) (s := B.1)],
      by linarith [measureReal_nonneg (μ := μ) (s := B.1), measureReal_le_one (μ := ν) (s := B.1)]⟩
  have hprod : (F n).prod (inferInstance : MeasurableSpace ℝ) ≤ mΩ.prod inferInstance :=
    sup_le_sup (MeasurableSpace.comap_mono (hF n)) le_rfl
  have hRm' : Measurable (R n) := (hRm n).mono hprod le_rfl
  have hSm' : MeasurableSet (S n) := hprod _ (hSm n)
  filter_upwards [h1, eventually_gt_atTop 0] with N hN hN0
  have := height_prob hN0
  have a1 := read_err hSm' hN0 hC hT (hR n) (hTμ N hN0) hRm' (hμ n)
  have a2 := read_err hSm' hN0 hC hT (hR n) (hTν N hN0) hRm' (hν n)
  have a3 := int_close (hF n) hδ0.le one_pos hle (fail_meas (hSm n) hN0) fun q => by
    rw [abs_of_nonneg (fail_mem hN0 q).1]; exact (fail_mem hN0 q).2
  have iR : ∀ P : Measure Ω, IsProbabilityMeasure P →
      ∫ q, R n q ∂P.prod (heightLaw N) = ∫ q, ∫ b, R n (q, b) ∂heightLaw N ∂P := fun P _ =>
    integral_prod _ (Integrable.of_bound hRm'.aestronglyMeasurable C (ae_of_all _ (hR n)))
  have hr : Measurable[F n] fun q => ∫ b, R n (q, b) ∂heightLaw N := by
    let _ : MeasurableSpace Ω := F n
    exact (StronglyMeasurable.integral_prod_right (f := fun q b => R n (q, b)) (hRm n).stronglyMeasurable).measurable
  have a4 := int_close (hF n) hδ0.le hC hle hr fun q => by
    have := norm_integral_le_of_norm_le_const (μ := heightLaw N) (f := fun b => R n (q, b)) (C := C) (ae_of_all _ fun b => hR n (q, b))
    simpa using this
  rw [← iR ν inferInstance, ← iR μ inferInstance] at a4
  have b3 := (abs_le.1 a3).2
  have e1 : ∫ q, fail (S n) N q ∂ν ≤ 3 * δ := by linarith
  have e2 : 2 * C * ∫ q, fail (S n) N q ∂ν ≤ 2 * C * (3 * δ) := mul_le_mul_of_nonneg_left e1 (by positivity)
  have e3 : 2 * C * ∫ q, fail (S n) N q ∂μ ≤ 2 * C * δ := mul_le_mul_of_nonneg_left hN (by positivity)
  have e4 : C * δ = ε / 16 := by rw [hδ]; field_simp
  rw [Real.dist_eq, sub_zero]
  have c1 := abs_le.1 a1
  have c2 := abs_le.1 a2
  have c4 := abs_le.1 a4
  exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩

end Core

end MoT.S15A52
