import IGBlueprint.Lib.N79_1FgrMea
import IGBlueprint.Lib.N79_1FgrLaw

/-!
# Node 79.1, second line: `GrowStep`

A conditional mean of a field with bounded mean grows at most like the logarithm of the distance to the boundary of its domain.
`exists_field`: a measurable field `f` which agrees with `φ` on the tests in the good set, and differs from the free field by a field with
bounded bump means. The weight of `exists_weight_shift` has a finite mean under `f`, so under almost every conditional law of `f` given `G`,
and there the field in `A x` is a free field with mean `M x` (`law_of_countable`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Fgr

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N79_1Rul.Gro IGBlueprint.Lib.N21_1RestartMean
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos coe_bumpTest tsupport_bumpFun_subset)

theorem reg_apply {f : ℂ → ℝ} (hf : ContinuousOn f D) (ψ : DiskTest) : regular dWin f ψ = ∫ z, f z * ψ z :=
  N25_2.regular_apply (by rw [points_diskWin]; exact hf.locallyIntegrableOn isOpen_ball.measurableSet) ψ

variable {Ω : Type}

/-- **The mean is almost surely measurable at the good points.** -/
theorem mean_meas {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → DiskField} {m M : Ω → ℂ → ℝ} {A : Ω → Set ℂ}
    (hX : Measurable fun x => φ x - regular dWin (m x)) (hm : ∀ᵐ x ∂P, ContinuousOn (m x) D) (hA : ∀ᵐ x ∂P, A x ⊆ D)
    (hc : ∀ ψ : DiskTest, ∀ᵐ x ∂P, tsupport ψ ⊆ A x →
      condExp G P (fun y => cis (φ y ψ)) x = charGaussian (against (M x) ψ) (greenCov (A x) ψ ψ))
    {y : ℂ} (hy : y ∈ Good P A) : AEMeasurable (fun x => m x y) P := by
  obtain ⟨δ, hδ, hs, hn⟩ := good_ball hy
  have hOD : Good P A ⊆ D := good_sub hA
  have hd : ∀ n : ℕ, 0 < δ / ((n : ℝ) + 1) := fun n => by positivity
  have hdl : ∀ n : ℕ, δ / ((n : ℝ) + 1) ≤ δ := fun n => div_le_self hδ.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hB : ∀ n : ℕ, closedBall y (δ / ((n : ℝ) + 1)) ⊆ points dWin := fun n => by
    rw [points_diskWin]; exact (closedBall_subset_closedBall (hdl n)).trans (hs.trans hOD)
  have hd0 : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
    simpa only [mul_one_div, mul_zero] using this
  let β : ℕ → DiskTest := fun n => bumpTest y (hd n) (hB n)
  have h1 : ∀ n, AEMeasurable (fun x => (φ x (β n) - (φ x - regular dWin (m x)) (β n)) / ((δ / ((n : ℝ) + 1)) ^ 2 * bumpMass)) P := fun n => by
    refine ((field_meas hc fun h => hn (h.mono fun x hx hxA => hx ?_)).sub ((N25_2.measurable_eval (β n)).comp hX).aemeasurable).div_const _
    exact (tsupport_bumpFun_subset (hd n)).trans ((closedBall_subset_closedBall (hdl n)).trans hxA)
  refine aemeasurable_of_tendsto_metrizable_ae atTop h1 (hm.mono fun x hx => ?_)
  have hi : ∀ n : ℕ, Integrable fun z => m x z * bumpFun y (δ / ((n : ℝ) + 1)) z := fun n =>
    N25_2.integrable_mul_test (W := dWin) (by rw [points_diskWin]; exact hx) (β n)
  refine (avg_tendsto (hx.continuousAt (isOpen_ball.mem_nhds (hOD hy))) hd hd0 hi).congr fun n => ?_
  congr 1
  show _ = φ x (β n) - (φ x (β n) - regular dWin (m x) (β n))
  rw [sub_sub_cancel, reg_apply hx]
  rfl

/-- **The measurable field.** -/
theorem exists_field {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → DiskField} {m M : Ω → ℂ → ℝ} {A : Ω → Set ℂ} {B : ℝ}
    (hB0 : 0 ≤ B) (hX : Measurable fun x => φ x - regular dWin (m x)) (hm : ∀ᵐ x ∂P, ContinuousOn (m x) D ∧ ∀ z ∈ D, |m x z| ≤ B)
    (hA : ∀ᵐ x ∂P, A x ⊆ D)
    (hc : ∀ ψ : DiskTest, ∀ᵐ x ∂P, tsupport ψ ⊆ A x →
      condExp G P (fun y => cis (φ y ψ)) x = charGaussian (against (M x) ψ) (greenCov (A x) ψ ψ)) :
    ∃ S : Ω → DiskField, Measurable (fun x => (φ x - regular dWin (m x)) + S x) ∧ (∀ x, BumpLe (S x) B) ∧
      ∀ ψ : DiskTest, tsupport ψ ⊆ Good P A → ∀ᵐ x ∂P, ((φ x - regular dWin (m x)) + S x) ψ = φ x ψ := by
  classical
  have hOo := good_open P A
  have hOD : Good P A ⊆ D := good_sub hA
  obtain ⟨Z, hZc, hZd⟩ := TopologicalSpace.exists_countable_dense (Good P A)
  have hmy : ∀ y : Good P A, AEMeasurable (fun x => m x y) P := fun y => mean_meas hX (hm.mono fun x hx => hx.1) hA hc y.2
  have h1 : ∀ᵐ x ∂P, (ContinuousOn (m x) D ∧ ∀ z ∈ D, |m x z| ≤ B) ∧ ∀ y ∈ Z, m x y = (hmy y).mk _ x :=
    hm.and ((ae_ball_iff hZc).2 fun y _ => (hmy y).ae_eq_mk)
  obtain ⟨N, hNs, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have h2 : ∀ x ∉ N, (ContinuousOn (m x) D ∧ ∀ z ∈ D, |m x z| ≤ B) ∧ ∀ y ∈ Z, m x y = (hmy y).mk _ x := fun x hx => by
    by_contra h; exact hx (hNs h)
  have hNa : ∀ᵐ x ∂P, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have hreg : ∀ (x : Ω) (ψ : DiskTest), regular dWin (cutMean (Good P A) N m x) ψ = ∫ z, cutMean (Good P A) N m x z * ψ z := fun x ψ =>
    N25_2.regular_apply (cut_loc hOo hB0 hOD (fun x hx => (h2 x hx).1) x _) ψ
  refine ⟨fun x => regular dWin (cutMean (Good P A) N m x), N25_2.measurable_fld_iff.2 fun ψ => ?_, fun x y δ hδ hB => ?_, fun ψ hψ => ?_⟩
  · refine ((N25_2.measurable_eval ψ).comp hX).add ?_
    show Measurable fun x => regular dWin (cutMean (Good P A) N m x) ψ
    simp only [hreg]
    refine cut_int hOo hOD (fun x hx => (h2 x hx).1.1) hZd (fun y hy => ?_) ψ ψ.continuous.measurable
    have e : (fun x => if x ∈ N then 0 else m x y) = fun x => if x ∈ N then 0 else (hmy y).mk _ x := funext fun x => by
      by_cases hx : x ∈ N
      · simp [hx]
      · simp only [hx, if_false]; exact (h2 x hx).2 y hy
    rw [e]
    exact Measurable.ite hNm measurable_const (hmy y).measurable_mk
  · have hle := cut_le (N := N) hB0 hOD (fun x hx => (h2 x hx).1.2) x
    have hi : Integrable fun z => cutMean (Good P A) N m x z * bumpFun y δ z := by
      refine Integrable.mono' ((int_bump y hδ).norm.const_mul B)
        ((cut_meas hOo hOD (fun x hx => (h2 x hx).1.1) x).aestronglyMeasurable.mul (int_bump y hδ).1) (ae_of_all _ fun z => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hle z) (norm_nonneg _)
    have h3 := avg_close (c := 0) (ε := B) hδ hi fun z _ => by rw [sub_zero]; exact hle z
    rw [zero_mul, sub_zero] at h3
    show |regular dWin _ _| ≤ _
    rw [hreg]
    exact h3
  · filter_upwards [hNa] with x hx
    show φ x ψ - regular dWin (m x) ψ + regular dWin (cutMean (Good P A) N m x) ψ = _
    have h3 : ∫ z, cutMean (Good P A) N m x z * ψ z = ∫ z, m x z * ψ z := integral_congr_ae (ae_of_all _ fun z => by
      show cutMean _ N m x z * ψ z = m x z * ψ z
      by_cases hz : z ∈ tsupport ψ
      · rw [cut_eq hx (hψ hz)]
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero])
    rw [hreg, reg_apply (h2 x hx).1.1, h3, sub_add_cancel]

/-- **`GrowStep`.** -/
theorem growStep : N79_1Fob.GrowStep := by
  intro Ω G mΩ P φ m M A B hG hφ hm hA hc
  have hP := hφ.1
  have hB0 : 0 ≤ B := by
    obtain ⟨x, hx⟩ := hm.exists
    exact (abs_nonneg _).trans (hx.2 0 (mem_ball_self one_pos))
  have hAD : ∀ᵐ x ∂P, A x ⊆ D := hA.mono fun x hx => hx.2.1
  obtain ⟨S, hfm, hSB, hS⟩ := exists_field hB0 hφ.2.1 hm hAD hc
  set f : Ω → DiskField := fun x => (φ x - regular dWin (m x)) + S x with hf
  have hGr : Greenian dWin := ⟨by rw [points_diskWin]; exact ⟨0, mem_ball_self one_pos⟩, diskWin_admissible⟩
  obtain ⟨W, hWm, hWf, hWs, hWl⟩ := exists_weight_shift hGr (by rw [points_diskWin]; exact ball_subset_closedBall)
  have h0 : LocallyIntegrableOn (0 : ℂ → ℝ) (points dWin) := (locallyIntegrable_zero).locallyIntegrableOn _
  have hWP : ∫⁻ x, W (f x) ∂P < ⊤ := by
    refine (lintegral_mono fun x => hWs (φ x - regular dWin (m x)) (S x) B (hSB x)).trans_lt ?_
    have e : ∫⁻ x, W (φ x - regular dWin (m x)) ∂P = ∫⁻ T, W T ∂gffLaw dWin (fun _ => 0) := by
      rw [← lintegral_map hWm hφ.2.1, N27_1Fin.map_eq_gff diskWin_admissible h0 hφ]; rfl
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, e]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWf
  obtain ⟨K, hK, hKc⟩ := @exists_ker Ω Ω mΩ G P hP id (measurable_id'' hG) f hfm W hWm hWP
  rw [MeasurableSpace.comap_id] at hKc
  have hch : ∀ᵐ x ∂P, ∀ i, tsupport (winTest i) ⊆ A x →
      ∫ T, cis (T (winTest i)) ∂K x = charGaussian (against (M x) (winTest i)) (greenCov (A x) (winTest i) (winTest i)) := by
    refine ae_all_iff.2 fun i => ?_
    by_cases h : ∀ᵐ x ∂P, ¬ tsupport (winTest i) ⊆ A x
    · exact h.mono fun x hx hx' => absurd hx' hx
    have hO : tsupport (winTest i) ⊆ Good P A := by
      by_contra h2
      exact h ((sub_good (hA.mono fun x hx => hx.1)).mono fun x hx hx' => h2 (hx'.trans hx))
    have e : (fun x => cis (φ x (winTest i))) =ᵐ[P] fun x => cis (f x (winTest i)) := (hS _ hO).mono fun x hx => by
      show cis _ = cis _
      rw [hf]; exact congrArg cis hx.symm
    filter_upwards [hc (winTest i), condExp_congr_ae (m := G) e,
      hKc (fun T => cis (T (winTest i))) (N24_2Fin.measurable_cisf _) fun T => (N27_1Fin.norm_cis_one _).le] with x h1 h2 h3 hx
    rw [← h1 hx, h2]
    exact h3.symm
  filter_upwards [hA, hK, hch] with x h1 h2 h3
  let V : Window := ⟨A x, h1.1⟩
  have hV : V ≤ dWin := by
    show A x ⊆ points dWin
    rw [points_diskWin]; exact h1.2.1
  have : IsProbabilityMeasure (K x) := h2.1
  obtain ⟨C, hC, hb⟩ := hWl (K x) h2.1 h2.2 V (M x) hV (InteractingSLE.GFF.zbAdmissible_mono hV diskWin_admissible) h1.2.2
    (law_of_countable hV h1.2.2 h3)
  exact ⟨C, hC, fun z hz => hb z ⟨not_not.1 hz.2, hz.2⟩⟩

end IGBlueprint.Lib.N79_1Fgr
