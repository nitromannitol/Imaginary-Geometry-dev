import IGBlueprint.Lib.N37_4FinTipFib
import IGBlueprint.Lib.N37_4FinTipMean
import IGBlueprint.Lib.N26_2X
import IGBlueprint.Lib.N29_8FinGro
import IGBlueprint.Lib.N29_8PlaneGreen
import IGBlueprint.Lib.N4_5M
import IGBlueprint.Lib.N30_4FinOwHAsm

/-!
# Node 37.4, heights at a tip: the mean given a part, as a conditional expectation
`cond_ext`: let `K` be the law given `τ` on the event `R`. If the field is Gaussian under `K c`, then its means are the conditional
expectation given `τ` on `R` and given everything off `R`. `log_closed`: the logarithmic bound of node 26.2 for a closed set which may
reach the boundary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric

variable {Y A : Type} [mY : MeasurableSpace Y] [MeasurableSpace A] {P : Measure Y} {R : Set Y} {τ : Y → A} {K : A → Measure Y} {C : Window}

/-- The record: `τ` on `R`, and everything off `R`. -/
def recE (R : Set Y) (τ : Y → A) (a₀ : A) (y₀ : Y) (y : Y) : Bool × A × Y := if y ∈ R then (true, τ y, y₀) else (false, a₀, y)

theorem measurable_recE (hR : MeasurableSet R) (hτ : Measurable τ) (a₀ : A) (y₀ : Y) : Measurable (recE R τ a₀ y₀) :=
  Measurable.ite hR (measurable_const.prodMk (hτ.prodMk measurable_const)) (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- The law given the record. -/
def kerE (κ : Kernel A Y) : Kernel (Bool × A × Y) Y :=
  Kernel.piecewise (s := Prod.fst ⁻¹' {true}) (measurable_fst (measurableSet_singleton true))
    (κ.comap (fun b => b.2.1) (measurable_fst.comp measurable_snd)) (Kernel.deterministic (fun b => b.2.2) (measurable_snd.comp measurable_snd))

instance (κ : Kernel A Y) [IsMarkovKernel κ] : IsMarkovKernel (kerE κ) := by unfold kerE; infer_instance

theorem kerE_in (κ : Kernel A Y) {a₀ : A} {y₀ y : Y} (hy : y ∈ R) : kerE κ (recE R τ a₀ y₀ y) = κ (τ y) := by
  unfold kerE recE; rw [ite_eq_left hy, Kernel.piecewise_apply, ite_eq_left (by simp)]; rfl

theorem kerE_out (κ : Kernel A Y) {a₀ : A} {y₀ y : Y} (hy : y ∉ R) : kerE κ (recE R τ a₀ y₀ y) = Measure.dirac y := by
  unfold kerE recE; rw [ite_eq_right hy, Kernel.piecewise_apply, ite_eq_right (by simp)]; rfl

/-- **The law given the record.** -/
theorem given_ext [IsProbabilityMeasure P] (hR : MeasurableSet R) (hτ : Measurable τ) (hK : Given (P.restrict R) τ id K) {κ : Kernel A Y}
    [IsMarkovKernel κ] (hκ : ∀ᵐ c ∂(P.restrict R).map τ, κ c = K c) (a₀ : A) (y₀ : Y) : Given P (recE R τ a₀ y₀) id (kerE κ) := by
  have hF := measurable_recE hR hτ a₀ y₀
  refine ⟨hF.aemeasurable, aemeasurable_id, (kerE κ).measurable.aemeasurable, ae_of_all _ fun _ => inferInstance, fun A' B hA hB => ?_⟩
  set D := recE R τ a₀ y₀ ⁻¹' A' with hD
  have hDm : MeasurableSet D := hF hA
  have hA1 : MeasurableSet {a : A | (true, a, y₀) ∈ A'} := (measurable_const.prodMk (measurable_id.prodMk measurable_const)) hA
  have e1 : D ∩ R = τ ⁻¹' {a : A | (true, a, y₀) ∈ A'} ∩ R := by
    ext y
    refine and_congr_left fun hy => ?_
    show recE R τ a₀ y₀ y ∈ A' ↔ _
    unfold recE; rw [ite_eq_left hy]; rfl
  have k1 : P ({y | recE R τ a₀ y₀ y ∈ A' ∧ id y ∈ B} ∩ R) = ∫⁻ y in D ∩ R, kerE κ (recE R τ a₀ y₀ y) B ∂P := by
    have h1 := hK.2.2.2.2 _ B hA1 hB
    have hs : MeasurableSet {ω | τ ω ∈ {a : A | (true, a, y₀) ∈ A'} ∧ id ω ∈ B} := (hτ hA1).inter hB
    rw [Measure.restrict_apply hs, Measure.restrict_restrict (hτ hA1), ← e1] at h1
    have e2 : {y | recE R τ a₀ y₀ y ∈ A' ∧ id y ∈ B} ∩ R = {ω | τ ω ∈ {a : A | (true, a, y₀) ∈ A'} ∧ id ω ∈ B} ∩ R := by
      ext y
      have h2 : y ∈ D ∩ R ↔ y ∈ τ ⁻¹' {a : A | (true, a, y₀) ∈ A'} ∩ R := by rw [e1]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨(h2.1 ⟨a, c⟩).1, b⟩, c⟩
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨(h2.2 ⟨a, c⟩).1, b⟩, c⟩
    rw [e2]
    refine h1.trans ?_
    have h3 : ∀ᵐ y ∂P, y ∈ R → κ (τ y) = K (τ y) := (ae_restrict_iff' hR).1 (ae_of_ae_map hτ.aemeasurable hκ)
    refine setLIntegral_congr_fun_ae (hDm.inter hR) ?_
    filter_upwards [h3] with y h4 h5
    rw [kerE_in κ h5.2, h4 h5.2]
  have k2 : P ({y | recE R τ a₀ y₀ y ∈ A' ∧ id y ∈ B} \ R) = ∫⁻ y in D \ R, kerE κ (recE R τ a₀ y₀ y) B ∂P := by
    have h1 : ∫⁻ y in D \ R, kerE κ (recE R τ a₀ y₀ y) B ∂P = ∫⁻ y in D \ R, B.indicator 1 y ∂P :=
      setLIntegral_congr_fun (hDm.diff hR) fun y hy => by rw [kerE_out κ hy.2, Measure.dirac_apply' _ hB]
    rw [h1, lintegral_indicator_one hB, Measure.restrict_apply hB]
    congr 1
    ext y
    exact ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩
  rw [← measure_inter_add_sdiff _ hR, k1, k2, lintegral_inter_add_sdiff _ _ hR]

/-- **The means are a conditional expectation.** -/
theorem cond_ext [Nonempty A] [IsProbabilityMeasure P] (hC : ZBAdmissible C) {X : Y → Fld C} (hX : Measurable X) (hR : MeasurableSet R) (hτ : Measurable τ)
    (hK : Given (P.restrict R) τ id K) {V : A → Window} (hV : ∀ c, V c ≤ C)
    (hM : ∀ᵐ c ∂(P.restrict R).map τ, ∃ M, Gau (V c) (K c) X M) (hint : ∀ φ : Test C, Integrable (fun y => X y φ) P) :
    ∃ M' : A → Fld C, (∀ᵐ c ∂(P.restrict R).map τ, Gau (V c) (K c) X (M' c)) ∧
      ∃ G : MeasurableSpace Y, @N26_2.ConditionalField Y G mY C P X fun y => if y ∈ R then M' (τ y) else X y := by
  have hY : Nonempty Y := by
    by_contra h
    have : IsEmpty Y := not_nonempty_iff.1 h
    have h1 := measure_univ (μ := P)
    rw [Set.univ_eq_empty_iff.2 this, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨y₀⟩ := id hY
  have a₀ : A := Classical.arbitrary A
  obtain ⟨κ, hκ, hκK, -⟩ := N1_1.map_pair_eq_compProd hK
  -- the good parts
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hM.and hκK))
  have hgood : ∀ c ∉ N, ∃ M, Gau (V c) (κ c) X M := fun c hc => by
    by_contra h
    exact hc (hN fun h' => h (by rw [h'.2]; exact h'.1))
  have hae : ∀ᵐ c ∂(P.restrict R).map τ, c ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  let M' : A → Fld C := fun c => if hc : c ∉ N then (hgood c hc).choose else 0
  have hG' : ∀ c ∉ N, Gau (V c) (κ c) X (M' c) := fun c hc => by
    show Gau (V c) (κ c) X (if hc : c ∉ N then (hgood c hc).choose else 0)
    rw [dite_eq_left hc]; exact (hgood c hc).choose_spec
  -- the characters along the multiples of a test
  have hchr : ∀ c ∉ N, ∀ (φ : Test C) (t : ℝ), ∫ y, cis (t * X y φ) ∂κ c = charGaussian (t * M' c φ) (t ^ 2 * greenCov (points (V c)) φ φ) := fun c hc φ t => by
    have := hG' c hc (t • φ)
    rw [map_smul, smul_eq_mul] at this
    rw [show greenCov (points (V c)) (t • φ : Test C) (t • φ : Test C) = t ^ 2 * greenCov (points (V c)) φ φ by
      rw [N26_1Fin.greenCov_smul_left hC (hV c), N26_1Fin.greenCov_comm hC (hV c), N26_1Fin.greenCov_smul_left hC (hV c)]; ring] at this
    rw [← this]
    exact integral_congr_ae (ae_of_all _ fun T => by simp only [map_smul, smul_eq_mul])
  have hXφ : ∀ φ : Test C, Measurable fun y => X y φ := fun φ => (measurable_distOn_apply φ).comp hX
  have hM'm : Measurable M' := measurable_distOn_iff.2 fun φ => by
    have e : (fun c => M' c φ) = fun c => if c ∉ N then ∫ y, X y φ ∂κ c else 0 := by
      funext c
      by_cases hc : c ∉ N
      · rw [ite_eq_left hc]
        exact (mean_of_char (hXφ φ).aemeasurable (N26_1Fin.greenCov_nonneg hC (hV c) φ) (hchr c hc φ)).2.symm
      · rw [ite_eq_right hc]
        show (if hc : c ∉ N then (hgood c hc).choose else 0 : Fld C) φ = 0
        rw [dite_eq_right hc]; rfl
    rw [e]
    exact Measurable.ite hNm.compl ((hXφ φ).stronglyMeasurable.integral_kernel (κ := κ)).measurable measurable_const
  refine ⟨M', by filter_upwards [hae, hκK] with c h1 h2; rw [← h2]; exact hG' c h1, ?_⟩
  set F := recE R τ a₀ y₀ with hF
  have hFm : Measurable F := measurable_recE hR hτ a₀ y₀
  have hGi := given_ext hR hτ hK hκK a₀ y₀
  let M : Y → Fld C := fun y => if y ∈ R then M' (τ y) else X y
  have hMF : M = (fun b : Bool × A × Y => if b.1 = true then M' b.2.1 else X b.2.2) ∘ F := by
    funext y
    by_cases hy : y ∈ R
    · simp only [M, Function.comp_apply, hF, recE, ite_eq_left hy]; simp
    · simp only [M, Function.comp_apply, hF, recE, ite_eq_right hy]; simp
  have hΦ : Measurable fun b : Bool × A × Y => if b.1 = true then M' b.2.1 else X b.2.2 :=
    Measurable.ite (measurable_fst (measurableSet_singleton true)) (hM'm.comp (measurable_fst.comp measurable_snd)) (hX.comp (measurable_snd.comp measurable_snd))
  have hMm : Measurable M := by rw [hMF]; exact hΦ.comp hFm
  refine ⟨readSigma P F, N30_2Ker.readSigma_le F, ⟨hMm.aemeasurable, fun B hB => ?_⟩, fun φ => ?_⟩
  · refine ⟨M ⁻¹' B, mem_readSigma.2 ⟨hMm hB, _, hΦ hB, ae_of_all _ fun y => ?_⟩, ae_of_all _ fun _ => Iff.rfl⟩
    show M y ∈ B ↔ _
    rw [hMF]; rfl
  · refine InteractingSLE.Coupling.MartMeans.condExp_ae_eq_of_condCharFun (𝒢 := readSigma P F)
      (v := fun y => if y ∈ R then greenCov (points (V (τ y))) φ φ else 0) (hint φ) fun t => ?_
    have e : (fun y => Complex.exp (Complex.I * ((t * X y φ : ℝ) : ℂ))) = fun y => cis (t * X y φ) := by
      funext y; unfold cis; rw [mul_comm]
    rw [e]
    have h1 := N27_3K1.fib_condExp hGi (f := fun y => cis (t * X y φ))
      (N30_5Fin.continuous_cisR.measurable.comp ((hXφ φ).const_mul t)) fun y => (N30_5Fin.norm_cisR _).le
    have h2 : ∀ᵐ y ∂P, y ∈ R → τ y ∉ N := (ae_restrict_iff' hR).1 (ae_of_ae_map hτ.aemeasurable hae)
    filter_upwards [h1, h2] with y h3 h4
    refine h3.trans ?_
    by_cases hy : y ∈ R
    · rw [kerE_in κ hy, hchr _ (h4 hy), ite_eq_left hy, ite_eq_left hy]
      unfold charGaussian; congr 1; push_cast; ring
    · have h5 : ∫ y', cis (t * X y' φ) ∂Measure.dirac y = cis (t * X y φ) :=
        integral_dirac' (fun y' => cis (t * X y' φ)) y (N30_5Fin.continuous_cisR.measurable.comp ((hXφ φ).const_mul t)).stronglyMeasurable
      rw [kerE_out κ hy, h5, ite_eq_right hy, ite_eq_right hy]
      unfold cis; congr 1; push_cast; ring

/-- **The logarithmic bound for a closed set.** -/
theorem log_closed {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {U : Window}
    {P : Measure Ω} {h M : Ω → Fld U} {K : Ω → Set ℂ} {m : ℂ → ℝ} (hU : Greenian U)
    (hm : Harmonic (points U) m) (hP : GFF P h m) (hC : N26_2.ConditionalField G P h M)
    (hK : ∀ᵐ x ∂P, IsClosed (K x) ∧ HarmonicDist (M x) (points U \ K x)) :
    ∀ᵐ x ∂P, ∀ L ⊆ points U, IsCompact L → logBound (hvalue (M x)) L (K x) := by
  have hk : ∀ k : ℕ, ∀ᵐ x ∂P, logBound (hvalue (M x)) (N26_2.Lk U k) (K x) := by
    intro k
    set δ₀ : ℝ := 1 / (4 * ((k : ℝ) + 1)) with hδ
    have hδ₀ : 0 < δ₀ := by positivity
    have hsub := N26_2.cthickening_Lk_subset U k
    obtain ⟨V₀, V₁, hV⟩ := N26_2.var_bump U hU (N26_2.isCompact_Lk U k) hδ₀ hsub
    have hQc : IsCompact (cthickening δ₀ (N26_2.Lk U k)) := (N26_2.isCompact_Lk U k).cthickening
    have hQU : cthickening δ₀ (N26_2.Lk U k) ⊆ points U := (cthickening_mono (by linarith) _).trans hsub
    have hle : ∀ n : ℕ, δ₀ * (1 / 2 : ℝ) ^ n ≤ δ₀ := fun n => mul_le_of_le_one_right hδ₀.le (pow_le_one₀ (by norm_num) (by norm_num))
    obtain ⟨Bm, hBm⟩ := hQc.exists_bound_of_continuousOn ((N30_4Fin.HD.cont hm).mono hQU)
    have h1 := N29_8Fin.scale_closed G hm hP hC hK (Q := fun _ => cthickening δ₀ (N26_2.Lk U k)) (fun _ => hQc) (A := volume (cthickening δ₀ (N26_2.Lk U k)))
      hQc.measure_lt_top.ne (a := 0) (fun n => by simp) hδ₀
      (fun n => (cthickening_cthickening_subset (by positivity) hδ₀.le _).trans ((cthickening_mono (by linarith [hle n]) _).trans hsub))
      (Bm := Bm) (fun n y hy => hBm y hy) hV
    filter_upwards [h1, hK] with x hx hKx
    obtain ⟨α, β, N, hN⟩ := hx
    refine N26_2.logBound_of_scale hKx.1 hδ₀ fun n hn z hz hcl => hN n hn z (fun y hy => ⟨hsub ?_, fun h2 => ?_⟩) ?_
    · refine mem_cthickening_of_dist_le _ z _ _ hz ((mem_closedBall.1 hy).trans ?_)
      linarith [hle n]
    · exact absurd (hcl y h2) (not_lt.2 (by rw [dist_comm]; exact hy))
    · exact fun y hy => mem_cthickening_of_dist_le _ z _ _ hz ((mem_closedBall.1 hy).trans (hle n))
  filter_upwards [ae_all_iff.2 hk] with x hx L hLU hL
  obtain ⟨k, hkL⟩ := N26_2.subset_Lk hL hLU
  exact N26_2.logBound_mono (hx k) hkL

end IGBlueprint.Lib.N37_4Fin
