import IGBlueprint.Lib.N78_KmvNer
import IGBlueprint.Lib.N78_KmvOff

/-!
# Node 78.1: the tests which cross a thin trace

`cross`: let the conditional mean of a test given a σ-algebra `G` (which knows the path `Z`) be the mean of the test under the
law given `Z`, for every test off the path. If the path is thin, this is true for every test. Cut the test into its pieces at scale
`n`; the difference of the two means is carried by the pieces near the path, and given the path the sum of the means of
their absolute values tends to zero (`near_abs`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Kmv

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 InteractingSLE.WangWu IGBlueprint.Lib.N78_Kmi IGBlueprint.Lib.N78_Kmn
open IGBlueprint.Lib.N4_5K (offTr)

section Abs

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The absolute value of a conditional mean. -/
theorem abs_cond (G : MeasurableSpace Ω) {f : Ω → ℝ} (hf : Integrable[mΩ] f P) :
    ∀ᵐ ω ∂P, |(P[f | G]) ω| ≤ (P[fun ω => |f ω| | G]) ω := by
  have h1 : P[f | G] ≤ᵐ[P] P[fun ω => |f ω| | G] := condExp_mono hf hf.abs (Eventually.of_forall fun ω => le_abs_self _)
  have h2 : P[-f | G] ≤ᵐ[P] P[fun ω => |f ω| | G] := condExp_mono hf.neg hf.abs (Eventually.of_forall fun ω => neg_le_abs _)
  filter_upwards [h1, h2, condExp_neg (μ := P) f G] with ω a b c
  rw [c] at b
  exact abs_le.2 ⟨by have : -(P[f | G]) ω ≤ _ := b; linarith, a⟩

end Abs

/-- The mean of a test is the sum of the means of its pieces. -/
theorem piece_sum (k : ℝ) (hk : 0 < k) (w : Word) (hw : w.ordered) (μ : Measure (Curve × HField)) [IsProbabilityMeasure μ]
    (hμ : μ.map Prod.snd = (paired k w).map Prod.snd) (φ : HTest) {R : ℝ} (hR : tsupport φ ⊆ closedBall 0 R) (hR0 : 0 ≤ R) (n : ℕ) :
    ∀ᵐ c ∂μ.map Prod.fst, testMean μ φ c = ∑ j ∈ pouIdx (scaleIdx R n), testMean μ (pouTest φ n j) c := by
  have hdec : ∑ j ∈ pouIdx (scaleIdx R n), pouTest φ n j = φ := sum_pouTest hR (le_scaleIdx R n)
  filter_upwards [(pieces_sq k hk w hw μ hμ φ hR0).1] with c h2
  unfold testMean
  rw [← integral_finsetSum _ (h2 n)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show u φ = ∑ j ∈ pouIdx (scaleIdx R n), u (pouTest φ n j)
  rw [← map_sum, hdec]

section Cross

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Curve}
  {h : Ω → HField} {μ : Measure (Curve × HField)} [IsProbabilityMeasure μ]

/-- A function of the field: its conditional mean given the path is its mean under the law given the path. -/
theorem cond_fun {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hZ : Measurable Z) (hh : Measurable h) (hP : P.map (fun ω => (Z ω, h ω)) = μ) {g : HField → E}
    (hg : StronglyMeasurable g) (hi : Integrable (fun ω => g (h ω)) P) :
    P[fun ω => g (h ω) | MeasurableSpace.comap Z inferInstance] =ᵐ[P] fun ω => ∫ u, g u ∂μ.condKernel (Z ω) := by
  have he := condExp_ae_eq_integral_condDistrib (μ := P) (X := Z) (Y := h) (f := g) hZ hh.aemeasurable hg hi
  have hk (ν ν' : Measure (Curve × HField)) [IsFiniteMeasure ν] [IsFiniteMeasure ν'] (e : ν = ν') :
      ν.condKernel = ν'.condKernel := by subst ν; rfl
  have e : condDistrib h Z P = μ.condKernel := by
    rw [condDistrib]
    exact hk _ _ hP
  rw [e] at he
  exact he

/-- **Tests which cross a thin path.** `Y ψ`, `A ψ` stand for the conditional means of the test `ψ` and of its absolute value
given the larger σ-algebra. -/
theorem cross_core (k : ℝ) (hk : 0 < k) (w : Word) (hw : w.ordered) (hZ : Measurable Z) (hh : Measurable h)
    (hP : P.map (fun ω => (Z ω, h ω)) = μ) (hμ : μ.map Prod.snd = (paired k w).map Prod.snd)
    (hthin : ThinTrace (μ.map Prod.fst)) (hi : ∀ ψ : HTest, Integrable (fun ω => h ω ψ) P)
    {Y A : HTest → Ω → ℝ} (hYi : ∀ ψ, Integrable (Y ψ) P) (hAi : ∀ ψ, Integrable (A ψ) P)
    (hYA : ∀ ψ, ∀ᵐ ω ∂P, |Y ψ ω| ≤ A ψ ω)
    (hA : ∀ ψ : HTest, P[A ψ | MeasurableSpace.comap Z inferInstance] =ᵐ[P] P[fun ω => |h ω ψ| | MeasurableSpace.comap Z inferInstance])
    (hsum : ∀ (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → HTest), ∀ᵐ ω ∂P, Y (∑ j ∈ s, f j) ω = ∑ j ∈ s, Y (f j) ω)
    (hfar : ∀ ψ : HTest, ∀ᵐ ω ∂P, tsupport ψ ⊆ (offTr (Z ω) : Set ℂ) → Y ψ ω = testMean μ ψ (Z ω)) (φ : HTest) :
    ∀ᵐ ω ∂P, Y φ ω = testMean μ φ (Z ω) := by
  have hlaw := fst_law hZ hh hP
  have hσ : MeasurableSpace.comap Z inferInstance ≤ mΩ := hZ.comap_le
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R, hR, hR0⟩ : ∃ R, tsupport φ ⊆ closedBall 0 R ∧ 0 ≤ R :=
    ⟨|R₀|, hR₀.trans (closedBall_subset_closedBall (le_abs_self _)), abs_nonneg _⟩
  set I : ℕ → Finset (ℤ × ℤ) := fun n => pouIdx (scaleIdx R n)
  set ψ : ℕ → ℤ × ℤ → HTest := fun n j => pouTest φ n j with hψ
  have hdec : ∀ n, ∑ j ∈ I n, ψ n j = φ := fun n => sum_pouTest hR (le_scaleIdx R n)
  -- the event that a piece meets the path
  set N : ℕ → ℤ × ℤ → Set Curve := fun n j => {c | tsupport (ψ n j) ⊆ (offTr c : Set ℂ)}ᶜ with hN
  have hNm : ∀ n j, MeasurableSet (N n j) := fun n j =>
    (N4_5ZV.measurableSet_compact_subset_offTr (ψ n j).hasCompactSupport.isCompact).compl
  -- the mean of the absolute value
  set a : HTest → Curve → ℝ := fun φ c => ∫ u, |u φ| ∂μ.condKernel c with ha
  have hag : ∀ φ : HTest, StronglyMeasurable fun u : HField => |u φ| := fun φ =>
    (continuous_abs.measurable.comp (LQGMetric.measurable_distOn_apply φ)).stronglyMeasurable
  have hae : ∀ φ : HTest, P[fun ω => |h ω φ| | MeasurableSpace.comap Z inferInstance] =ᵐ[P] fun ω => a φ (Z ω) := fun φ =>
    cond_fun hZ hh hP (hag φ) (hi φ).abs
  have hai : ∀ φ : HTest, Integrable (fun ω => a φ (Z ω)) P := fun φ => integrable_condExp.congr (hae φ)
  have ham : ∀ φ : HTest, Measurable (a φ) := fun φ => ((hag φ).integral_kernel (κ := μ.condKernel)).measurable
  have hta : ∀ φ c, |testMean μ φ c| ≤ a φ c := fun φ c => abs_integral_le_integral_abs
  have hti : ∀ φ : HTest, Integrable (fun ω => testMean μ φ (Z ω)) P := fun φ =>
    (hai φ).mono ((measurable_testMean φ).comp hZ).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hta φ _).trans (le_abs_self _))
  have htsum : ∀ n, ∀ᵐ ω ∂P, testMean μ φ (Z ω) = ∑ j ∈ I n, testMean μ (ψ n j) (Z ω) := fun n => by
    have h1 := piece_sum k hk w hw μ hμ φ hR hR0 n
    rw [hlaw] at h1
    exact ae_of_ae_map hZ.aemeasurable h1
  set Δ : Ω → ℝ := fun ω => |Y φ ω - testMean μ φ (Z ω)| with hΔ
  have hΔi : Integrable Δ P := ((hYi φ).sub (hti φ)).abs
  -- the bound by the pieces near the path
  set Γ : ℕ → ℤ × ℤ → Ω → ℝ := fun n j => (Z ⁻¹' N n j).indicator fun ω => A (ψ n j) ω + a (ψ n j) (Z ω) with hΓ
  have hΓi : ∀ n j, Integrable (Γ n j) P := fun n j => ((hAi _).add (hai _)).indicator (hZ (hNm n j))
  have hle : ∀ n, Δ ≤ᵐ[P] ∑ j ∈ I n, Γ n j := fun n => by
    have h1 := hsum (I n) (ψ n)
    rw [hdec n] at h1
    filter_upwards [h1, htsum n, ae_all_iff.2 fun j => hYA (ψ n j), ae_all_iff.2 fun j => hfar (ψ n j)] with ω b c d e
    rw [hΔ, Finset.sum_apply]
    simp only
    rw [b, c, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    by_cases hj : tsupport (ψ n j) ⊆ (offTr (Z ω) : Set ℂ)
    · rw [e j hj, sub_self, abs_zero, hΓ]
      simp only
      rw [indicator_of_notMem (fun h' : ω ∈ Z ⁻¹' N n j => h' hj)]
    · rw [hΓ]
      simp only
      rw [indicator_of_mem (show ω ∈ Z ⁻¹' N n j from hj)]
      exact (abs_sub _ _).trans (add_le_add (d j) (hta _ _))
  have hΓc : ∀ n j, P[Γ n j | MeasurableSpace.comap Z inferInstance] =ᵐ[P]
      (Z ⁻¹' N n j).indicator fun ω => 2 * a (ψ n j) (Z ω) := fun n j => by
    have h1 := condExp_indicator (m := MeasurableSpace.comap Z inferInstance) ((hAi (ψ n j)).add (hai (ψ n j))) ⟨N n j, hNm n j, rfl⟩
    have h2 := condExp_add (hAi (ψ n j)) (hai (ψ n j)) (MeasurableSpace.comap Z inferInstance)
    have h3 : P[fun ω => a (ψ n j) (Z ω) | MeasurableSpace.comap Z inferInstance] = fun ω => a (ψ n j) (Z ω) :=
      condExp_of_stronglyMeasurable hσ (((ham _).comp (comap_measurable Z)).stronglyMeasurable) (hai _)
    refine h1.trans ?_
    filter_upwards [h2, hA (ψ n j), hae (ψ n j)] with ω b c d
    by_cases hω : ω ∈ Z ⁻¹' N n j
    · rw [indicator_of_mem hω, indicator_of_mem hω, b, Pi.add_apply, c, d, h3, two_mul]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
  have hD : ∀ n, ∀ᵐ ω ∂P, (P[Δ | MeasurableSpace.comap Z inferInstance]) ω ≤ 2 * ∑ j ∈ near φ R n (Z ω), a (ψ n j) (Z ω) := fun n => by
    have h1 : P[Δ | MeasurableSpace.comap Z inferInstance] ≤ᵐ[P] P[∑ j ∈ I n, Γ n j | MeasurableSpace.comap Z inferInstance] :=
      condExp_mono hΔi (integrable_finsetSum' _ fun j _ => hΓi n j) (hle n)
    have h2 := condExp_finsetSum (s := I n) (fun j _ => hΓi n j) (MeasurableSpace.comap Z inferInstance)
    filter_upwards [h1, h2, ae_all_iff.2 (hΓc n)] with ω b c d
    refine b.trans (le_of_eq ?_)
    rw [c, Finset.sum_apply, Finset.mul_sum, near, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [d j]
    by_cases hj : tsupport (ψ n j) ⊆ (offTr (Z ω) : Set ℂ)
    · rw [indicator_of_notMem (fun h' : ω ∈ Z ⁻¹' N n j => h' hj), ite_eq_right]
      rintro ⟨y, hy, ht⟩
      exact (hj hy).2 ht
    · rw [indicator_of_mem (show ω ∈ Z ⁻¹' N n j from hj), ite_eq_left]
      obtain ⟨y, hy, hn⟩ := Set.not_subset.1 hj
      exact ⟨y, hy, by_contra fun ht => hn ⟨(ψ n j).tsupport_subset hy, ht⟩⟩
  have hzero : ∀ᵐ ω ∂P, (P[Δ | MeasurableSpace.comap Z inferInstance]) ω ≤ 0 := by
    have h1 := near_abs k hk w hw μ hμ hthin φ hR0
    rw [hlaw] at h1
    filter_upwards [ae_of_ae_map hZ.aemeasurable h1, ae_all_iff.2 hD] with ω b c
    have h2 := b.const_mul 2
    rw [mul_zero] at h2
    exact ge_of_tendsto' h2 c
  have hint : ∫ ω, Δ ω ∂P = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun ω => abs_nonneg _)
    rw [← integral_condExp hσ]
    exact integral_nonpos_of_ae hzero
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => abs_nonneg _) hΔi).1 hint] with ω hω
  exact sub_eq_zero.1 (abs_eq_zero.1 hω)

end Cross

end IGBlueprint.Lib.N78_Kmv
