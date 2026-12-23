import IGBlueprint.Lib.N37_4FinTipChr
import IGBlueprint.Lib.N29_8PropLaw
import IGBlueprint.Lib.N27_6FinFbD
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N62_8FinPrMov
import IGBlueprint.Lib.N28_2FinMove

/-!
# Node 37.4, heights at a tip: sure properties under the conditional law

`fib_drop`: a sure property of the field, the stopped part and independent data holds for almost every field under the law given the stopped
part. `nice_two`: two residuals of one field give the boundary values of the difference of the two means.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric
open IGBlueprint.Lib.N37_2Fin (Nice)

section Drop

variable {Ω Y A B V : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace V]

/-- **Sure properties in the fibres of the stopped part.** -/
theorem fib_drop [Nonempty Y] [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace V] {J : Measure Ω} [IsProbabilityMeasure J]
    (hJ : StdAe J) {Z : Ω → Y} {W : Ω → B} (hZ : Measurable Z) (hW : Measurable W) (hi : IndepFun Z W J) {R : Set Y} (hR : MeasurableSet R)
    {w₀ : Set B} (hw : MeasurableSet w₀) {τ : Y → A} (hτ : Measurable τ) {K : A → Measure Y} (hK : Given ((J.map Z).restrict R) τ id K)
    {ψ : Y → V} (hψ : Measurable ψ) {Q : A → B → V → Prop} (hQ : ∀ᵐ y ∂J, Z y ∈ R → W y ∈ w₀ → Q (τ (Z y)) (W y) (ψ (Z y))) :
    ∀ᵐ y ∂J, Z y ∈ R → W y ∈ w₀ → ∀ᵐ x ∂K (τ (Z y)), Q (τ (Z y)) (W y) (ψ x) := by
  obtain ⟨κ, hκ, hκK, hj⟩ := N1_1.map_pair_eq_compProd hK
  have : IsProbabilityMeasure (J.map Z) := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (J.map W) := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  set E : Set Ω := {y | Z y ∈ R ∧ W y ∈ w₀} with hE
  have hEm : MeasurableSet E := (hZ hR).inter (hW hw)
  let Φ : Ω → (A × B) × V := fun y => ((τ (Z y), W y), ψ (Z y))
  have hΦ : Measurable Φ := ((hτ.comp hZ).prodMk hW).prodMk (hψ.comp hZ)
  have h1 : ∀ᵐ q ∂(J.restrict E).map Φ, Q q.1.1 q.1.2 q.2 :=
    ae_map_of_ae' hΦ (stdAe_restrict hJ E) (stdAe_std _) ((ae_restrict_iff' hEm).2 (hQ.mono fun y hy h => hy h.1 h.2))
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have h2 : ∀ᵐ y ∂J.restrict E, Φ y ∉ N := ae_of_ae_map hΦ.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hN0)
  -- the law of the pair
  have hp : (J.restrict E).map (fun y => (Z y, W y)) = ((J.map Z).restrict R).prod ((J.map W).restrict w₀) := by
    rw [Measure.prod_restrict, ← (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable).1 hi,
      Measure.restrict_map (hZ.prodMk hW) (hR.prod hw)]
    rfl
  have hm1 : Measurable fun q : Y × B => (((τ q.1, q.2), ψ q.1) : (A × B) × V) :=
    ((hτ.comp measurable_fst).prodMk measurable_snd).prodMk (hψ.comp measurable_fst)
  have h3 : ∀ᵐ q ∂((J.map Z).restrict R).prod ((J.map W).restrict w₀), ((τ q.1, q.2), ψ q.1) ∉ N := by
    rw [← hp]; exact (ae_map_iff (hZ.prodMk hW).aemeasurable (hm1 hNm.compl)).2 h2
  have h4 : ∀ᵐ w ∂(J.map W).restrict w₀, ∀ᵐ z ∂(J.map Z).restrict R, ((τ z, w), ψ z) ∉ N := by
    have := (Measure.ae_prod_mem_iff_ae_ae_mem (μ := (J.map W).restrict w₀) (ν := (J.map Z).restrict R) (s := (fun q : B × Y => ((τ q.2, q.1), ψ q.2)) ⁻¹' Nᶜ)
      ((hm1.comp measurable_swap) hNm.compl)).1 ?_
    · exact this
    · rw [← Measure.prod_swap]
      exact (ae_map_iff measurable_swap.aemeasurable ((hm1.comp measurable_swap) hNm.compl)).2 h3
  have h5 : ∀ᵐ w ∂(J.map W).restrict w₀, ∀ᵐ z ∂(J.map Z).restrict R, ∀ᵐ x ∂κ (τ z), ((τ z, w), ψ x) ∉ N := by
    filter_upwards [h4] with w hw'
    have hm2 : Measurable fun q : A × Y => (((q.1, w), ψ q.2) : (A × B) × V) :=
      (measurable_fst.prodMk measurable_const).prodMk (hψ.comp measurable_snd)
    have k1 : ∀ᵐ q ∂(((J.map Z).restrict R).map τ) ⊗ₘ κ, ((q.1, w), ψ q.2) ∉ N := by
      rw [← hj]; exact (ae_map_iff (hτ.prodMk measurable_id).aemeasurable (hm2 hNm.compl)).2 hw'
    exact ae_of_ae_map hτ.aemeasurable (Measure.ae_ae_of_ae_compProd k1)
  -- back to the sample
  let κ' : Kernel (Y × B) Y := κ.comap (fun q => τ q.1) (hτ.comp measurable_fst)
  have hm3 : MeasurableSet {q : (Y × B) × Y | ((τ q.1.1, q.1.2), ψ q.2) ∈ N} :=
    (((hτ.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk (hψ.comp measurable_snd)) hNm
  have hm4 : MeasurableSet {q : Y × B | κ (τ q.1) {x | ((τ q.1, q.2), ψ x) ∈ N} = 0} :=
    (Kernel.measurable_kernel_prodMk_left (κ := κ') hm3) (measurableSet_singleton 0)
  have h6 : ∀ᵐ q ∂((J.map Z).restrict R).prod ((J.map W).restrict w₀), κ (τ q.1) {x | ((τ q.1, q.2), ψ x) ∈ N} = 0 := by
    rw [← Measure.prod_swap, ae_map_iff measurable_swap.aemeasurable hm4]
    refine (Measure.ae_prod_mem_iff_ae_ae_mem (s := Prod.swap ⁻¹' {q : Y × B | κ (τ q.1) {x | ((τ q.1, q.2), ψ x) ∈ N} = 0}) (measurable_swap hm4)).2 ?_
    filter_upwards [h5] with w h7
    filter_upwards [h7] with z h8
    exact measure_eq_zero_iff_ae_notMem.2 h8
  have h7 : ∀ᵐ y ∂J.restrict E, κ (τ (Z y)) {x | ((τ (Z y), W y), ψ x) ∈ N} = 0 := by
    rw [← hp] at h6
    exact ae_of_ae_map (hZ.prodMk hW).aemeasurable h6
  have hKe : ∀ᵐ y ∂J, Z y ∈ R → κ (τ (Z y)) = K (τ (Z y)) :=
    ae_of_ae_map hZ.aemeasurable ((ae_restrict_iff' hR).1 (ae_of_ae_map hτ.aemeasurable hκK))
  filter_upwards [(ae_restrict_iff' hEm).1 h7, hKe] with y k1 k2 k3 k4
  rw [← k2 k3]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (k1 ⟨k3, k4⟩)] with x k5
  by_contra k6
  exact k5 (hN k6)

end Drop

/-! ### Fields -/

variable {U C : Window}

theorem move_apply (c : ℝ) (h : Fld C) (φ : Test C) : moveField C 0 c h φ = h φ + c * mass φ := by
  rw [N28_2Fin.moveField_apply (N27_1Fin.zero_maps C)]
  congr 2
  ext w
  rw [N28_2Fin.bk_apply, sub_zero]

/-- Residuals are read in a part. -/
theorem nice_part (hCU : C ≤ U) {r c : ℝ} {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (halfDisk r)) (hi : InjOn f (halfDisk r))
    (hm : MapsTo f (halfDisk r) (points C)) {h N : Fld U} (h1 : Nice r (pullAdd (hCap r) f (fun _ => 0) (moveField U 0 c h - N))) :
    Nice r (pullAdd (hCap r) f (fun _ => 0) (moveField C 0 c (restrictField C h) - restrictField C N)) := by
  have hO : points (hCap r) = halfDisk r := N25_5Fin.coe_hCap r
  rw [← hO] at hd hi hm
  have e1 : moveField C 0 c (restrictField C h) - restrictField C N = restrictField C (moveField U 0 c h - N) := by
    rw [N4_1.restrictField_sub hCU, N62_8Fin.restrict_move (N27_1Fin.zero_maps U) hCU, N62_8Fin.move_restrict hCU (N27_1Fin.zero_maps C)]
  have e2 : pullAdd (hCap r) f (fun _ => 0) (restrictField C (moveField U 0 c h - N)) = pullAdd (hCap r) f (fun _ => 0) (moveField U 0 c h - N) := by
    rw [← N21_2.pullAdd_id_restrict hCU, N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) hCU continuousOn_const hd hi hm continuousOn_const]
    exact N4_6FieldRead.pullAdd_congr_on _ (fun z _ => rfl) fun z _ => zero_add _
  rw [e1, e2]; exact h1

/-- **Two residuals of one field.** -/
theorem nice_two {A : Window} (hAC : A ≤ C) {r c : ℝ} {f : ℂ → ℂ} (hf : bankChart (points A) r f) {h M N : Fld C} {g g' : ℂ → ℝ}
    (hg : Harmonic (points A) g) (hg' : Harmonic (points A) g') (hM : Represents M (points A) g)
    (hN : Represents N (points A) g') (h1 : Nice r (pullAdd (hCap r) f (fun _ => 0) (h - M)))
    (h2 : Nice r (pullAdd (hCap r) f (fun _ => 0) (moveField C 0 c h - N))) {y : ℝ} (hy : y ∈ Ioo (-r) r) :
    Tendsto (fun w => (g (f w) + c) - g' (f w)) (𝓝[halfDisk r] (y : ℂ)) (𝓝 0) := by
  have e : h - M = moveField C 0 c h - moveField C 0 c M := N25_2.fld_ext fun φ => by
    show h φ - M φ = moveField C 0 c h φ - moveField C 0 c M φ
    rw [move_apply, move_apply]; ring
  rw [e] at h1
  refine N27_6Fin.nice_diff (g := fun z => g z + c) hAC hf (fun z hz => (hg z hz).add (InnerProductSpace.harmonicAt_const _)) hg' (fun φ hφ => ?_) hN h1 h2 hy
  have i1 := N27_1Fin.integrable_harm (N30_4Fin.HD.cont hg) φ hφ
  rw [move_apply, hM φ hφ]
  simp only [add_mul]
  rw [integral_add i1 (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport |>.const_mul c), integral_const_mul]
  rfl

end IGBlueprint.Lib.N37_4Fin
