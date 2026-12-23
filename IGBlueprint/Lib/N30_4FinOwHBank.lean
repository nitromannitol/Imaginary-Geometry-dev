import IGBlueprint.Lib.N30_4FinOwHDefs
import IGBlueprint.Lib.N30_4FinCurChr
import IGBlueprint.Lib.N30_5FinMkBase
import IGBlueprint.Lib.N25_5BankTests
import IGBlueprint.Lib.N25_5Fin

/-!
# Node 30.4: the averages of a residual at a random bank

`fibre_zero`: a centred field with the Green covariance of one window has averages at a bank of the window which tend to
zero. `measurableSet_maps`: the charts of a family with values in a window form a measurable set. `randBank`: the step
`RandBank` of `N30_4FinOwHDefs.lean`, from the regular conditional law of the residual in the fibres of the observation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint N22_1Fin LQGMetric N25_5BankTests N25_5BankPairing N26_6
open SupercriticalConformalCovariance (confPushTest)

/-- **The averages in one fibre.** -/
theorem fibre_zero {U A : Window} (hA : ZBAdmissible A) (hAU : A ≤ U) {r : ℝ} {f : ℂ → ℂ} (hf : bankChart (points A) r f)
    {ψ : ℝ → ℝ} {ρ : ℝ} (hψ : smoothReal ψ) (hρ : 0 ≤ ρ) (hρr : ρ < r) (hψS : tsupport ψ ⊆ Ioo (-ρ) ρ)
    (μ : Measure (Fld U)) [IsProbabilityMeasure μ]
    (hμ : ∀ φ : Test U, ∫ k, cis (k φ) ∂μ = charGaussian 0 (greenCov (points A) φ φ)) :
    ∀ᵐ k ∂μ, Tendsto (fun n => pullAdd (hCap r) f (fun _ => 0) k (bankTest (hCap r) ψ n)) atTop (𝓝 0) := by
  have hV : points (hCap r) = halfDisk r := N25_5Fin.coe_hCap r
  have hd : DifferentiableOn ℂ f (points (hCap r)) := by rw [hV]; exact hf.2.1
  have hi : InjOn f (points (hCap r)) := by rw [hV]; exact hf.2.2.1
  have hm : MapsTo f (points (hCap r)) (points U) := by
    rw [hV]; exact fun w hw => hAU (hf.2.2.2.1 hw)
  obtain ⟨Q, hQ, -, hQp⟩ := N21_2Fin.pullAdd_formula_with_testValues hd hi hm
  have hQ' : ∀ φ : Test (hCap r), (Q φ : ℂ → ℝ) = confPushTest (bankBijection hf) φ := fun φ => by
    funext y
    rw [hQ]
    show _ = (f '' halfDisk r).indicator (fun y => ‖deriv (Function.invFunOn f ((hCap r : Window) : Set ℂ)) y‖ ^ 2 *
      φ (Function.invFunOn f ((hCap r : Window) : Set ℂ) y)) y
    rw [hV, N25_5Fin.coe_hCap]
  -- the conditional form over the trivial sigma field
  have hG : GreenGiven μ ⊥ (fun k : Fld U => k) (fun _ => 0) (points ∘ fun _ => A) := by
    refine ⟨aemeasurable_const, fun B _ => N26_1Fin.known_const _ B, fun φ => ?_⟩
    exact (N26_1Fin.condExp_bot_ae _).trans (ae_of_all _ fun _ => hμ φ)
  set C : ℝ := (2 * π) * (∫ x in -ρ..ρ, (ψ x) ^ 2) * (∫ y in (0 : ℝ)..1, (bb y) ^ 2) with hC
  have hC0 : 0 ≤ C := by
    have h1 : 0 ≤ ∫ x in -ρ..ρ, (ψ x) ^ 2 := intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∫ y in (0 : ℝ)..1, (bb y) ^ 2 := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    positivity
  obtain ⟨m, hmr⟩ : ∃ m : ℕ, ((2 : ℝ) ^ m)⁻¹ < (r - ρ) / 2 := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < (r - ρ) / 2 by linarith) (show (1 / 2 : ℝ) < 1 by norm_num)
    exact ⟨m, by rwa [one_div, inv_pow] at hm⟩
  have hdec : ∀ n : ℕ, ((2 : ℝ) ^ (n + m))⁻¹ ≤ ((2 : ℝ) ^ m)⁻¹ := fun n =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_add_left m n))
  have key := N25_5Fin.ae_tendsto_zero (P := μ) (E := univ) (C := C)
    (I := fun n k => pullAdd (hCap r) f (fun _ => 0) k (bankTest (hCap r) ψ (n + m))) hC0 fun n => ?_
  · exact key.mono fun k hk => (tendsto_add_atTop_iff_nat m).1 (hk (mem_univ _))
  set χ : Test U := Q (bankTest (hCap r) ψ (n + m)) with hχ
  refine ⟨fun k => ENNReal.ofReal ((k χ) ^ 2), ((measurable_distOn_apply χ).pow_const 2).ennreal_ofReal.aemeasurable, ?_, ?_⟩
  · have h1 := (bankTest_cov_decay hf le_rfl (n := n + m) (s := (r + ρ) / 2) hρ hψ hψS
      (by linarith [hdec n]) (by linarith)).2
    have h2 := N25_5Fin.lintegral_sq_le (P := μ) bot_le hG χ (S := univ) MeasurableSet.univ
      (C := C * ((2 : ℝ) ^ (n + m))⁻¹) (by positivity) (ae_of_all _ fun _ _ t => by
        show greenCov (points A) (t • χ : Test U) (t • χ : Test U) ≤ _
        rw [N30_5FinMk.gc_t hA]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
        rw [hχ, hQ']
        exact h1)
    rw [Measure.restrict_univ, measure_univ, mul_one] at h2
    refine h2.trans ((ENNReal.ofReal_le_ofReal ?_).trans (le_mul_of_one_le_left zero_le (by norm_num)))
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_add_right n m))
  · refine ae_of_all _ fun k _ => ?_
    rw [hQp (fun _ => 0) continuousOn_const k]
    simp [hχ]

/-- The charts of a family with values in a window. -/
theorem measurableSet_maps {X : Type} [MeasurableSpace X] {U V : Window} {f : X → ℂ → ℂ}
    (hc : ∀ y, ContinuousOn (f y) (points V)) (hm : ∀ w ∈ points V, Measurable fun y => f y w) :
    MeasurableSet {y | MapsTo (f y) (points V) (points U)} := by
  choose D hDc hDs hDd using fun j => TopologicalSpace.exists_countable_dense_subset (exhaustK V j : Set ℂ)
  have he : {y | MapsTo (f y) (points V) (points U)} = ⋂ j : ℕ, ⋃ i : ℕ, ⋂ w ∈ D j,
      {y | ENNReal.ofReal (1 / ((i : ℝ) + 1)) ≤ infEDist (f y w) (points U)ᶜ} := by
    ext y
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro h j
      have hK : IsCompact (f y '' (exhaustK V j : Set ℂ)) :=
        (exhaustK V j).isCompact.image_of_continuousOn ((hc y).mono (exhaustK_subset V j))
      obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open U.isOpen
        (image_subset_iff.2 fun w hw => h (exhaustK_subset V j hw))
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt hδ
      refine ⟨i, fun w hw => le_infEDist.2 fun v hv => ?_⟩
      by_contra! hlt
      refine hv (hδU (mem_thickening_iff.2 ⟨f y w, mem_image_of_mem _ (hDs j hw), ?_⟩))
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt
      rw [dist_comm]
      exact hlt.trans hi
    · intro h w hw
      obtain ⟨j, hj⟩ := exists_exhaustK_superset V (isCompact_singleton (x := w)) (singleton_subset_iff.2 hw)
      obtain ⟨i, hi⟩ := h j
      have hcl : IsClosed ((exhaustK V j : Set ℂ) ∩ f y ⁻¹' {v | ENNReal.ofReal (1 / ((i : ℝ) + 1)) ≤ infEDist v (points U)ᶜ}) :=
        ((hc y).mono (exhaustK_subset V j)).preimage_isClosed_of_isClosed (exhaustK V j).isCompact.isClosed
          (isClosed_le continuous_const continuous_infEDist)
      have h1 := closure_minimal (show D j ⊆ (exhaustK V j : Set ℂ) ∩ f y ⁻¹' {v | ENNReal.ofReal (1 / ((i : ℝ) + 1)) ≤ infEDist v (points U)ᶜ} from
        fun v hv => ⟨hDs j hv, hi v hv⟩) hcl (hDd j (hj rfl))
      by_contra hn
      have h2 : ENNReal.ofReal (1 / ((i : ℝ) + 1)) ≤ infEDist (f y w) (points U)ᶜ := h1.2
      rw [infEDist_zero_of_mem (show f y w ∈ (points U)ᶜ from hn)] at h2
      exact absurd h2 (not_le.2 (ENNReal.ofReal_pos.2 (by positivity)))
  rw [he]
  refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun i => MeasurableSet.biInter (hDc j) fun w hw => ?_
  exact measurableSet_le measurable_const
    (continuous_infEDist.measurable.comp (hm w (exhaustK_subset V j (hDs j hw))))

theorem zero_dist {U : Window} (φ : Test U) : (0 : Fld U) φ = 0 := rfl

/-- The regular conditional law of a field is a disintegration. -/
theorem given_condF {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {U : Window}
    {F : Ω → X} {D : Ω → Fld U} (hF : AEMeasurable F P) (hD : AEMeasurable D P) :
    ∃ κ : Kernel X (Fld U), IsMarkovKernel κ ∧ (P.map F) ⊗ₘ κ = P.map (fun x => (F x, D x)) ∧ Given P F D κ := by
  have h1 : StandardBorelSpace (Fld U) := standardBorelSpace_distOn U
  have h2 : Nonempty (Fld U) := ⟨0⟩
  have hj : (P.map F) ⊗ₘ (condDistrib D F P) = P.map (fun x => (F x, D x)) := compProd_map_condDistrib hF hD
  exact ⟨condDistrib D F P, inferInstance, hj, given_cond hF hD⟩

/-- The characters of a residual in the fibres. -/
theorem fib_res {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {U : Window}
    {F : Ω → X} {D : Ω → Fld U} {A : Ω → Window} {K : X → Measure (Fld U)} (hU : U = ⊤ ∨ ZBAdmissible U) (hK : Given P F D K)
    (hA : ∀ᵐ x ∂P, A x ≤ U ∧ ZBAdmissible (A x) ∧ (points (A x)).Nonempty)
    (hG : GreenGiven P (readSigma P F) D (fun _ => 0) (points ∘ A)) :
    ∀ᵐ x ∂P, ∀ φ : Test U, ∫ k, cis (k φ) ∂K (F x) = charGaussian ((0 : Fld U) φ) (greenCov (points (A x)) φ φ) := by
  rcases hU with rfl | hU
  · exact fib_plane (M := fun _ => 0) hK (hA.mono fun x hx => ⟨hx.2.1, hx.2.2⟩) hG
  · exact N27_3K1.fib_char (M := fun _ => 0) hU hK (hA.mono fun x hx => ⟨(A x).isOpen, hx.1⟩) hG

/-- **The averages of a residual at a random bank tend to zero.** -/
theorem randBank : RandBank := by
  intro Ω X _ _ P _ U F D A hU hF hD hA hG r f hch ψ ρ hψ hρ hρr hψS
  by_cases hr : 0 < r
  swap
  · exact ae_of_all _ fun x h => absurd h.1 hr
  classical
  have hV : points (hCap r) = halfDisk r := N25_5Fin.coe_hCap r
  have : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  obtain ⟨κ, hκ, hj, hK⟩ := given_condF hF hD
  have hchar : ∀ᵐ x ∂P, ∀ φ : Test U, ∫ k, cis (k φ) ∂κ (F x) = charGaussian 0 (greenCov (points (A x)) φ φ) :=
    (fib_res hU hK hA hG).mono fun x hx φ => (hx φ).trans (congrArg (charGaussian · _) (zero_dist φ))
  -- the good observations
  obtain ⟨S₁, hS₁m, hS₁, hS₁c⟩ : ∃ S₁ : Set X, MeasurableSet S₁ ∧ (∀ᵐ y ∂P.map F, y ∈ S₁) ∧
      ∀ y ∈ S₁, DifferentiableOn ℂ (f y) (points (hCap r)) ∧ InjOn (f y) (points (hCap r)) := by
    obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 hch.conf)
    refine ⟨Nᶜ, h2.compl, measure_eq_zero_iff_ae_notMem.1 h3, fun y hy => ?_⟩
    by_contra hn
    exact hy (h1 hn)
  let f₁ : X → ℂ → ℂ := fun y => if y ∈ S₁ then f y else id
  have hf₁ : ∀ y ∈ S₁, f₁ y = f y := fun y hy => ite_eq_left hy
  have hf₁' : ∀ y ∉ S₁, f₁ y = id := fun y hy => ite_eq_right hy
  have hf₁c : ∀ y, DifferentiableOn ℂ (f₁ y) (points (hCap r)) ∧ InjOn (f₁ y) (points (hCap r)) := fun y => by
    by_cases hy : y ∈ S₁
    · rw [hf₁ y hy]; exact hS₁c y hy
    · rw [hf₁' y hy]; exact ⟨differentiableOn_id, injOn_id _⟩
  have hf₁m : ∀ w ∈ points (hCap r), Measurable fun y => f₁ y w := fun w hw => by
    have he : (fun y => f₁ y w) = fun y => if y ∈ S₁ then f y w else w := by
      funext y; by_cases hy : y ∈ S₁
      · rw [hf₁ y hy, ite_eq_left hy]
      · rw [hf₁' y hy, ite_eq_right hy]; rfl
    rw [he]; exact Measurable.ite hS₁m (hch.read w hw) measurable_const
  set S₂ : Set X := {y | MapsTo (f₁ y) (points (hCap r)) (points U)} with hS₂
  have hS₂m : MeasurableSet S₂ := measurableSet_maps (fun y => (hf₁c y).1.continuousOn) hf₁m
  -- the default chart
  obtain ⟨g, hg1, hg2, hg3⟩ : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (points (hCap r)) ∧ InjOn g (points (hCap r)) ∧
      MapsTo g (points (hCap r)) (points U) := by
    obtain ⟨x, hx⟩ := hA.exists
    obtain ⟨u, hu⟩ := hx.2.2
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 U.isOpen u (hx.1 hu)
    have hq : ((δ / r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    refine ⟨fun w => u + ((δ / r : ℝ) : ℂ) * w, by fun_prop, fun a _ b _ h => ?_, fun w hw => hδU ?_⟩
    · exact mul_left_cancel₀ hq (add_left_cancel h)
    · rw [hV] at hw
      have hw' : ‖w‖ < r := mem_ball_zero_iff.1 hw.2
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      calc δ / r * ‖w‖ < δ / r * r := mul_lt_mul_of_pos_left hw' (by positivity)
        _ = δ := by field_simp
  let f₂ : X → ℂ → ℂ := fun y => if y ∈ S₂ then f₁ y else g
  have hf₂ : ∀ y ∈ S₂, f₂ y = f₁ y := fun y hy => ite_eq_left hy
  have hf₂' : ∀ y ∉ S₂, f₂ y = g := fun y hy => ite_eq_right hy
  have hf₂c : ∀ y, DifferentiableOn ℂ (f₂ y) (points (hCap r)) ∧ InjOn (f₂ y) (points (hCap r)) ∧
      MapsTo (f₂ y) (points (hCap r)) (points U) := fun y => by
    by_cases hy : y ∈ S₂
    · rw [hf₂ y hy]; exact ⟨(hf₁c y).1, (hf₁c y).2, hy⟩
    · rw [hf₂' y hy]; exact ⟨hg1, hg2, hg3⟩
  have hf₂m : ∀ w ∈ points (hCap r), Measurable fun y => f₂ y w := fun w hw => by
    have he : (fun y => f₂ y w) = fun y => if y ∈ S₂ then f₁ y w else g w := by
      funext y; by_cases hy : y ∈ S₂
      · rw [hf₂ y hy, ite_eq_left hy]
      · rw [hf₂' y hy, ite_eq_right hy]
    rw [he]; exact Measurable.ite hS₂m (hf₁m w hw) measurable_const
  have hread := N21_2Fin.measurable_pullAdd_chartFamily (U := U) f₂ (fun _ _ => 0) (fun y => (hf₂c y).1)
    (fun y => (hf₂c y).2.1) (fun y => (hf₂c y).2.2) hf₂m (fun _ => continuousOn_const) (fun _ _ => measurable_const)
  set E : Set (X × Fld U) := {q | Tendsto (fun n => pullAdd (hCap r) (f₂ q.1) (fun _ => 0) q.2 (bankTest (hCap r) ψ n))
    atTop (𝓝 0)} with hE
  have hEm : MeasurableSet E := by
    refine measurableSet_tendsto (𝓝 0) fun n => ?_
    exact (measurable_distOn_apply _).comp (hread.comp measurable_swap)
  set T : Set X := {y | κ y (Prod.mk y ⁻¹' Eᶜ) = 0} with hT
  have hTm : MeasurableSet T := (Kernel.measurable_kernel_prodMk_left hEm.compl) (measurableSet_singleton 0)
  have h1 : ∀ᵐ q ∂(P.map F) ⊗ₘ κ, q.1 ∈ T → q ∈ E := by
    refine (Measure.ae_compProd_iff ((measurable_fst hTm).compl.union hEm |>.congr ?_)).2 (ae_of_all _ fun y => ?_)
    · ext q; simp only [mem_union, mem_compl_iff, mem_preimage]; exact Iff.symm imp_iff_not_or
    · by_cases hy : y ∈ T
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hy] with k hk _
        exact not_not.1 hk
      · exact ae_of_all _ fun k h => absurd h hy
  rw [hj] at h1
  filter_upwards [ae_of_ae_map (hF.prodMk hD) h1, ae_of_ae_map hF hS₁, hchar, hA] with x h2 h3 h4 h5 hb
  have e1 : f₁ (F x) = f (F x) := hf₁ _ h3
  have h6 : F x ∈ S₂ := by
    show MapsTo (f₁ (F x)) _ _
    rw [e1, hV]; exact fun w hw => h5.1 (hb.2.2.2.1 hw)
  have e2 : f₂ (F x) = f (F x) := (hf₂ _ h6).trans e1
  have h7 := fibre_zero h5.2.1 h5.1 hb hψ hρ hρr hψS (κ (F x)) h4
  have h8 : F x ∈ T := by
    refine measure_eq_zero_iff_ae_notMem.2 (h7.mono fun k hk => not_not.2 ?_)
    show Tendsto (fun n => pullAdd (hCap r) (f₂ (F x)) (fun _ => 0) k (bankTest (hCap r) ψ n)) atTop (𝓝 0)
    rw [e2]; exact hk
  have h9 : Tendsto (fun n => pullAdd (hCap r) (f₂ (F x)) (fun _ => 0) (D x) (bankTest (hCap r) ψ n)) atTop (𝓝 0) := h2 h8
  rwa [e2] at h9

end IGBlueprint.Lib.N30_4Fin
