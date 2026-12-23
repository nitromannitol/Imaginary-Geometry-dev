import IGBlueprint.Lib.N32_3FinSpE
import IGBlueprint.Lib.N27_3K1Fib
import IGBlueprint.Lib.N24_3FinSrc
import IGBlueprint.Lib.N42_1FinFibLaw
import IGBlueprint.Lib.N4_7Inv
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N32_3FinDefs

/-!
# Node 48.2: a Gaussian kernel of the plane in a random chart

`pull_green`: let the plane field `H` be, given the record `Z`, Gaussian on the open set `O` with the mean `N`. In a chart `γ` of a part of
the plane which is closed in `O`, with the summand `β`, both read from the record, the field is Gaussian on the preimage of `O`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open LQGMetric (ZBAdmissible measurable_distOn_apply distGen)

namespace IGBlueprint.Lib.N48_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N32_3Fin (Ker Parts)
open IGBlueprint.Lib.N4_7Inv (fam gen bW exists_cover exists_fam)

/-! ### Tests in a chart -/

section Chart
variable {γ : ℂ → ℂ} {V : Window}

/-- The push of a test of the half-plane to the plane. -/
def psh (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ)) (φ : HTest) : PlaneTest := N2_3R.incl V ⊤ (confPushTest hγ φ)

theorem incl_apply {V U : Window} (h : V ≤ U) (φ : Test V) (z : ℂ) : N2_3R.incl V U φ z = φ z := by
  simp [N2_3R.incl, TestFunction.monoCLM_apply, h]

theorem psh_push (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ)) (φ : HTest) : N21_2Fin.IsPush γ hWin φ (psh hγ φ) := by
  have h := N21_2Fin.isPush_confPushTest hγ φ
  refine ⟨fun y hy => ?_, fun z hz => ?_⟩
  · exact (incl_apply le_top _ y).trans (h.off y hy)
  · rw [psh, incl_apply le_top]; exact h.val z hz

theorem psh_supp (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ)) (φ : HTest) : tsupport (psh hγ φ : ℂ → ℝ) ⊆ points V := by
  have e : (psh hγ φ : ℂ → ℝ) = confPushTest hγ φ := funext fun z => incl_apply le_top _ z
  rw [e]; exact (confPushTest hγ φ).tsupport_subset

theorem pull_apply (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ)) {β : ℂ → ℝ} (hβ : ContinuousOn β H) (T : PlaneField) (φ : HTest) :
    pullAdd hWin γ β T φ = T (psh hγ φ) + ∫ z, β z * φ z := by
  obtain ⟨P, hP, -, h⟩ := PlaneTurn.pullAdd_formula_with_testValues (U := ⊤) (V := hWin) hγ.1 hγ.2.injOn (mapsTo_univ _ _)
  rw [h β hβ T φ]
  congr 2
  ext y
  rw [hP φ y, psh, incl_apply le_top]
  have e : γ '' points hWin = (V : Set ℂ) := hγ.2.image_eq
  rw [e]
  rfl

/-- **The countable family of tests is dense**, in each chart. -/
theorem exists_seq (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ)) (φ : HTest) :
    ∃ (i : ℕ → ℕ) (ψ : ℕ → HTest), Tendsto ψ atTop (𝓝 φ) ∧ ∀ n, psh hγ (ψ n) = fam (i n) := by
  have hK : IsCompact (tsupport (confPushTest hγ φ : ℂ → ℝ)) := (confPushTest hγ φ).hasCompactSupport.isCompact
  obtain ⟨t, h1, h2⟩ := exists_cover hK V.isOpen (confPushTest hγ φ).tsupport_subset
  have hbV : bW t ≤ V := h2
  -- the push as a test of the smaller window
  let φ' : Test (bW t) := ⟨confPushTest hγ φ, (confPushTest hγ φ).contDiff, (confPushTest hγ φ).hasCompactSupport, h1⟩
  have h3 : ∃ j : ℕ → ℕ × ℕ, Tendsto (fun i => distGen (bW t) (j i)) atTop (𝓝 φ') := by
    obtain ⟨n, hn⟩ := LQGMetric.exists_exhaustK_superset (bW t) φ'.hasCompactSupport.isCompact φ'.tsupport_subset
    obtain ⟨ψ, hψ⟩ : ∃ ψ, LQGMetric.iotaK (bW t) n ψ = φ' := ⟨LQGMetric.mkT (bW t) φ' hn, by ext; rfl⟩
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 (LQGMetric.denseRange_denseSeqK (bW t) n ψ)
    choose j hj using hs
    refine ⟨fun i => (n, j i), ?_⟩
    rw [← hψ]
    refine (((LQGMetric.iotaK (bW t) n).continuous.tendsto ψ).comp hlim).congr fun i => ?_
    rw [Function.comp_apply, ← hj i]
    rfl
  obtain ⟨j, hj⟩ := h3
  have hinv : IsConformalBijection (Function.invFunOn γ (hWin : Set ℂ)) (V : Set ℂ) (hWin : Set ℂ) :=
    InteractingSLE.isConformalBijection_invFunOn hWin.isOpen hγ
  -- the inverse of the push
  have hback : ∀ χ : Test V, confPushTest hγ (confPushTest hinv χ) = χ := fun χ => by
    have p1 := N21_2Fin.isPush_confPushTest hinv χ
    have p2 := N21_2Fin.isPush_confPushTest hγ (confPushTest hinv χ)
    ext y
    by_cases hy : y ∈ (V : Set ℂ)
    · obtain ⟨z, hz, rfl⟩ := hγ.2.surjOn hy
      have hz' : Function.invFunOn γ (hWin : Set ℂ) (γ z) = z := hγ.2.injOn.leftInvOn_invFunOn hz
      have a1 := p1.val (γ z) hy
      have a2 := p2.val z hz
      rw [hz'] at a1
      have d1 : HasDerivAt γ (deriv γ z) z := (hγ.1.differentiableAt (hWin.isOpen.mem_nhds hz)).hasDerivAt
      have d2 : HasDerivAt (Function.invFunOn γ (hWin : Set ℂ)) (deriv (Function.invFunOn γ (hWin : Set ℂ)) (γ z)) (γ z) :=
        (hinv.1.differentiableAt (V.isOpen.mem_nhds hy)).hasDerivAt
      have d3 := d2.comp z d1
      have d4 : HasDerivAt (Function.invFunOn γ (hWin : Set ℂ) ∘ γ) 1 z := (hasDerivAt_id z).congr_of_eventuallyEq (by
        filter_upwards [hWin.isOpen.mem_nhds hz] with w hw using hγ.2.injOn.leftInvOn_invFunOn hw)
      have d5 : ‖deriv (Function.invFunOn γ (hWin : Set ℂ)) (γ z)‖ * ‖deriv γ z‖ = 1 := by
        rw [← norm_mul, d3.unique d4, norm_one]
      have d6 : ‖deriv γ z‖ ≠ 0 := fun h => by rw [h, mul_zero] at d5; exact zero_ne_one d5
      have a3 : confPushTest hinv χ z * (‖deriv (Function.invFunOn γ (hWin : Set ℂ)) (γ z)‖ ^ 2 * ‖deriv γ z‖ ^ 2) =
          confPushTest hγ (confPushTest hinv χ) (γ z) * ‖deriv γ z‖ ^ 2 * 1 := by
        rw [a2, ← mul_pow, d5]; ring
      have a4 : χ (γ z) * ‖deriv γ z‖ ^ 2 = confPushTest hγ (confPushTest hinv χ) (γ z) * ‖deriv γ z‖ ^ 2 := by
        rw [← a1, mul_assoc, a3, mul_one]
      exact (mul_right_cancel₀ (pow_ne_zero 2 d6) a4).symm
    · rw [χ.zero_on_compl hy, (confPushTest hγ (confPushTest hinv χ)).zero_on_compl hy]
  have hback' : confPushTest hinv (confPushTest hγ φ) = φ := by
    have p1 := N21_2Fin.isPush_confPushTest hγ φ
    have p2 := N21_2Fin.isPush_confPushTest hγ (confPushTest hinv (confPushTest hγ φ))
    rw [hback] at p2
    ext z
    by_cases hz : z ∈ points hWin
    · rw [← p2.val z hz, p1.val z hz]
    · rw [φ.zero_on_compl hz, (confPushTest hinv (confPushTest hγ φ)).zero_on_compl hz]
  choose i hi using fun n => exists_fam (t, j n)
  refine ⟨i, fun n => confPushTest hinv (N2_3R.incl (bW t) V (distGen (bW t) (j n))), ?_, fun n => ?_⟩
  · have h4 := (((confPushTest hinv).continuous.comp (N2_3R.incl (bW t) V).continuous).tendsto φ').comp hj
    have e : N2_3R.incl (bW t) V φ' = confPushTest hγ φ := by ext z; rw [incl_apply hbV]; rfl
    have e' : (⇑(confPushTest hinv) ∘ ⇑(N2_3R.incl (bW t) V)) φ' = φ := by rw [Function.comp_apply, e, hback']
    rw [e'] at h4
    exact h4
  · ext z
    rw [psh, hback, incl_apply le_top, incl_apply hbV, hi n, N4_7Inv.gen_apply]

/-- The outside of a window. -/
def cls (V : Window) : Window := win (closure (points V))ᶜ

theorem points_cls (V : Window) : points (cls V) = (closure (points V))ᶜ := isClosed_closure.isOpen_compl.interior_eq

/-- The two parts of an open set. -/
theorem parts_cls {O V : Window} (hcl : ∀ p ∈ points O, p ∈ closure (points V) → p ∈ points V) : Parts O (O ⊓ cls V) (O ⊓ V) := by
  have e : points (O ⊓ cls V) = points O ∩ (closure (points V))ᶜ := by
    rw [← points_cls]; rfl
  refine ⟨Subset.antisymm (fun p hp => ?_) (union_subset inter_subset_left inter_subset_left), ?_⟩
  · by_cases hc : p ∈ closure (points V)
    · exact Or.inr ⟨hp, hcl p hp hc⟩
    · exact Or.inl (e ▸ ⟨hp, hc⟩)
  · rw [e]
    exact disjoint_left.2 fun p hp hp' => hp.2 (subset_closure hp'.2)

/-- The Green form in the chart. -/
theorem psh_cov (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ)) {O : Window} (hO : ZBAdmissible O)
    (hcl : ∀ p ∈ points O, p ∈ closure (points V) → p ∈ points V) (φ : HTest) :
    greenCov (points O) (psh hγ φ) (psh hγ φ) = greenCov {w | w ∈ H ∧ γ w ∈ points O} φ φ := by
  have hP := parts_cls hcl
  rw [N32_3FinSp.gc_off hO hP (N32_3FinSp.off_of_supp (psh_supp hγ φ) (disjoint_left.2 fun p hp hp' => by
    have h2 : p ∈ points (cls V) := hp'.2
    have h3 : p ∈ (closure (points V))ᶜ := points_cls V ▸ h2
    exact h3 (subset_closure hp)))]
  have hB : IsOpen {w | w ∈ H ∧ γ w ∈ points O} := hγ.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H O.isOpen
  have h1 := N24_3Fin.green_push (U := V) (V := hWin) (g := γ) hγ.1 hγ.2 (K := (points O)ᶜ) (K' := {w | w ∈ H ∧ γ w ∈ points O}ᶜ)
    O.isOpen.isClosed_compl hB.isClosed_compl (fun z hz => by
      show γ z ∉ points O ↔ ¬ (z ∈ H ∧ γ z ∈ points O)
      exact not_congr ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩) (N21_2Fin.isPush_confPushTest hγ φ) (N21_2Fin.isPush_confPushTest hγ φ)
  have e1 : points V \ (points O)ᶜ = points (O ⊓ V) := by rw [sdiff_compl]; exact inter_comm _ _
  have e2 : points hWin \ {w | w ∈ H ∧ γ w ∈ points O}ᶜ = {w | w ∈ H ∧ γ w ∈ points O} := by
    rw [sdiff_compl]; exact inter_eq_self_of_subset_right fun w hw => hw.1
  rw [e1, e2] at h1
  have e3 : (psh hγ φ : ℂ → ℝ) = confPushTest hγ φ := funext fun z => incl_apply le_top _ z
  rw [e3]
  exact h1

end Chart

/-! ### The fibres of a record -/

section Fibre
variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → X}

theorem meas_cis_apply {U : Window} (φ : Test U) : Measurable fun T : Fld U => cis (T φ) :=
  N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ)

/-- **Conditional expectations of a function of the record and the field** are integrals in the fibres. -/
theorem cond_joint {C : Type} [MeasurableSpace C] [Nonempty C] {K : X → Measure C} {G : Ω → C}
    (hK : Given P Z G K) {f : X × C → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    P[fun x => f (Z x, G x) | readSigma P Z] =ᵐ[P] fun x => ∫ y, f (Z x, y) ∂K (Z x) := by
  obtain ⟨κ, hκ, hκK, hj⟩ := N1_1.map_pair_eq_compProd hK
  have hF := hK.1
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  have hfm : AEStronglyMeasurable (fun x => f (Z x, G x)) P := (hf.comp_aemeasurable (hF.prodMk hK.2.1)).aestronglyMeasurable
  have hfi : Integrable (fun x => f (Z x, G x)) P := Integrable.of_bound hfm 1 (ae_of_all _ fun x => hb _)
  let c : X → ℂ := fun y => ∫ x', f (y, x') ∂κ y
  have hcm : StronglyMeasurable c := hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  have hcb : ∀ y, ‖c y‖ ≤ 1 := fun y => by
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun x => hb _)).trans ?_
    simp
  have hle := N42_1Fin.readSigma_le (P := P) Z
  have hcF : AEStronglyMeasurable (fun x => c (Z x)) P := hcm.aestronglyMeasurable.comp_aemeasurable hF
  have hcFi : Integrable (fun x => c (Z x)) P := Integrable.of_bound hcF 1 (ae_of_all _ fun x => hcb _)
  have h1 : (fun x => c (Z x)) =ᵐ[P] P[fun x => f (Z x, G x) | readSigma P Z] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle hfi (fun s _ _ => hcFi.integrableOn) ?_ ?_
    · intro s hs _
      obtain ⟨h2, C', hC, h3⟩ := N22_1Fin.mem_readSigma.1 hs
      have h4 : s =ᵐ[P] Z ⁻¹' C' := h3.mono fun x hx => propext hx
      rw [setIntegral_congr_set h4, setIntegral_congr_set h4]
      have h5 : ∫ x in Z ⁻¹' C', c (Z x) ∂P = ∫ y in C', c y ∂P.map Z := by
        rw [setIntegral_map hC hcm.aestronglyMeasurable hF]
      have h6 : ∫ x in Z ⁻¹' C', f (Z x, G x) ∂P = ∫ z in C' ×ˢ univ, f z ∂(P.map Z) ⊗ₘ κ := by
        rw [← hj, setIntegral_map (hC.prod MeasurableSet.univ) hf.aestronglyMeasurable
          (hF.prodMk hK.2.1)]
        refine setIntegral_congr_set (Eventually.of_forall fun x => ?_)
        apply propext
        show Z x ∈ C' ↔ (Z x, G x) ∈ C' ×ˢ univ
        simp
      rw [h5, h6, Measure.setIntegral_compProd hC MeasurableSet.univ
        (Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun z => hb _)).integrableOn]
      simp only [Measure.restrict_univ]
      rfl
    · refine ⟨fun x => c (hF.mk Z x), ?_, hF.ae_eq_mk.mono fun x hx => by show c _ = c _; rw [hx]⟩
      have h7 : readSigma P Z = readSigma P (hF.mk Z) := N22_1Fin.readSigma_congr hF.ae_eq_mk
      rw [h7]
      exact hcm.comp_measurable (N42_1Fin.measurable_readSigma_of (G := hF.mk Z) measurable_id hF.measurable_mk
        (Eventually.of_forall fun _ => rfl))
  refine h1.symm.trans ?_
  filter_upwards [ae_of_ae_map hF hκK] with x hx
  show ∫ x', f (Z x, x') ∂κ (Z x) = _
  rw [hx]

variable {D N : Ω → PlaneField} {O : Ω → Window} {K : X → Measure PlaneField}

/-- **The characters in a fibre**, for all tests of a chart at once. -/
theorem fib_pull (hK : Given P Z D K) (hO : ∀ᵐ x ∂P, ZBAdmissible (O x)) (hG : GreenGiven P (readSigma P Z) D N fun x => points (O x)) :
    ∀ᵐ x ∂P, ∀ (γ : ℂ → ℂ) (V : Window) (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ)),
      (∀ p ∈ points (O x), p ∈ closure (points V) → p ∈ points V) → ∀ φ : HTest,
        ∫ T, cis (T (psh hγ φ)) ∂K (Z x) = charGaussian (N x (psh hγ φ)) (greenCov {w | w ∈ H ∧ γ w ∈ points (O x)} φ φ) := by
  have h1 : ∀ᵐ x ∂P, ∀ i : ℕ, ∫ T, cis (T (fam i)) ∂K (Z x) = charGaussian (N x (fam i)) (greenCov (points (O x)) (fam i) (fam i)) := by
    rw [ae_all_iff]; intro i
    filter_upwards [N27_3K1.fib_condExp hK (meas_cis_apply (fam i)) fun x => (N27_1Fin.norm_cis_one _).le, hG.2.2 (fam i)] with x h2 h3
    rw [← h2, h3]
  have hp : ∀ᵐ x ∂P, IsProbabilityMeasure (K (Z x)) := ae_of_ae_map hK.1 hK.2.2.2.1
  filter_upwards [h1, hO, hp] with x h2 h3 h4 γ V hγ hcl φ
  obtain ⟨i, ψ, hψ, hi⟩ := exists_seq hγ φ
  have hB : IsOpen {w | w ∈ H ∧ γ w ∈ points (O x)} := hγ.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H (O x).isOpen
  have hBH : {w | w ∈ H ∧ γ w ∈ points (O x)} ⊆ H := fun w hw => hw.1
  have hcont : ∀ T : PlaneField, Tendsto (fun n => T (psh hγ (ψ n))) atTop (𝓝 (T (psh hγ φ))) := fun T => by
    have h5 : Continuous fun χ : HTest => T (psh hγ χ) :=
      T.continuous.comp ((N2_3R.incl V ⊤).continuous.comp (confPushTest hγ).continuous)
    exact (h5.tendsto φ).comp hψ
  have h5 := (N42_1Fin.cov_tendsto hB hBH (N42_1Fin.tendsto_cov_gen hψ hB hBH) φ).1
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have h7 := (hcc.tendsto _).comp ((hcont (N x)).prodMk_nhds h5)
  have h8 : Tendsto (fun n => ∫ T, cis (T (psh hγ (ψ n))) ∂K (Z x)) atTop (𝓝 (∫ T, cis (T (psh hγ φ)) ∂K (Z x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun h => (N27_1Fin.norm_cis_one _).le) (ae_of_all _ fun T => ?_)
    · exact (meas_cis_apply _).aestronglyMeasurable
    · exact (N27_1Fin.cis_cont.tendsto _).comp (hcont T)
  refine tendsto_nhds_unique h8 (h7.congr fun n => ?_)
  show charGaussian (N x (psh hγ (ψ n))) (N42_1Fin.gc _ (ψ n) (ψ n)) = _
  rw [hi n, h2 (i n), ← hi n, psh_cov hγ h3 hcl]

/-- **The kernel in a random chart.** -/
theorem pull_green (hD : AEMeasurable D P) (hZ : AEMeasurable Z P) (hO : ∀ᵐ x ∂P, ZBAdmissible (O x))
    (hG : GreenGiven P (readSigma P Z) D N fun x => points (O x)) {γ : X → ℂ → ℂ} {β : X → ℂ → ℝ} {V : X → Window}
    (hγ : ∀ z, IsConformalBijection (γ z) (hWin : Set ℂ) (V z : Set ℂ)) (hγm : ∀ w ∈ H, Measurable fun z => γ z w)
    (hβ : ∀ z, ContinuousOn (β z) H) (hβm : ∀ w ∈ H, Measurable fun z => β z w) {E : Set X}
    (hcl : ∀ᵐ x ∂P, Z x ∈ E → ∀ p ∈ points (O x), p ∈ closure (points (V (Z x))) → p ∈ points (V (Z x))) (φ : HTest) :
    ∀ᵐ x ∂P, Z x ∈ E → P[fun x => cis (pullAdd hWin (γ (Z x)) (β (Z x)) (D x) φ) | readSigma P Z] x =
      charGaussian (pullAdd hWin (γ (Z x)) (β (Z x)) (N x) φ) (greenCov {w | w ∈ H ∧ γ (Z x) w ∈ points (O x)} φ φ) := by
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have i2 : Nonempty PlaneField := ⟨0⟩
  have hK := N22_1Fin.given_condDistrib (P := P) hZ hD
  have hm : Measurable fun p : X × PlaneField => cis (pullAdd hWin (γ p.1) (β p.1) p.2 φ) :=
    (meas_cis_apply φ).comp ((N29_2.measurable_pullAdd_chartFamily (U := ⊤) (V := hWin) γ β (fun z => (hγ z).1)
      (fun z => (hγ z).2.injOn) (fun z => mapsTo_univ _ _) hγm hβ hβm).comp measurable_swap)
  filter_upwards [cond_joint hK hm fun _ => (N27_1Fin.norm_cis_one _).le, fib_pull hK hO hG, hcl] with x h1 h2 h3 hx
  rw [h1, pull_apply (hγ (Z x)) (hβ (Z x))]
  have e : ∀ T : PlaneField, cis (pullAdd hWin (γ (Z x)) (β (Z x)) T φ) =
      cis (T (psh (hγ (Z x)) φ)) * cis (∫ z, β (Z x) z * φ z) := fun T => by
    rw [pull_apply (hγ (Z x)) (hβ (Z x)), N42_1Fin.cis_add]
  show ∫ T, cis (pullAdd hWin (γ (Z x)) (β (Z x)) T φ) ∂_ = _
  simp only [e]
  rw [integral_mul_const, h2 _ _ (hγ (Z x)) (h3 hx) φ, N27_3K1.charG_eq, N27_3K1.charG_eq (_ + _), N42_1Fin.cis_add, mul_assoc]

end Fibre

end IGBlueprint.Lib.N48_2Fin
