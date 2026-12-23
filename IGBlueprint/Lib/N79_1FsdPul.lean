import IGBlueprint.Lib.N48_2FinPul
import IGBlueprint.Lib.N27_1FinCond

/-!
# Node 79.1, `DiskStep`: a Gaussian kernel of the plane in a random chart

`pull_gen`: the lemma `pull_green` of 48.2 for any admissible window `U` in the place of the half-plane, and for any σ-algebra. Let the plane field `D` be, given `Z`, Gaussian on the
open set `O` with the mean `N`. In a chart `γ` from `U` onto a part of the plane which is closed in `O`, with the summand `β`, both read from `Z`, the field is Gaussian on the
preimage of `O`, for all tests of `U`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open LQGMetric (ZBAdmissible measurable_distOn_apply distGen)

namespace IGBlueprint.Lib.N79_1Fsd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N32_3Fin (Ker Parts)
open IGBlueprint.Lib.N4_7Inv (fam gen bW exists_cover exists_fam)
open IGBlueprint.Lib.N48_2Fin (incl_apply cls points_cls parts_cls meas_cis_apply)

/-! ### Tests in a chart -/

section Chart
variable {γ : ℂ → ℂ} {U V : Window}

/-- The push of a test of a window to the plane. -/
def psh (hγ : IsConformalBijection γ (U : Set ℂ) (V : Set ℂ)) (φ : Test U) : PlaneTest := N2_3R.incl V ⊤ (confPushTest hγ φ)

theorem psh_push (hγ : IsConformalBijection γ (U : Set ℂ) (V : Set ℂ)) (φ : Test U) : N21_2Fin.IsPush γ U φ (psh hγ φ) := by
  have h := N21_2Fin.isPush_confPushTest hγ φ
  refine ⟨fun y hy => ?_, fun z hz => ?_⟩
  · exact (incl_apply le_top _ y).trans (h.off y hy)
  · rw [psh, incl_apply le_top]; exact h.val z hz

theorem psh_supp (hγ : IsConformalBijection γ (U : Set ℂ) (V : Set ℂ)) (φ : Test U) : tsupport (psh hγ φ : ℂ → ℝ) ⊆ points V := by
  have e : (psh hγ φ : ℂ → ℝ) = confPushTest hγ φ := funext fun z => incl_apply le_top _ z
  rw [e]; exact (confPushTest hγ φ).tsupport_subset

theorem pull_apply (hγ : IsConformalBijection γ (U : Set ℂ) (V : Set ℂ)) {β : ℂ → ℝ} (hβ : ContinuousOn β (points U)) (T : PlaneField) (φ : Test U) :
    pullAdd U γ β T φ = T (psh hγ φ) + ∫ z, β z * φ z := by
  obtain ⟨P, hP, -, h⟩ := PlaneTurn.pullAdd_formula_with_testValues (U := ⊤) (V := U) hγ.1 hγ.2.injOn (mapsTo_univ _ _)
  rw [h β hβ T φ]
  congr 2
  ext y
  rw [hP φ y, psh, incl_apply le_top]
  have e : γ '' points U = (V : Set ℂ) := hγ.2.image_eq
  rw [e]
  rfl

/-- **The countable family of tests is dense**, in each chart. -/
theorem exists_seq (hγ : IsConformalBijection γ (U : Set ℂ) (V : Set ℂ)) (φ : Test U) :
    ∃ (i : ℕ → ℕ) (ψ : ℕ → Test U), Tendsto ψ atTop (𝓝 φ) ∧ ∀ n, psh hγ (ψ n) = fam (i n) := by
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
  have hinv : IsConformalBijection (Function.invFunOn γ (U : Set ℂ)) (V : Set ℂ) (U : Set ℂ) :=
    InteractingSLE.isConformalBijection_invFunOn U.isOpen hγ
  -- the inverse of the push
  have hback : ∀ χ : Test V, confPushTest hγ (confPushTest hinv χ) = χ := fun χ => by
    have p1 := N21_2Fin.isPush_confPushTest hinv χ
    have p2 := N21_2Fin.isPush_confPushTest hγ (confPushTest hinv χ)
    ext y
    by_cases hy : y ∈ (V : Set ℂ)
    · obtain ⟨z, hz, rfl⟩ := hγ.2.surjOn hy
      have hz' : Function.invFunOn γ (U : Set ℂ) (γ z) = z := hγ.2.injOn.leftInvOn_invFunOn hz
      have a1 := p1.val (γ z) hy
      have a2 := p2.val z hz
      rw [hz'] at a1
      have d1 : HasDerivAt γ (deriv γ z) z := (hγ.1.differentiableAt (U.isOpen.mem_nhds hz)).hasDerivAt
      have d2 : HasDerivAt (Function.invFunOn γ (U : Set ℂ)) (deriv (Function.invFunOn γ (U : Set ℂ)) (γ z)) (γ z) :=
        (hinv.1.differentiableAt (V.isOpen.mem_nhds hy)).hasDerivAt
      have d3 := d2.comp z d1
      have d4 : HasDerivAt (Function.invFunOn γ (U : Set ℂ) ∘ γ) 1 z := (hasDerivAt_id z).congr_of_eventuallyEq (by
        filter_upwards [U.isOpen.mem_nhds hz] with w hw using hγ.2.injOn.leftInvOn_invFunOn hw)
      have d5 : ‖deriv (Function.invFunOn γ (U : Set ℂ)) (γ z)‖ * ‖deriv γ z‖ = 1 := by
        rw [← norm_mul, d3.unique d4, norm_one]
      have d6 : ‖deriv γ z‖ ≠ 0 := fun h => by rw [h, mul_zero] at d5; exact zero_ne_one d5
      have a3 : confPushTest hinv χ z * (‖deriv (Function.invFunOn γ (U : Set ℂ)) (γ z)‖ ^ 2 * ‖deriv γ z‖ ^ 2) =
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
    by_cases hz : z ∈ points U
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

/-- The Green form in the chart. -/
theorem psh_cov (hγ : IsConformalBijection γ (U : Set ℂ) (V : Set ℂ)) {O : Window} (hO : ZBAdmissible O)
    (hcl : ∀ p ∈ points O, p ∈ closure (points V) → p ∈ points V) (φ : Test U) :
    greenCov (points O) (psh hγ φ) (psh hγ φ) = greenCov {w | w ∈ points U ∧ γ w ∈ points O} φ φ := by
  have hP := parts_cls hcl
  rw [N32_3FinSp.gc_off hO hP (N32_3FinSp.off_of_supp (psh_supp hγ φ) (disjoint_left.2 fun p hp hp' => by
    have h2 : p ∈ points (cls V) := hp'.2
    have h3 : p ∈ (closure (points V))ᶜ := points_cls V ▸ h2
    exact h3 (subset_closure hp)))]
  have hB : IsOpen {w | w ∈ points U ∧ γ w ∈ points O} := hγ.1.continuousOn.isOpen_inter_preimage U.isOpen O.isOpen
  have h1 := N24_3Fin.green_push (U := V) (V := U) (g := γ) hγ.1 hγ.2 (K := (points O)ᶜ) (K' := {w | w ∈ points U ∧ γ w ∈ points O}ᶜ)
    O.isOpen.isClosed_compl hB.isClosed_compl (fun z hz => by
      show γ z ∉ points O ↔ ¬ (z ∈ points U ∧ γ z ∈ points O)
      exact not_congr ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩) (N21_2Fin.isPush_confPushTest hγ φ) (N21_2Fin.isPush_confPushTest hγ φ)
  have e1 : points V \ (points O)ᶜ = points (O ⊓ V) := by rw [sdiff_compl]; exact inter_comm _ _
  have e2 : points U \ {w | w ∈ points U ∧ γ w ∈ points O}ᶜ = {w | w ∈ points U ∧ γ w ∈ points O} := by
    rw [sdiff_compl]; exact inter_eq_self_of_subset_right fun w hw => hw.1
  rw [e1, e2] at h1
  have e3 : (psh hγ φ : ℂ → ℝ) = confPushTest hγ φ := funext fun z => incl_apply le_top _ z
  rw [e3]
  exact h1

end Chart


/-! ### The fibres -/

section Fibre
variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → X}
  {D N : Ω → PlaneField} {O : Ω → Window} {U : Window}

/-- **The kernel in a random chart**, for all tests of the window. -/
theorem pull_gen (hU : ZBAdmissible U) (hZ : Measurable Z) (hD : AEMeasurable D P) (hO : ∀ᵐ x ∂P, ZBAdmissible (O x))
    (hG : ∀ φ : PlaneTest, condExp (MeasurableSpace.comap Z mX) P (fun x => cis (D x φ)) =ᵐ[P] fun x => charGaussian (N x φ) (greenCov (points (O x)) φ φ))
    {γ : X → ℂ → ℂ} {β : X → ℂ → ℝ} {V : X → Window}
    (hγ : ∀ z, IsConformalBijection (γ z) (U : Set ℂ) (V z : Set ℂ)) (hγm : ∀ w ∈ points U, Measurable fun z => γ z w)
    (hβ : ∀ z, ContinuousOn (β z) (points U)) (hβm : ∀ w ∈ points U, Measurable fun z => β z w)
    (hcl : ∀ᵐ x ∂P, ∀ p ∈ points (O x), p ∈ closure (points (V (Z x))) → p ∈ points (V (Z x))) (φ : Test U) :
    ∀ᵐ x ∂P, condExp (MeasurableSpace.comap Z mX) P (fun x => cis (pullAdd U (γ (Z x)) (β (Z x)) (D x) φ)) x =
      charGaussian (pullAdd U (γ (Z x)) (β (Z x)) (N x) φ) (greenCov {w | w ∈ points U ∧ γ (Z x) w ∈ points (O x)} φ φ) := by
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have i2 : Nonempty PlaneField := ⟨0⟩
  set K := condDistrib D Z P with hK
  have hc : ∀ f : X × PlaneField → ℂ, Measurable f → (∀ y, ‖f y‖ ≤ 1) →
      condExp (MeasurableSpace.comap Z mX) P (fun x => f (Z x, D x)) =ᵐ[P] fun x => ∫ T, f (Z x, T) ∂K (Z x) := fun f hf hb =>
    condExp_prod_ae_eq_integral_condDistrib hZ hD hf.stronglyMeasurable
      (Integrable.of_bound (hf.comp_aemeasurable (hZ.aemeasurable.prodMk hD)).aestronglyMeasurable 1 (ae_of_all _ fun x => hb _))
  have hm : Measurable fun p : X × PlaneField => cis (pullAdd U (γ p.1) (β p.1) p.2 φ) :=
    (meas_cis_apply φ).comp ((N29_2.measurable_pullAdd_chartFamily (U := ⊤) (V := U) γ β (fun z => (hγ z).1)
      (fun z => (hγ z).2.injOn) (fun z => mapsTo_univ _ _) hγm hβ hβm).comp measurable_swap)
  have h0 : ∀ᵐ x ∂P, ∀ i : ℕ, ∫ T, cis (T (fam i)) ∂K (Z x) = charGaussian (N x (fam i)) (greenCov (points (O x)) (fam i) (fam i)) := by
    rw [ae_all_iff]; intro i
    filter_upwards [hc (fun y => cis (y.2 (fam i))) ((meas_cis_apply (fam i)).comp measurable_snd) fun y => (N27_1Fin.norm_cis_one _).le, hG (fam i)] with x h2 h3
    rw [← h2, h3]
  filter_upwards [hc _ hm fun _ => (N27_1Fin.norm_cis_one _).le, h0, hO, hcl] with x h1 h2 h3 h4
  have hγ' := hγ (Z x)
  have e : ∀ T : PlaneField, cis (pullAdd U (γ (Z x)) (β (Z x)) T φ) = cis (T (psh hγ' φ)) * cis (∫ z, β (Z x) z * φ z) := fun T => by
    rw [pull_apply hγ' (hβ (Z x)), N42_1Fin.cis_add]
  -- the characters in the fibre
  have hfib : ∫ T, cis (T (psh hγ' φ)) ∂K (Z x) = charGaussian (N x (psh hγ' φ)) (greenCov {w | w ∈ points U ∧ γ (Z x) w ∈ points (O x)} φ φ) := by
    obtain ⟨i, ψ, hψ, hi⟩ := exists_seq hγ' φ
    have hB : IsOpen {w | w ∈ points U ∧ γ (Z x) w ∈ points (O x)} := hγ'.1.continuousOn.isOpen_inter_preimage U.isOpen (O x).isOpen
    let W : Window := ⟨{w | w ∈ points U ∧ γ (Z x) w ∈ points (O x)}, hB⟩
    have hWU : W ≤ U := fun w hw => hw.1
    have hcont : ∀ T : PlaneField, Tendsto (fun n => T (psh hγ' (ψ n))) atTop (𝓝 (T (psh hγ' φ))) := fun T => by
      have h5 : Continuous fun χ : Test U => T (psh hγ' χ) :=
        T.continuous.comp ((N2_3R.incl (V (Z x)) ⊤).continuous.comp (confPushTest hγ').continuous)
      exact (h5.tendsto φ).comp hψ
    have h5 : Tendsto (fun n => greenCov {w | w ∈ points U ∧ γ (Z x) w ∈ points (O x)} (ψ n) (ψ n)) atTop
        (𝓝 (greenCov {w | w ∈ points U ∧ γ (Z x) w ∈ points (O x)} φ φ)) := N27_1Fin.tendsto_cov (A := W) hU hWU hψ
    have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
    have h7 := (hcc.tendsto _).comp ((hcont (N x)).prodMk_nhds h5)
    have h8 : Tendsto (fun n => ∫ T, cis (T (psh hγ' (ψ n))) ∂K (Z x)) atTop (𝓝 (∫ T, cis (T (psh hγ' φ)) ∂K (Z x))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => (meas_cis_apply _).aestronglyMeasurable)
        (integrable_const _) (fun k => ae_of_all _ fun h => (N27_1Fin.norm_cis_one _).le) (ae_of_all _ fun T => ?_)
      exact (N27_1Fin.cis_cont.tendsto _).comp (hcont T)
    refine tendsto_nhds_unique h8 (h7.congr fun n => ?_)
    show charGaussian (N x (psh hγ' (ψ n))) (greenCov _ (ψ n) (ψ n)) = _
    rw [hi n, h2 (i n), ← hi n, psh_cov hγ' h3 h4]
  refine h1.trans ?_
  simp only [e]
  rw [integral_mul_const, hfib, pull_apply hγ' (hβ (Z x)), N27_3K1.charG_eq, N27_3K1.charG_eq (_ + _), N42_1Fin.cis_add, mul_assoc]

end Fibre

end IGBlueprint.Lib.N79_1Fsd
