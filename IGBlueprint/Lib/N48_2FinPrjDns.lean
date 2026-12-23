import IGBlueprint.Lib.N48_2FinPrjGen
import IGBlueprint.Lib.N48_2FinFld

/-!
# Node 48.2, step 14: the character identities in a fibre, for all tests of a chart

`seq_in`: a test of the half-plane is a limit of tests whose pushes are in the countable family and have their support in a given open set.
`dns`: the identity for the countable family holds for all pushed tests. `fib_core`: its form for orthonormal tests of the half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical
open scoped RealInnerProductSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

namespace IGBlueprint.Lib.N48_2Fin.Prj
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N25_3Fin IGBlueprint.Lib.N32_3FinSp LQGMetric
open IGBlueprint.Lib.N2_2Integrand (psiT remainder_eq sum_add_remainder coefficients_eq covL covL_apply regular_test inner_covVec_dirTest inner_covVec_dirTest_left greenCov_eq_inner norm_sq_shift dirTest_eq_zero_of_harmonic dirTest_eq_lapTest)
open IGBlueprint.Lib.N4_7Inv (fam gen bW exists_cover exists_fam)
open InteractingSLE (IsHarmonicDistOn)
open InteractingSLE.LocalSets (tsupport_lapTest_subset)

/-- The push by the inverse map is the inverse push. -/
theorem push_inv {U V : Window} {f g : ℂ → ℂ} (hf : IsConformalBijection f (U : Set ℂ) (V : Set ℂ)) (hg : IsConformalBijection g (V : Set ℂ) (U : Set ℂ))
    (hgf : ∀ z ∈ (U : Set ℂ), g (f z) = z) (φ : Test U) : confPushTest hg (confPushTest hf φ) = φ := by
  have p1 := N21_2Fin.isPush_confPushTest hf φ
  have p2 := N21_2Fin.isPush_confPushTest hg (confPushTest hf φ)
  ext z
  by_cases hz : z ∈ (U : Set ℂ)
  · have hy := hf.2.mapsTo hz
    have a1 := p1.val z hz
    have a2 := p2.val (f z) hy
    rw [hgf z hz] at a2
    have d1 : HasDerivAt f (deriv f z) z := (hf.1.differentiableAt (U.isOpen.mem_nhds hz)).hasDerivAt
    have d2 : HasDerivAt g (deriv g (f z)) (f z) := (hg.1.differentiableAt (V.isOpen.mem_nhds hy)).hasDerivAt
    have d4 : HasDerivAt (g ∘ f) 1 z := (hasDerivAt_id z).congr_of_eventuallyEq (by
      filter_upwards [U.isOpen.mem_nhds hz] with w hw using hgf w hw)
    have d5 : ‖deriv g (f z)‖ * ‖deriv f z‖ = 1 := by rw [← norm_mul, (d2.comp z d1).unique d4, norm_one]
    rw [← a1, ← a2, mul_assoc, ← mul_pow, d5, one_pow, mul_one]
  · rw [φ.zero_on_compl hz, (confPushTest hg (confPushTest hf φ)).zero_on_compl hz]

variable {γ : ℂ → ℂ} {V : Window}

theorem push_supp (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ)) (φ : HTest) :
    tsupport (confPushTest hγ φ : ℂ → ℝ) ⊆ γ '' tsupport (φ : ℂ → ℝ) := by
  obtain ⟨ψ, h1, h2⟩ := N21_2Fin.exists_push hγ.1 hγ.2.injOn hγ.2.mapsTo φ
  rwa [N21_2Fin.IsPush.unique hγ.1 hγ.2.injOn h1 (N21_2Fin.isPush_confPushTest hγ φ)] at h2

/-- **The countable family is dense, with control of the supports.** -/
theorem seq_in (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ)) {D : Window} (hDV : D ≤ V) {φ : HTest}
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ {w | w ∈ H ∧ γ w ∈ points D}) :
    ∃ (i : ℕ → ℕ) (ψ : ℕ → HTest), Tendsto ψ atTop (𝓝 φ) ∧ ∀ n, psh hγ (ψ n) = fam (i n) ∧ tsupport (fam (i n) : ℂ → ℝ) ⊆ points D := by
  have hK : IsCompact (tsupport (confPushTest hγ φ : ℂ → ℝ)) := (confPushTest hγ φ).hasCompactSupport.isCompact
  obtain ⟨t, h1, h2⟩ := exists_cover hK D.isOpen ((push_supp hγ φ).trans (by rintro _ ⟨w, hw, rfl⟩; exact (hφ hw).2))
  have hbV : bW t ≤ V := le_trans h2 hDV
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
  have hback := push_inv hinv hγ fun y hy => Function.invFunOn_eq (hγ.2.surjOn hy)
  have hback' := push_inv hγ hinv (fun z hz => hγ.2.injOn.leftInvOn_invFunOn hz) φ
  choose i hi using fun n => exists_fam (t, j n)
  refine ⟨i, fun n => confPushTest hinv (N2_3R.incl (bW t) V (distGen (bW t) (j n))), ?_, fun n => ⟨?_, ?_⟩⟩
  · have h4 := (((confPushTest hinv).continuous.comp (N2_3R.incl (bW t) V).continuous).tendsto φ').comp hj
    have e : N2_3R.incl (bW t) V φ' = confPushTest hγ φ := by ext z; rw [incl_apply hbV]; rfl
    have e' : (⇑(confPushTest hinv) ∘ ⇑(N2_3R.incl (bW t) V)) φ' = φ := by rw [Function.comp_apply, e, hback']
    rw [e'] at h4
    exact h4
  · ext z
    rw [psh, hback, incl_apply le_top, incl_apply hbV, hi n, N4_7Inv.gen_apply]
  · rw [hi n]; exact (N4_7Inv.tsupport_gen _).trans h2

theorem psh_add (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ)) (φ ψ : HTest) : psh hγ (φ + ψ) = psh hγ φ + psh hγ ψ := by
  simp only [psh, map_add]

variable {K : Measure PlaneField} [IsProbabilityMeasure K]

/-- **The identity for all pushed tests.** -/
theorem dns (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ)) {D : Window} (hD : ZBAdmissible D) (hDV : D ≤ V) {M : PlaneField}
    (h : ∀ i j, tsupport (fam i : ℂ → ℝ) ⊆ points D → ∫ T, Df D M T (fam i) (fam j) ∂K = 0) {χ ψ : HTest}
    (hχ : tsupport (χ : ℂ → ℝ) ⊆ {w | w ∈ H ∧ γ w ∈ points D}) : ∫ T, Df D M T (psh hγ χ) (psh hγ ψ) ∂K = 0 := by
  obtain ⟨i, χ', a1, a2⟩ := seq_in hγ hDV hχ
  obtain ⟨j, ψ', b1, b2⟩ := exists_seq hγ ψ
  have hB : IsOpen {w | w ∈ H ∧ γ w ∈ points D} := hγ.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H D.isOpen
  have hBH : {w | w ∈ H ∧ γ w ∈ points D} ⊆ H := fun w hw => hw.1
  have hcl : ∀ p ∈ points D, p ∈ closure (points V) → p ∈ points V := fun p hp _ => hDV hp
  have hcont : ∀ (T : PlaneField) {ρ : HTest} {ρ' : ℕ → HTest}, Tendsto ρ' atTop (𝓝 ρ) →
      Tendsto (fun n => T (psh hγ (ρ' n))) atTop (𝓝 (T (psh hγ ρ))) := fun T ρ ρ' hρ => by
    have h5 : Continuous fun χ : HTest => T (psh hγ χ) :=
      T.continuous.comp ((N2_3R.incl V ⊤).continuous.comp (confPushTest hγ).continuous)
    exact (h5.tendsto ρ).comp hρ
  have hq : ∀ {ρ : HTest} {ρ' : ℕ → HTest}, Tendsto ρ' atTop (𝓝 ρ) →
      Tendsto (fun n => ev (qf D (psh hγ (ρ' n)))) atTop (𝓝 (ev (qf D (psh hγ ρ)))) := fun {ρ ρ'} hρ => by
    refine (continuous_ev.tendsto _).comp ?_
    have h5 := (N42_1Fin.cov_tendsto hB hBH (N42_1Fin.tendsto_cov_gen hρ hB hBH) ρ).1
    unfold qf
    simp_rw [psh_cov hγ hD hcl]
    exact h5
  have hs := a1.add b1
  have h8 : Tendsto (fun n => ∫ T, Df D M T (psh hγ (χ' n)) (psh hγ (ψ' n)) ∂K) atTop (𝓝 (∫ T, Df D M T (psh hγ χ) (psh hγ ψ) ∂K)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ)) (fun k => ?_) (integrable_const _)
      (fun k => ae_of_all _ fun T => ?_) (ae_of_all _ fun T => ?_)
    · exact (((meas_cis_apply _).const_mul _).sub ((meas_cis_apply _).const_mul _)).aestronglyMeasurable
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_cis, norm_cis, norm_cis]
      linarith [norm_ev (qf D (psh hγ (ψ' k))), norm_ev (qf D (psh hγ (χ' k) + psh hγ (ψ' k)))]
    · unfold Df
      simp_rw [← psh_add]
      exact ((hq b1).mul ((continuous_cis.tendsto _).comp (hcont T hs))).sub
        ((((continuous_cis.tendsto _).comp (hcont M a1)).mul (hq hs)).mul ((continuous_cis.tendsto _).comp (hcont T b1)))
  refine tendsto_nhds_unique h8 (tendsto_const_nhds.congr fun n => ?_)
  rw [(a2 n).1, b2 n]
  exact (h _ _ (a2 n).2).symm

variable {n : ℕ} {v : Fin n → HTest} {m : ℂ → ℝ}

/-- The variance of the test with changed coefficients. -/
theorem gc_psi {E : Set ℂ} (hE : IsOpen E) (hEH : E ⊆ H) (hv : OrthonormalTests v) (hs : ∀ i, tsupport (v i : ℂ → ℝ) ⊆ E) (u : Fin n → ℝ) (φ : HTest) :
    greenCov E (psiT v u φ) (psiT v u φ) = ∑ i, u i ^ 2 + greenCov E (psiT v 0 φ) (psiT v 0 φ) := by
  let g := fun i : Fin n => covL hE hEH (dirTest (v i))
  let y := covL hE hEH φ
  have hβ : ∀ i, regular hWin (v i) φ = ⟪g i, y⟫ := fun i => by
    show _ = ⟪covL hE hEH (dirTest (v i)), covL hE hEH φ⟫
    rw [covL_apply, covL_apply, inner_covVec_dirTest_left hE hEH (hs i), regular_test]
  have hgg : ∀ i j, ⟪g i, g j⟫ = if i = j then 1 else 0 := fun i j => by
    show ⟪covL hE hEH (dirTest (v i)), covL hE hEH (dirTest (v j))⟫ = _
    rw [covL_apply, covL_apply, inner_covVec_dirTest hE hEH (hs i) (hs j)]
    exact hv i j
  have hcov : ∀ u' : Fin n → ℝ, greenCov E (psiT v u' φ) (psiT v u' φ) = ‖∑ i, (u' i - ⟪g i, y⟫) • g i + y‖ ^ 2 := fun u' => by
    rw [greenCov_eq_inner hE hEH, real_inner_self_eq_norm_sq]
    simp only [psiT, hβ, map_add, map_sum, map_smul, g, y]
  rw [hcov u, hcov 0, norm_sq_shift hgg y u]
  rfl

theorem dir_supp (w : HTest) : tsupport (dirTest w : ℂ → ℝ) ⊆ tsupport (w : ℂ → ℝ) := by
  rw [dirTest_eq_lapTest w le_rfl w.tsupport_subset]
  exact tsupport_lapTest_subset le_rfl _

theorem sum_supp (w : Fin n → HTest) {E : Set ℂ} (h : ∀ i, tsupport (w i : ℂ → ℝ) ⊆ E) (u : Fin n → ℝ) (J : Finset (Fin n)) :
    tsupport ((∑ i ∈ J, u i • w i : HTest) : ℂ → ℝ) ⊆ E := by
  induction J using Finset.induction_on with
  | empty => rw [Finset.sum_empty, show ((0 : HTest) : ℂ → ℝ) = 0 from rfl, tsupport_zero]; exact empty_subset _
  | insert i J hi ih =>
    rw [Finset.sum_insert hi]
    refine (tsupport_add (f := ((u i • w i : HTest) : ℂ → ℝ)) (g := ((∑ i ∈ J, u i • w i : HTest) : ℂ → ℝ))).trans (union_subset ?_ ih)
    exact (tsupport_smul_subset_right (fun _ => u i) (w i : ℂ → ℝ)).trans (h i)

/-- **The identity for orthonormal tests of the half-plane.** -/
theorem fib_core (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ)) {D : Window} (hD : ZBAdmissible D) (hDV : D ≤ V) {M : PlaneField}
    (h : ∀ i j, tsupport (fam i : ℂ → ℝ) ⊆ points D → ∫ T, Df D M T (fam i) (fam j) ∂K = 0) {β : ℂ → ℝ} (hβ : ContinuousOn β H)
    (hM : IsHarmonicDistOn (pullAdd hWin γ β M) {w | w ∈ H ∧ γ w ∈ points D}) (hmh : IsHarmonicDistOn (regular hWin m) H)
    (hv : OrthonormalTests v) (hs : ∀ i, tsupport (v i : ℂ → ℝ) ⊆ {w | w ∈ H ∧ γ w ∈ points D}) (u : Fin n → ℝ) (φ : HTest) :
    ∫ T, Qf m v u (pullAdd hWin γ β T) * cis (pullAdd hWin γ β T (psiT v 0 φ)) ∂K = 0 := by
  have hB : IsOpen {w | w ∈ H ∧ γ w ∈ points D} := hγ.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H D.isOpen
  have hBH : {w | w ∈ H ∧ γ w ∈ points D} ⊆ H := fun w hw => hw.1
  have hcl : ∀ p ∈ points D, p ∈ closure (points V) → p ∈ points V := fun p hp _ => hDV hp
  let χ : HTest := ∑ i, u i • dirTest (v i)
  let ψ : HTest := psiT v 0 φ
  have hsum : χ + ψ = psiT v u φ := by
    show ∑ i, u i • dirTest (v i) + (∑ i, _ + φ) = _
    rw [← add_assoc, ← Finset.sum_add_distrib]
    refine congrArg (· + φ) (Finset.sum_congr rfl fun i _ => ?_)
    rw [← add_smul]
    congr 1
    show u i + ((0 : ℝ) - _) = _
    ring
  have h1 := dns hγ hD hDV h (χ := χ) (ψ := ψ) (sum_supp _ (fun i => (dir_supp _).trans (hs i)) u _)
  have hMχ : pullAdd hWin γ β M χ = 0 := by
    show pullAdd hWin γ β M (∑ i, u i • dirTest (v i)) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, dirTest_eq_zero_of_harmonic hB hBH hM (hs i), smul_zero]
  have hψ0 : 0 ≤ qf D (psh hγ ψ) := gc_nonneg hD _
  have hvar : ev (qf D (psh hγ χ + psh hγ ψ)) = ev (∑ i, u i ^ 2) * ev (qf D (psh hγ ψ)) := by
    rw [← ev_add (Finset.sum_nonneg fun i _ => sq_nonneg _) hψ0, ← psh_add, hsum]
    unfold qf
    rw [psh_cov hγ hD hcl, psh_cov hγ hD hcl, gc_psi hB hBH hv hs u φ]
  let I : HTest → ℝ := fun ρ => ∫ z, β z * ρ z
  have hX : ∀ (T : PlaneField) (ρ : HTest), T (psh hγ ρ) = pullAdd hWin γ β T ρ - I ρ := fun T ρ => by
    rw [pull_apply hγ hβ T ρ]; exact (add_sub_cancel_right _ _).symm
  have e : ∀ T : PlaneField, Df D M T (psh hγ χ) (psh hγ ψ) =
      ev (qf D (psh hγ ψ)) * cis (-(I χ) - I ψ) * (Qf m v u (pullAdd hWin γ β T) * cis (pullAdd hWin γ β T ψ)) := fun T => by
    have h2 : ∑ i, u i * coefficients v m (pullAdd hWin γ β T) i = pullAdd hWin γ β T χ := by
      show _ = pullAdd hWin γ β T (∑ i, u i • dirTest (v i))
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [coefficients_eq v m hmh, map_smul, smul_eq_mul]
    unfold Df Qf
    rw [hvar, h2, map_add T, hX, hX, hX, hMχ, show (0 : ℝ) - I χ = -(I χ) by ring,
      show pullAdd hWin γ β T χ - I χ + (pullAdd hWin γ β T ψ - I ψ) = pullAdd hWin γ β T χ + pullAdd hWin γ β T ψ + (-(I χ) - I ψ) by ring,
      show pullAdd hWin γ β T ψ - I ψ = pullAdd hWin γ β T ψ + -(I ψ) by ring, show -(I χ) - I ψ = -(I χ) + -(I ψ) by ring]
    simp only [cis_add]
    ring
  simp only [e] at h1
  rw [integral_const_mul] at h1
  refine (mul_eq_zero.1 h1).resolve_left (mul_ne_zero ?_ fun h0 => ?_)
  · unfold ev; exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  · have := norm_cis (-(I χ) - I ψ)
    rw [h0, norm_zero] at this
    exact zero_ne_one this

end IGBlueprint.Lib.N48_2Fin.Prj
