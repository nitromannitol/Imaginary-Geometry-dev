import IGBlueprint.Lib.N30_4FinEne
import IGBlueprint.Lib.PrintedP7

/-!
# P7: the boundary values of complete lines at the boundary of the window

`PrintedIV.complete_lines_outer`: the mean of `PrintedIV.complete_lines` also has the boundary values of a proper
window, away from the closure of the observed set.

`outer_of_marked`: in a proper window, every cutoff `χ` supported away from the observed set, possibly up to
the boundary of the window, puts `χ (M - m)` in the Dirichlet space of the complement. This uses only that `M` is the marked mean.

On the event that a neighbourhood `U ∩ B` is unobserved, the pairings of `M - m` see only the part of a test that is
orthogonal to the energy space of `U ∩ B`, and a cutoff supported in `B` is Hilbert-Schmidt on that orthogonal part.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace InnerProductSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.PrintedP7Outer

open IGBlueprint IGBlueprint.Lib.N26_1Fin QuantumZipper QuantumZipper.K3 LQGMetric
  LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.Sobolev
open N30_2MultiplierRiesz N30_2CompletedMultiplier N30_2CountableCutoffs N30_2BoundaryHilbertSchmidt
  N30_2EnergyTesting N30_4FinEne N30_2AmbientCov

variable {U : Window}

/-- The energy space of the window. -/
abbrev Energy (U : Window) := gradClosure (U : Set ℂ) (zeroSpace (U : Set ℂ))

local instance (U : Window) (B : Set ℂ) : CompleteSpace (supportedEnergy U B) := by
  unfold supportedEnergy
  exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The test `θ (-Δg/2π)`, linear in `g`. -/
def cutLap (θ : ℂ → ℝ) (hθ : Sm θ) : zsSub (U : Set ℂ) →ₗ[ℝ] Test U where
  toFun g := cutoffTest θ hθ (cmTestOn g)
  map_add' f g := test_ext fun z => by
    have h : ∀ e : zsSub (U : Set ℂ), ContDiffAt ℝ 2 e.1 z := fun e => (e.2.1.of_le (by norm_cast)).contDiffAt
    change θ z * cmTest (zsTest (f + g).2) z = θ z * cmTest (zsTest f.2) z + θ z * cmTest (zsTest g.2) z
    simp only [cmTest_apply]
    change θ z * (-(2 * π)⁻¹ * Laplacian.laplacian (f.1 + g.1) z) =
      θ z * (-(2 * π)⁻¹ * Laplacian.laplacian f.1 z) + θ z * (-(2 * π)⁻¹ * Laplacian.laplacian g.1 z)
    rw [(h f).laplacian_add (h g)]
    ring
  map_smul' a g := test_ext fun z => by
    have h : ContDiffAt ℝ 2 g.1 z := (g.2.1.of_le (by norm_cast)).contDiffAt
    change θ z * cmTest (zsTest (a • g).2) z = a * (θ z * cmTest (zsTest g.2) z)
    simp only [cmTest_apply]
    change θ z * (-(2 * π)⁻¹ * Laplacian.laplacian (a • g.1) z) = a * (θ z * (-(2 * π)⁻¹ * Laplacian.laplacian g.1 z))
    rw [InnerProductSpace.laplacian_smul a h, smul_eq_mul]
    ring

/-- An orthonormal basis of the energy space made of gradients of tests. -/
theorem exists_test_basis (U : Window) :
    ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℝ (Energy U)) (g : ι → zsSub (U : Set ℂ)),
      ∀ k, gradLin U (g k) = b k := by
  have : SeparableSpace (Energy U) := by infer_instance
  set R := LinearMap.range (gradLin U)
  have hR : Dense (R : Set (Energy U)) := denseRange_gradLin U
  obtain ⟨t, htR, htc, htd⟩ := (IsSeparable.of_separableSpace (R : Set (Energy U))).exists_countable_dense_subset
  have hne : t.Nonempty := closure_nonempty_iff.1 ⟨0, htd R.zero_mem⟩
  obtain ⟨s, hs⟩ := htc.exists_eq_range hne
  set e := gramSchmidtNormed ℝ s with he
  set ι := {n : ℕ | e n ≠ 0}
  have horth : Orthonormal ℝ fun k : ι => e k := gramSchmidtNormed_orthonormal' s
  have hsR : Submodule.span ℝ (range s) ≤ R := Submodule.span_le.2 (hs ▸ htR)
  have hspan : Submodule.span ℝ (range fun k : ι => e k) = Submodule.span ℝ (range s) := by
    rw [← span_gramSchmidt ℝ s, ← span_gramSchmidtNormed_range s, ← he]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩
    · rintro _ ⟨n, rfl⟩
      by_cases h : e n = 0
      · rw [h]; exact zero_mem _
      · exact Submodule.subset_span ⟨⟨n, h⟩, rfl⟩
  have hdense : ⊤ ≤ (Submodule.span ℝ (range fun k : ι => e k)).topologicalClosure := fun x _ => by
    rw [hspan, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine closure_minimal (htd.trans (closure_mono ?_)) isClosed_closure (hR x)
    exact fun y hy => Submodule.subset_span (hs ▸ hy)
  have hmem : ∀ k : ι, e k ∈ R := fun k => hsR (hspan ▸ Submodule.subset_span ⟨k, rfl⟩)
  choose g hg using hmem
  refine ⟨ι, inferInstance, HilbertBasis.mk horth hdense, g, fun k => ?_⟩
  rw [hg k, HilbertBasis.coe_mk]

/-- A uniform bound on orthonormal families of `K` bounds the adjoint on any orthonormal family, after projection. -/
theorem sum_starProjection_adjoint_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (A : E →L[ℝ] E) {C : ℝ}
    (hC : ∀ (m : ℕ) (v : Fin m → K), Orthonormal ℝ v → ∑ i, ‖(A.comp K.subtypeL) (v i)‖ ^ 2 ≤ C)
    {ι : Type*} {b : ι → E} (hb : Orthonormal ℝ b) (s : Finset ι) :
    ∑ k ∈ s, ‖K.starProjection (A.adjoint (b k))‖ ^ 2 ≤ C := by
  set w : ι → K := fun k => K.orthogonalProjectionOnto (A.adjoint (b k)) with hw
  set W := Submodule.span ℝ (w '' (s : Set ι))
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (s.finite_toSet.image w)
  set o := stdOrthonormalBasis ℝ W
  have ho : Orthonormal ℝ fun j => (o j : K) := o.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  have h1 : ∀ k ∈ s, ‖w k‖ ^ 2 = ∑ j, ‖⟪b k, A ((o j : K) : E)⟫‖ ^ 2 := fun k hk => by
    have h2 := o.sum_sq_norm_inner_right ⟨w k, Submodule.subset_span ⟨k, hk, rfl⟩⟩
    rw [← Submodule.norm_coe (⟨w k, Submodule.subset_span ⟨k, hk, rfl⟩⟩ : W)] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Submodule.coe_inner]
    change ‖⟪((o j : K) : E), K.starProjection (A.adjoint (b k))⟫‖ ^ 2 = _
    rw [← K.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (o j : K).2,
      ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  change ∑ k ∈ s, ‖w k‖ ^ 2 ≤ C
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact (Finset.sum_le_sum fun j _ => hb.sum_inner_products_le _).trans (hC _ _ ho)

/-- A cutoff supported in `B` is Hilbert-Schmidt away from the energy of `U ∩ B`. -/
theorem sum_proj_le {B : Window} (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) {θ : ℂ → ℝ} (hθ : Sm θ)
    (hs : tsupport θ ⊆ B) (hc : HasCompactSupport (fderiv ℝ θ)) {P : ℝ} (hP : 0 ≤ P) (hv : ∀ z, |θ z| ≤ P)
    {ι : Type} {b : ι → Energy U} (hb : Orthonormal ℝ b) :
    ∃ C : ℝ, ∀ s : Finset ι,
      ∑ k ∈ s, ‖(supportedEnergy U (B : Set ℂ))ᗮ.starProjection ((mulGrad U θ hθ).adjoint (b k))‖ ^ 2 ≤ C := by
  obtain ⟨C, -, hC⟩ := cutoff_hilbertSchmidt hne hU hθ hs hc hP hv
  exact ⟨C, sum_starProjection_adjoint_le _ _ hC hb⟩

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h M : Ω → Fld U} {E : Set Ω} {C : Ω → Window} {m : ℂ → ℝ}

/-- Where the tests of `D` are not seen, the second moment only sees what is orthogonal to them. -/
theorem moment_away (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (hm : LocallyIntegrableOn m (points U))
    (hh : HasLawOn P h (gffLaw U m)) (hG : G ≤ mΩ) (hC : ∀ x, C x ≤ U)
    (hM : GreenGiven (P.restrict E) G h M fun x => points (C x)) {B : Set ℂ} {D : Set (zsSub (U : Set ℂ))}
    (hD : D.Countable) (hdense : (supportedEnergy U B : Set (Energy U)) ⊆ closure (gradLin U '' D))
    (φ : Test U) :
    ∫⁻ x in {x | ∀ g ∈ D, (M x - regular U m) (cmTestOn g) = 0},
        ENNReal.ofReal ((M x - regular U m) φ ^ 2) ∂P.restrict E ≤
      ENNReal.ofReal (4 * ‖(supportedEnergy U B)ᗮ.starProjection (testVector φ)‖ ^ 2) := by
  set S := {x | ∀ g ∈ D, (M x - regular U m) (cmTestOn g) = 0} with hS
  have hSm : NullMeasurableSet S (P.restrict E) := by
    have e : S = ⋂ g ∈ D, (fun x => (M x - regular U m) (cmTestOn g)) ⁻¹' {0} := by
      ext x; simp [hS]
    rw [e]
    refine NullMeasurableSet.biInter hD fun g _ => ?_
    exact ((N26_3Fin.apply_aemeasurable hM.1 _).sub_const (regular U m (cmTestOn g))).nullMeasurable
      (measurableSet_singleton 0)
  set K := supportedEnergy U B with hK
  obtain ⟨y, hy, hylim⟩ := mem_closure_iff_seq_limit.1 (hdense (K.starProjection_apply_mem (testVector φ)))
  choose g hgD hg using hy
  have hle : ∀ n, ∫⁻ x in S, ENNReal.ofReal ((M x - regular U m) φ ^ 2) ∂P.restrict E ≤
      ENNReal.ofReal (4 * ‖testVector φ - y n‖ ^ 2) := fun n => by
    have h1 : ∫⁻ x in S, ENNReal.ofReal ((M x - regular U m) φ ^ 2) ∂P.restrict E =
        ∫⁻ x in S, ENNReal.ofReal ((M x - regular U m) (φ - cmTestOn (g n)) ^ 2) ∂P.restrict E := by
      refine lintegral_congr_ae ((ae_restrict_mem₀ hSm).mono fun x hx => ?_)
      simp only [map_sub]
      rw [hx (g n) (hgD n), sub_zero]
    rw [h1]
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans
      ((second_moment_mean hU hm hh hG hC hM _).trans (le_of_eq ?_))
    rw [← tv_sq hU, tv_sub hne hU, tv_lap hU, hg n]
  have e : K.starProjection (testVector φ) = testVector φ - Kᗮ.starProjection (testVector φ) := by
    rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel]
  have hlim : Tendsto (fun n => ENNReal.ofReal (4 * ‖testVector φ - y n‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (4 * ‖Kᗮ.starProjection (testVector φ)‖ ^ 2))) := by
    refine ENNReal.tendsto_ofReal (((hylim.const_sub (testVector φ)).norm.pow 2).const_mul 4 |>.trans (le_of_eq ?_))
    rw [e, sub_sub_cancel]
  exact ge_of_tendsto' hlim hle

set_option maxHeartbeats 1000000 in
/-- **One cutoff.** Where `U ∩ B` is unobserved, the cut of `M - m` is an element of the energy space. -/
theorem ae_cut_rep (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (hm : Harmonic (points U) m)
    (hh : HasLawOn P h (gffLaw U m)) (hG : G ≤ mΩ) (hC : ∀ x, C x ≤ U)
    (hM : GreenGiven (P.restrict E) G h M fun x => points (C x)) {B : Window} {θ : ℂ → ℝ} (hθ : Sm θ)
    (hs : tsupport θ ⊆ B) (hc : HasCompactSupport (fderiv ℝ θ)) {Q : ℝ} (hQ : 0 ≤ Q) (hv : ∀ z, |θ z| ≤ Q) :
    ∀ᵐ x ∂P.restrict E, HarmonicDist (M x) (points (C x)) → (U : Set ℂ) ∩ B ⊆ points (C x) →
      ∃ v : Energy U, ∀ j, (M x - regular U m) (cutoffTest θ hθ (distGen U j)) =
        ⟪testVector (distGen U j), v⟫ := by
  have hmi : LocallyIntegrableOn m (points U) :=
    (N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet
  -- a countable set of tests of `U ∩ B`, dense in its energy space
  set Z := (zsSub ((U : Set ℂ) ∩ B)).comap (zsSub (U : Set ℂ)).subtype with hZ
  have : SeparableSpace (Energy U) := by infer_instance
  obtain ⟨t, htZ, htc, htd⟩ := (IsSeparable.of_separableSpace
    (gradLin U '' (Z : Set (zsSub (U : Set ℂ))))).exists_countable_dense_subset
  have htZ' : ∀ y ∈ t, ∃ g ∈ Z, gradLin U g = y := fun y hy => htZ hy
  choose! pre hpreZ hpre using htZ'
  set D := pre '' t with hDdef
  have hD : D.Countable := htc.image _
  have himg : gradLin U '' D = t := by
    rw [hDdef, image_image]
    exact (image_congr fun y hy => hpre y hy).trans (image_id _)
  have hdense : (supportedEnergy U (B : Set ℂ) : Set (Energy U)) ⊆ closure (gradLin U '' D) := by
    rw [himg, show (supportedEnergy U (B : Set ℂ) : Set (Energy U)) =
      closure (gradLin U '' (Z : Set (zsSub (U : Set ℂ)))) by
        rw [supportedEnergy, Submodule.topologicalClosure_coe, Submodule.map_coe]]
    exact closure_minimal htd isClosed_closure
  set S := {x | ∀ g ∈ D, (M x - regular U m) (cmTestOn g) = 0} with hS
  -- the coefficients along a basis of tests are square summable
  obtain ⟨ι, _, b, g, hg⟩ := exists_test_basis U
  set c : ι → Ω → ℝ := fun k x => (M x - regular U m) (cutLap θ hθ (g k)) with hcdef
  have hcm : ∀ φ : Test U, AEMeasurable (fun x => (M x - regular U m) φ) (P.restrict E) := fun φ =>
    (N26_3Fin.apply_aemeasurable hM.1 φ).sub_const (regular U m φ)
  obtain ⟨A, hA⟩ := sum_proj_le hne hU hθ hs hc hQ hv b.orthonormal
  have hsum : ∀ᵐ x ∂P.restrict E, x ∈ S → Summable fun k => c k x ^ 2 := by
    refine ae_imp_of_ae_restrict ?_
    have hmeas : ∀ k, AEMeasurable (fun x => ENNReal.ofReal (c k x ^ 2)) ((P.restrict E).restrict S) := fun k =>
      (((hcm _).pow_const 2).ennreal_ofReal).restrict
    have hfin : ∫⁻ x in S, ∑' k, ENNReal.ofReal (c k x ^ 2) ∂P.restrict E ≤ ENNReal.ofReal (4 * A) := by
      rw [lintegral_tsum hmeas]
      refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
      have h1 : ∀ k, ∫⁻ x in S, ENNReal.ofReal (c k x ^ 2) ∂P.restrict E ≤ ENNReal.ofReal
          (4 * ‖(supportedEnergy U (B : Set ℂ))ᗮ.starProjection ((mulGrad U θ hθ).adjoint (b k))‖ ^ 2) := fun k => by
        refine (moment_away hne hU hmi hh hG hC hM hD hdense _).trans (le_of_eq ?_)
        rw [← hg k, ← tv_lap hU, adjoint_mulGrad_test hne hU hθ hc hQ hv]
        rfl
      refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity, ← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hA s) (by norm_num))
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) (hfin.trans_lt ENNReal.ofReal_lt_top).ne]
      with x hx
    exact (ENNReal.summable_toReal hx.ne).congr fun k => ENNReal.toReal_ofReal (sq_nonneg _)
  -- approximations of the generating tests by tests of the basis
  set W := Submodule.span ℝ (range g) with hW
  have hWb : W.map (gradLin U) = Submodule.span ℝ (range b) := by
    rw [hW, Submodule.map_span, ← range_comp]
    exact congrArg _ (congrArg range (funext hg))
  have happ : ∀ (j : ℕ × ℕ) (n : ℕ), ∃ f ∈ W,
      ‖testVector (distGen U j) - gradLin U f‖ ≤ (1 / 2 : ℝ) ^ n := fun j n => by
    have h1 : testVector (distGen U j) ∈ closure (Submodule.span ℝ (range b) : Set (Energy U)) := by
      rw [← Submodule.topologicalClosure_coe, b.dense_span]; trivial
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 h1 ((1 / 2 : ℝ) ^ n) (by positivity)
    rw [← hWb] at hy
    obtain ⟨f, hf, rfl⟩ := hy
    exact ⟨f, hf, (dist_eq_norm (testVector (distGen U j)) _ ▸ hd).le⟩
  choose f hfW hf using happ
  have hlim : ∀ᵐ x ∂P.restrict E, ∀ j, Tendsto (fun n => (M x - regular U m)
      (cutoffTest θ hθ (distGen U j - cmTestOn (f j n)))) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun j => ?_
    obtain ⟨F, hF0, hF⟩ := tv_cut (U := U) hne hU hθ hc hQ hv
    refine ae_tendsto_mean hU hmi hh hG hC hM (D := F) fun n => (hF _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hF0
    rw [tv_sub hne hU, tv_lap hU]
    exact hf j n
  filter_upwards [hsum, hlim] with x h1 h2 hharm hsub
  have hxS : x ∈ S := by
    intro e he
    obtain ⟨y, hy, rfl⟩ := he
    have heZ : (pre y).1 ∈ zeroSpace ((U : Set ℂ) ∩ B) := hpreZ y hy
    obtain ⟨k, hk, hkM⟩ := hharm
    have hsupp : tsupport (cmTestOn (pre y) : ℂ → ℝ) ⊆ points (C x) :=
      (tsupport_cmTest_subset (pre y).2).trans (heZ.2.2.trans hsub)
    have i1 : Integrable fun z => k z * cmTestOn (pre y) z := N30_2EnergyLocalRep.integrable_mul_test (U := C x)
      (fun z hz => (hk z hz).1.continuousAt.continuousWithinAt)
      ⟨cmTestOn (pre y), (cmTestOn (pre y)).contDiff, (cmTestOn (pre y)).hasCompactSupport, hsupp⟩
    have i2 : Integrable fun z => m z * cmTestOn (pre y) z := N30_2EnergyLocalRep.integrable_mul_test (U := U)
      (fun z hz => (hm z hz).1.continuousAt.continuousWithinAt) (cmTestOn (pre y))
    have hu : Harmonic (points (C x)) fun z => k z - m z := fun z hz => (hk z hz).sub (hm z (hC x hz))
    change M x (cmTestOn (pre y)) - regular U m (cmTestOn (pre y)) = 0
    rw [hkM _ hsupp, N25_2.regular_apply hmi, ← integral_sub i1 i2]
    simp only [← sub_mul]
    exact HarmLoc.integral_mul_cmTest_of_harmonic (C x).isOpen hu (zsTest (pre y).2) (heZ.2.2.trans hsub)
  have hcoef : Memℓp (fun k => c k x) 2 := by
    refine memℓp_gen ?_
    simpa [Real.norm_eq_abs, sq_abs] using h1 hxS
  set v : Energy U := b.repr.symm ⟨fun k => c k x, hcoef⟩ with hvdef
  have hvk : ∀ k, ⟪v, b k⟫ = c k x := fun k => by
    rw [real_inner_comm, ← b.repr_apply_apply, hvdef, LinearIsometryEquiv.apply_symm_apply]
  have hL : EqOn ((M x - regular U m).toLinearMap ∘ₗ cutLap θ hθ)
      ((innerₛₗ ℝ v) ∘ₗ gradLin U) W := by
    refine LinearMap.eqOn_span ?_
    rintro _ ⟨k, rfl⟩
    change c k x = ⟪v, gradLin U (g k)⟫
    rw [hg k, hvk k]
  refine ⟨v, fun j => ?_⟩
  have h3 : ∀ n, (M x - regular U m) (cutoffTest θ hθ (distGen U j - cmTestOn (f j n))) =
      (M x - regular U m) (cutoffTest θ hθ (distGen U j)) - ⟪v, gradLin U (f j n)⟫ := fun n => by
    have e : cutoffTest θ hθ (distGen U j - cmTestOn (f j n)) =
        cutoffTest θ hθ (distGen U j) - cutLap θ hθ (f j n) := test_ext fun z => mul_sub (θ z) _ _
    rw [e, map_sub]
    exact congrArg _ (hL (hfW j n))
  have h4 : Tendsto (fun n => gradLin U (f j n)) atTop (𝓝 (testVector (distGen U j))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (norm_sub_rev _ _).trans_le (hf j n)) ?_
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h5 := (tendsto_const_nhds (x := (M x - regular U m) (cutoffTest θ hθ (distGen U j)))).sub
    (Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v)) h4)
  have h6 := tendsto_nhds_unique ((h2 j).congr h3) h5
  rw [real_inner_comm]
  linarith

/-- Cutting by a function that lives in `A` is bounded from the Dirichlet norm of `A`. -/
theorem norm_tv_cut_le {A : Window} (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (hAU : A ≤ U) {β : ℂ → ℝ}
    (hβ : Sm β) (hc : HasCompactSupport (fderiv ℝ β)) (hβA : tsupport β ∩ points U ⊆ points A) {Q : ℝ} (hQ : 0 ≤ Q)
    (hv : ∀ z, |β z| ≤ Q) (φ : Test U) :
    ‖testVector (cutoffTest β hβ φ)‖ ≤ ‖mulGrad U β hβ‖ * ‖ambientRiesz A φ‖ := by
  set c := ‖mulGrad U β hβ‖ with hcdef
  set w := testVector (cutoffTest β hβ φ) with hwdef
  have key : ∀ y : Energy U, ⟪w, y⟫ ≤ c * ‖ambientRiesz A φ‖ * ‖y‖ := fun y => by
    refine (denseRange_gradLin U).induction_on y ?_ fun f => ?_
    · exact isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)
    have hfA : (testMul U β hβ f).1 ∈ zeroSpace (A : Set ℂ) :=
      ⟨(testMul U β hβ f).2.1, (testMul U β hβ f).2.2.1, fun z hz =>
        hβA ⟨tsupport_mul_subset_left hz, f.2.2.2 (tsupport_mul_subset_right hz)⟩⟩
    have e1 : ⟪w, gradLin U f⟫ = ⟪ambientRiesz A φ, gradFeat (A : Set ℂ) (testMul U β hβ f).1⟫ := by
      rw [hwdef, tv_inner hne hU, inner_aR hU hAU φ hfA]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show f.1 z * (β z * φ z) = β z * f.1 z * φ z
      ring
    have e2 : ‖gradFeat (A : Set ℂ) (testMul U β hβ f).1‖ ≤ c * ‖gradLin U f‖ := by
      have e3 : ‖gradFeat (A : Set ℂ) (testMul U β hβ f).1‖ = ‖mulGrad U β hβ (gradLin U f)‖ := by
        rw [actual_mulGrad_test hne hU hβ hc hQ hv]
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [← energy_eq_norm hfA, N30_2LocalEnergySpace.norm_gradLin_sq]
        exact (N30_2Around.energy_of_tsupport hfA.2.2).trans
          (N30_2Around.energy_of_tsupport (testMul U β hβ f).2.2.2).symm
      rw [e3]
      exact ContinuousLinearMap.le_opNorm _ _
    rw [e1]
    refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left e2 (norm_nonneg _)).trans_eq ?_)
    ring
  have h2 := key w
  rw [real_inner_self_eq_norm_mul_norm] at h2
  rcases (norm_nonneg w).eq_or_lt with h3 | h3
  · rw [← h3]; positivity
  · exact le_of_mul_le_mul_right h2 h3

variable {n k : ℕ}

/-- **The boundary values at the boundary of the window**, for every marked mean. -/
theorem outer_of_marked {d : Survey n} (P : Measure Ω) (r : SurveyRun d k Ω) (hr : r.legal P) (hU : d.b.U ≠ ⊤)
    (M : Ω → Fld d.b.U) (hM : r.marked P M) :
    ∀ᵐ x ∂P.restrict r.positive, ∀ χ : ℂ → ℝ, smooth χ → HasCompactSupport χ →
      Disjoint (tsupport χ) (closure (Schedule.union d.b.U d.z (r.γ x) (r.s x))) →
      dirichletMember (r.complement x) (fun z => χ z * (hvalue (M x) z - d.b.m z)) := by
  obtain ⟨-, -, -, -, -, c6, c7, -⟩ := hM
  have hs : d.samples P r.h r.γ := hr.1
  have hfam := hs.2.2.2
  have hP : IsProbabilityMeasure P := hfam.2.1
  obtain ⟨-, U, m₀, hb, h1, h2, -⟩ | ⟨h, -⟩ := N25_1Fin.bg_cases hfam.1
  swap
  · exact absurd h hU
  have hlaw : HasLawOn P r.h (gffLaw d.b.U d.b.m) := by
    have h3 := hfam.2.2.1
    unfold Background.law at h3
    rwa [ite_eq_right hU] at h3
  have hG : Greenian d.b.U := by rw [hb]; exact h1
  have hm : Harmonic (points d.b.U) d.b.m := by rw [hb]; exact h2
  have hfield : r.field = r.h := funext fun x => by
    have h0 : r.origin x = 0 := by
      unfold SurveyRun.origin Request.origin
      rw [ite_eq_right hU]
    unfold SurveyRun.field
    rw [h0]
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply]; simp
  rw [hfield] at c7
  have hC : ∀ x, r.complement x ≤ d.b.U := fun x z hz => by
    have h3 : z ∈ points (Schedule.outside d.b.U d.z (r.γ x) (r.s x)) := hz
    rw [N25_1Fin.points_outside] at h3
    exact h3.1
  have hθ : ∀ i : CutoffIdx, ∃ θ : ℂ → ℝ, Sm θ ∧ tsupport θ ⊆ (ratUnion i.1.2 : Set ℂ) ∧
      HasCompactSupport θ ∧ (∀ z, |θ z| ≤ 1) ∧ EqOn θ 1 (closure (ratUnion i.1.1 : Set ℂ)) := fun i => by
    obtain ⟨θ, hθ01, hθ1⟩ := exists_cutoff_testOn (D := ratUnion i.1.2) (isCompact_closure_ratUnion _) i.2
    exact ⟨θ, θ.contDiff, θ.tsupport_subset, θ.hasCompactSupport,
      fun z => abs_le.2 ⟨by linarith [(hθ01 z).1], (hθ01 z).2⟩, hθ1⟩
  choose θ hθs hθB hθc hθ1 hθK using hθ
  have hrep : ∀ᵐ x ∂P.restrict r.positive, ∀ i : CutoffIdx, HarmonicDist (M x) (points (r.complement x)) →
      (d.b.U : Set ℂ) ∩ ratUnion i.1.2 ⊆ points (r.complement x) →
      ∃ v : Energy d.b.U, ∀ j, (M x - regular d.b.U d.b.m) (cutoffTest (θ i) (hθs i) (distGen d.b.U j)) =
        ⟪testVector (distGen d.b.U j), v⟫ :=
    ae_all_iff.2 fun i => ae_cut_rep hG.1 hG.2 hm hlaw (N42_1Fin.readSigma_le _) hC c7 (hθs i) (hθB i)
      ((hθc i).fderiv (𝕜 := ℝ)) zero_le_one (hθ1 i)
  filter_upwards [hrep, c6] with x h3 h4 χ hχ hχc hχd
  have he : points d.b.U \ points (r.complement x) = Schedule.union d.b.U d.z (r.γ x) (r.s x) := by
    rw [show r.complement x = Schedule.outside d.b.U d.z (r.γ x) (r.s x) from rfl, N25_1Fin.points_outside,
      Set.sdiff_sdiff_right_self]
    rfl
  have haway : ∀ z ∈ (d.b.U : Set ℂ), z ∉ closure (Schedule.union d.b.U d.z (r.γ x) (r.s x)) →
      z ∈ points (r.complement x) := fun z hz hzu => by
    by_contra hzV
    exact hzu (subset_closure (he ▸ ⟨hz, hzV⟩))
  -- a cutoff of the countable family that is one on the support of `χ`
  have hKO : tsupport χ ⊆ (closure (Schedule.union d.b.U d.z (r.γ x) (r.s x)))ᶜ := fun z hz => hχd.notMem_of_mem_left hz
  obtain ⟨S, hKS, hSO⟩ := exists_ratNeighborhood hχc.isCompact isClosed_closure.isOpen_compl hKO
  obtain ⟨T, hST, hTO⟩ := exists_ratNeighborhood (isCompact_closure_ratUnion S) isClosed_closure.isOpen_compl hSO
  let i : CutoffIdx := ⟨(S, T), hST⟩
  have hN : (d.b.U : Set ℂ) ∩ ratUnion i.1.2 ⊆ points (r.complement x) := fun z hz =>
    haway z hz.1 (hTO (subset_closure hz.2))
  obtain ⟨v, hv⟩ := h3 i h4 hN
  obtain ⟨κ, hκ, hκM⟩ := h4
  set q : ℂ → ℝ := fun z => θ i z * (hvalue (M x) z - d.b.m z) with hq
  have hqκ : ∀ z ∈ points (r.complement x), q z = θ i z * (κ z - d.b.m z) := fun z hz => by
    simp only [hq]
    rw [N26_2.hvalue_eq (r.complement x).isOpen (hC x) hκ hκM hz]
  have hθV : ∀ z ∈ tsupport (θ i), z ∈ (d.b.U : Set ℂ) → z ∈ points (r.complement x) := fun z hz hzU =>
    hN ⟨hzU, hθB i hz⟩
  have hqc : ContinuousOn q d.b.U := fun z hz => by
    by_cases h : z ∈ tsupport (θ i)
    · have hzV := hθV z h hz
      have h7 : ContinuousAt (fun w => θ i w * (κ w - d.b.m w)) z :=
        (hθs i).continuous.continuousAt.mul ((hκ z hzV).1.continuousAt.sub (hm z hz).1.continuousAt)
      refine (h7.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [(r.complement x).isOpen.mem_nhds hzV] with w hw using hqκ w hw
    · refine ((continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with w hw
      simp only [hq, hw, Pi.zero_apply, zero_mul]
  have hmi : LocallyIntegrableOn d.b.m (points d.b.U) :=
    (N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn d.b.U.isOpen.measurableSet
  have hrv : EnergyRep v q := by
    refine N30_2EnergyTestFamily.energyRep_of_distGen hG.1 hG.2 hqc fun j => ?_
    rw [← hv j]
    set ψ := cutoffTest (θ i) (hθs i) (distGen d.b.U j) with hψ
    have hψV : tsupport (ψ : ℂ → ℝ) ⊆ points (r.complement x) := fun z hz =>
      hθV z (tsupport_mul_subset_left hz) ((distGen d.b.U j).tsupport_subset (tsupport_mul_subset_right hz))
    have i1 : Integrable fun z => κ z * ψ z := N30_2EnergyLocalRep.integrable_mul_test (U := r.complement x)
      (fun z hz => (hκ z hz).1.continuousAt.continuousWithinAt) ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψV⟩
    have i2 : Integrable fun z => d.b.m z * ψ z := N30_2EnergyLocalRep.integrable_mul_test (U := d.b.U)
      (fun z hz => (hm z hz).1.continuousAt.continuousWithinAt) ψ
    change M x ψ - regular d.b.U d.b.m ψ = _
    rw [hκM _ hψV, N25_2.regular_apply hmi, ← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show κ z * ψ z - d.b.m z * ψ z = q z * distGen d.b.U j z
    by_cases hz : z ∈ points (r.complement x)
    · rw [hqκ z hz]
      change κ z * (θ i z * distGen d.b.U j z) - d.b.m z * (θ i z * distGen d.b.U j z) = _
      ring
    · have h0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hψV h)
      have h0' : θ i z * distGen d.b.U j z = 0 := h0
      rw [h0, mul_zero, mul_zero, sub_zero]
      simp only [hq]
      rw [mul_right_comm, h0', zero_mul]
  -- the bound
  have hχs : Sm χ := hχ
  have hχV : tsupport χ ∩ points d.b.U ⊆ points (r.complement x) := fun z hz => haway z hz.2 (hKO hz.1)
  obtain ⟨Q, hQ⟩ := hχc.exists_bound_of_continuous hχs.continuous
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0)
  refine ⟨(‖mulGrad d.b.U χ hχs‖ * ‖v‖) ^ 2, sq_nonneg _, fun φ => ?_⟩
  let φ' : Test d.b.U := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans (hC x)⟩
  have hGc : greenCov (points (r.complement x)) φ φ = ‖ambientRiesz (r.complement x) φ'‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← greenCov_eq hG.2 (hC x) φ' φ']; rfl
  have hw := norm_tv_cut_le hG.1 hG.2 (hC x) hχs (hχc.fderiv (𝕜 := ℝ)) hχV hQ0
    (fun z => (Real.norm_eq_abs _) ▸ hQ z) φ'
  have e1 : ∫ z, (χ z * (hvalue (M x) z - d.b.m z)) * φ z = ⟪testVector (cutoffTest χ hχs φ'), v⟫ := by
    rw [hrv]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show χ z * (hvalue (M x) z - d.b.m z) * φ z = q z * (χ z * φ z)
    by_cases hz : z ∈ tsupport χ
    · have h1 : θ i z = 1 := hθK i (subset_closure (hKS hz))
      simp only [hq, h1]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have e2 : |∫ z, (χ z * (hvalue (M x) z - d.b.m z)) * φ z| ≤
      (‖mulGrad d.b.U χ hχs‖ * ‖v‖) * ‖ambientRiesz (r.complement x) φ'‖ := by
    rw [e1]
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hw (norm_nonneg v)).trans_eq ?_)
    ring
  rw [hGc, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) e2 2

end IGBlueprint.Lib.PrintedP7Outer

namespace IGBlueprint.PrintedIV
open IGBlueprint

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- **P7 with the boundary values of the window**, away from the closure of the observed set, for a proper window.
The cutoff `χ` lives on the whole plane, so it may reach the boundary of the window. -/
theorem complete_lines_outer (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (he : r.escapes P)
    (hU : d.b.U ≠ ⊤) :
    ∃ M, r.marked P M ∧ r.prescriptions P M ∧ r.mixture P M ∧
      ∀ᵐ x ∂P.restrict r.positive, ∀ χ : ℂ → ℝ, smooth χ → HasCompactSupport χ →
        Disjoint (tsupport χ) (closure (Schedule.union d.b.U d.z (r.γ x) (r.s x))) →
        dirichletMember (r.complement x) (fun z => χ z * (hvalue (M x) z - d.b.m z)) := by
  obtain ⟨M, hM, hp, hm⟩ := complete_lines P r hr he
  exact ⟨M, hM, hp, hm, IGBlueprint.Lib.PrintedP7Outer.outer_of_marked P r hr hU M hM⟩

end IGBlueprint.PrintedIV
