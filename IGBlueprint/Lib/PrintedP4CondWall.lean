import IGBlueprint.Lib.PrintedP4CondFinal
import IGBlueprint.Lib.PrintedP4WallAnalysis
import LQGMetric.Field.HeatKernelSquareGreen6

/-!
# The conditional law with a general hull: the step at the walls

`wall_regular` is the regularity of boundary points which lie on a continuum.  It is proved by energy
estimates: the projection of the gradient of `f` onto the energy space of the complement of the hull is a
limit of gradients of test functions `θ n` with `f - θ n` bounded, and the analysis of
`PrintedP4WallAnalysis` applies to `f - θ n`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real RealInnerProductSpace
open InnerProductSpace QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open IGBlueprint
open IGBlueprint.Lib.N30_2AmbientCov IGBlueprint.Lib.N30_2EnergyDistribution
open IGBlueprint.Lib.N22_1

namespace IGBlueprint.PrintedIV.General

open IGBlueprint.Lib.WallTools

lemma integrable_sq_norm_fderiv {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    Integrable fun z => ‖fderiv ℝ u z‖ ^ 2 := by
  have h1 : Continuous fun z => ‖fderiv ℝ u z‖ := (hu.continuous_fderiv one_ne_zero).norm
  have h2 : Continuous fun z => ‖fderiv ℝ u z‖ ^ 2 := h1.pow 2
  refine h2.integrable_of_hasCompactSupport (HasCompactSupport.intro hc.isCompact fun z hz => ?_)
  have h0 : fderiv ℝ u z = 0 := fderiv_of_notMem_tsupport ℝ hz
  rw [h0, norm_zero, zero_pow two_ne_zero]

/-- A compactly supported smooth function has a gradient in `L²`. -/
lemma memLp_gradVal_compact {D : Set ℂ} {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) : MemLp (gradVal u) 2 (gradMeasure D) :=
  memLp_gradVal hu (integrable_sq_norm_fderiv hu hc).integrableOn

lemma gradFeat_sub_compact {D : Set ℂ} {a b : ℂ → ℝ} (ha : ContDiff ℝ 1 a)
    (hac : HasCompactSupport a) (hb : ContDiff ℝ 1 b) (hbc : HasCompactSupport b) :
    gradFeat D (fun z => a z - b z) = gradFeat D a - gradFeat D b := by
  have hab : ContDiff ℝ 1 fun z => a z - b z := ha.sub hb
  have habc : HasCompactSupport fun z => a z - b z := hac.sub hbc
  have h1 : MemLp (gradVal a) 2 (gradMeasure D) := memLp_gradVal_compact ha hac
  have h2 : MemLp (gradVal b) 2 (gradMeasure D) := memLp_gradVal_compact hb hbc
  have h3 : MemLp (gradVal fun z => a z - b z) 2 (gradMeasure D) := memLp_gradVal_compact hab habc
  unfold gradFeat
  rw [dif_pos h1, dif_pos h2, dif_pos h3, ← MemLp.toLp_sub]
  refine MemLp.toLp_congr _ _ (Eventually.of_forall fun p => ?_)
  simp only [gradVal, Pi.sub_apply]
  rw [fderiv_fun_sub (ha.differentiable one_ne_zero _) (hb.differentiable one_ne_zero _), sub_apply,
    mul_sub]

lemma integral_gradInner_upper {u η : ℂ → ℝ} (hs : tsupport η ⊆ (hWin : Set ℂ)) :
    ∫ z in (hWin : Set ℂ), gradInner u η z
      = ∫ z, (dd 1 u z * dd 1 η z + dd Complex.I u z * dd Complex.I η z) := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  have h0 : fderiv ℝ η z = 0 := fderiv_of_notMem_tsupport ℝ fun h => hz (hs h)
  simp [gradInner, h0]

/-- The pairing of two gradients in the plane is that of their gradient vectors. -/
lemma integral_dd_eq_inner {u η : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hs : tsupport η ⊆ (hWin : Set ℂ)) :
    ∫ z, (dd 1 u z * dd 1 η z + dd Complex.I u z * dd Complex.I η z)
      = 2 * π * ⟪gradFeat (hWin : Set ℂ) u, gradFeat (hWin : Set ℂ) η⟫ := by
  rw [LQGMetric.HeatSq.inner_gradFeat_eq (memLp_gradVal_compact hu huc)
    (memLp_gradVal_compact hη hηc), integral_gradInner_upper hs, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

lemma integral_sqGrad_eq {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (hs : tsupport u ⊆ (hWin : Set ℂ)) : ∫ z, sqGrad u z = 2 * π * ‖gradFeat (hWin : Set ℂ) u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← integral_dd_eq_inner hu huc hu huc hs]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [sqGrad, sq]

/-- The part of a vector in the range of an isometry. -/
lemma isometry_split {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] (J : E →ₗᵢ[ℝ] G) (v : G) :
    ∃ w : E, (∀ a, ⟪J a, v⟫ = ⟪a, w⟫) ∧ ∀ y, ⟪v - J w, J y⟫ = 0 := by
  have h : ∀ a, ⟪J a, v⟫ = ⟪a, ContinuousLinearMap.adjoint J.toContinuousLinearMap v⟫ := fun a =>
    (ContinuousLinearMap.adjoint_inner_right J.toContinuousLinearMap a v).symm
  refine ⟨_, h, fun y => ?_⟩
  rw [inner_sub_left, real_inner_comm (J y) v, h, J.inner_map_map, real_inner_comm y, sub_self]

set_option maxHeartbeats 1000000 in
/-- **Every boundary point of `H \ K` is regular** when the points of `K` lie on continua. -/
theorem wall_regular : WallRegular := by
  intro K hK _ hcont W hWK hW f F hf hfc h0 hharm hpair
  have hWeq : (W : Set ℂ) = H \ K := hWK
  have hWH : (W : Set ℂ) ⊆ (hWin : Set ℂ) := hW
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨T, T', hT, hTd, hT'1, hTid, hTb⟩ := exists_trunc hC0
  -- the gradient of `f` lies in the energy space of the half-plane
  obtain ⟨ψ, -, hψ, -, -⟩ := exists_shift_tests hf hfc h0
  have hvmem : gradFeat hWin f ∈ gradClosure (hWin : Set ℂ) (zeroSpace (hWin : Set ℂ)) := by
    have hcl : IsClosed (gradClosure (hWin : Set ℂ) (zeroSpace (hWin : Set ℂ)) :
        Set (GradSpace (hWin : Set ℂ))) := by
      unfold gradClosure; exact Submodule.isClosed_topologicalClosure _
    exact hcl.mem_of_tendsto (riesz_shift_tendsto hf hfc h0 hψ)
      (Eventually.of_forall fun n => ambientRiesz_mem hWin (ψ n))
  obtain ⟨v, hv⟩ : ∃ v : gradClosure (hWin : Set ℂ) (zeroSpace (hWin : Set ℂ)),
      v.1 = gradFeat hWin f := ⟨⟨_, hvmem⟩, rfl⟩
  -- its projection onto the energy space of the complement, approximated by tests
  obtain ⟨w, hwi, hwo⟩ := isometry_split (inclEnergy hW) v
  obtain ⟨x, hx, hxw⟩ := mem_closure_iff_seq_limit.1 (denseRange_gradLin W w)
  choose θ0 hθ0 using hx
  -- truncation of `f - θ0 n`
  set θ : ℕ → ℂ → ℝ := fun n z => f z - T (f z - (θ0 n).1 z) with hθ
  have hg : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z => f z - (θ0 n).1 z := fun n => hf.sub (θ0 n).2.1
  have hθs : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (θ n) := fun n => hf.sub (hT.comp (hg n))
  have hθsub0 : ∀ n, tsupport (θ n) ⊆ tsupport (θ0 n).1 := fun n => by
    refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
    by_contra hcon
    refine hz ?_
    simp only [hθ]
    rw [image_eq_zero_of_notMem_tsupport hcon, sub_zero,
      hTid _ (by rw [← Real.norm_eq_abs]; exact hC z), sub_self]
  have hθc : ∀ n, HasCompactSupport (θ n) := fun n =>
    (θ0 n).2.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) (hθsub0 n)
  have hθW : ∀ n, tsupport (θ n) ⊆ (W : Set ℂ) := fun n => (hθsub0 n).trans (θ0 n).2.2.2
  obtain ⟨t, ht⟩ : ∃ t : ℕ → zsSub (W : Set ℂ), ∀ n, (t n).1 = θ n :=
    ⟨fun n => ⟨θ n, hθs n, hθc n, hθW n⟩, fun _ => rfl⟩
  set y := fun n => gradLin W (t n) with hy
  have hJ : ∀ e : zsSub (W : Set ℂ),
      (inclEnergy hW (gradLin W e)).1 = gradFeat hWin e.1 := fun e => by
    rw [inclEnergy_gradLin]; rfl
  have hθ1 : ∀ n, ContDiff ℝ 1 (θ n) := fun n => (hθs n).of_le (by simp)
  -- the gradient of `f - u`
  have hsub : ∀ e : zsSub (W : Set ℂ),
      gradFeat hWin (fun z => f z - e.1 z) = (v - inclEnergy hW (gradLin W e)).1 := by
    intro e
    rw [gradFeat_sub_compact hf1 hfc (e.2.1.of_le (by simp)) e.2.2.1, AddSubgroupClass.coe_sub,
      hv, hJ]
  have hpyth : ∀ a, ‖v - inclEnergy hW a‖ ^ 2 = ‖v - inclEnergy hW w‖ ^ 2 + ‖w - a‖ ^ 2 := by
    intro a
    have e : v - inclEnergy hW a = (v - inclEnergy hW w) + inclEnergy hW (w - a) := by
      rw [map_sub]; abel
    rw [e, norm_add_sq_real, hwo, (inclEnergy hW).norm_map]
    ring
  have hgs : ∀ n, HasCompactSupport fun z => f z - (θ0 n).1 z := fun n => hfc.sub (θ0 n).2.2.1
  have hle : ∀ n, ‖w - y n‖ ≤ ‖w - x n‖ := by
    intro n
    have h1 : ∀ z, sqGrad (fun z => f z - θ n z) z ≤ sqGrad (fun z => f z - (θ0 n).1 z) z := by
      intro z
      have e : (fun z => f z - θ n z) = T ∘ fun z => f z - (θ0 n).1 z := by
        funext z; simp only [hθ, Function.comp_apply]; ring
      have hd := ((hg n).differentiable (by simp) z).hasFDerivAt
      have h2 : ∀ a : ℂ, dd a (fun z => f z - θ n z) z
          = T' (f z - (θ0 n).1 z) * dd a (fun z => f z - (θ0 n).1 z) z := fun a => by
        simp only [dd]
        rw [e, ((hTd _).comp_hasFDerivAt z hd).fderiv]
        rfl
      have h3 : T' (f z - (θ0 n).1 z) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hT'1 _)
      simp only [sqGrad]
      rw [h2, h2, mul_pow, mul_pow, ← mul_add]
      exact mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) h3
    have huc : HasCompactSupport fun z => f z - θ n z := hfc.sub (hθc n)
    have hu1 : ContDiff ℝ 1 fun z => f z - θ n z := hf1.sub (hθ1 n)
    have hg1 : ContDiff ℝ 1 fun z => f z - (θ0 n).1 z := (hg n).of_le (by simp)
    have hsq : ‖gradFeat (hWin : Set ℂ) fun z => f z - θ n z‖ ^ 2
        ≤ ‖gradFeat (hWin : Set ℂ) fun z => f z - (θ0 n).1 z‖ ^ 2 := by
      have i : ∀ u : ℂ → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
          IntegrableOn (fun z => ‖fderiv ℝ u z‖ ^ 2) (hWin : Set ℂ) := fun u hu huc =>
        (integrable_sq_norm_fderiv hu huc).integrableOn
      rw [norm_gradFeat_sq hu1 (i _ hu1 huc), norm_gradFeat_sq hg1 (i _ hg1 (hgs n))]
      refine mul_le_mul_of_nonneg_left (integral_mono (i _ hu1 huc) (i _ hg1 (hgs n)) fun z => ?_)
        (by positivity)
      have e : ∀ u : ℂ → ℝ, ‖fderiv ℝ u z‖ ^ 2 = sqGrad u z := fun u => by
        rw [norm_fderiv_sq_eq_gradInner]; simp only [sqGrad, gradInner, dd, sq]
      simp only
      rw [e, e]
      exact h1 z
    have h4 : ‖v - inclEnergy hW (y n)‖ ^ 2 ≤ ‖v - inclEnergy hW (x n)‖ ^ 2 := by
      have e1 : ‖v - inclEnergy hW (y n)‖ = ‖gradFeat (hWin : Set ℂ) fun z => f z - θ n z‖ := by
        have := hsub (t n)
        rw [ht n] at this
        exact (congrArg norm this).symm
      have e2 : ‖v - inclEnergy hW (x n)‖ = ‖gradFeat (hWin : Set ℂ) fun z => f z - (θ0 n).1 z‖ := by
        rw [← hθ0 n]
        exact (congrArg norm (hsub (θ0 n))).symm
      rw [e1, e2]
      exact hsq
    rw [hpyth (y n), hpyth (x n)] at h4
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by linarith)
  have hwy : Tendsto (fun n => ‖w - y n‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => norm_nonneg _) hle ?_
    simp only [norm_sub_rev w]
    exact tendsto_iff_norm_sub_tendsto_zero.1 hxw
  have hyw : Tendsto y atTop (𝓝 w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [norm_sub_rev w] using hwy
  have hd : WallData (W : Set ℂ) f F θ (C + 1) := by
    refine ⟨W.isOpen, fun z hz => hWH hz, hf, hθs, hθc, hθW, fun n z => ?_, fun ε hε => ?_,
      fun η hη hηc hηs hB => ?_, ?_, fun j hj hjc hjs => ?_⟩
    · simp only [hθ, sub_sub_cancel]
      exact hTb _
    · have hπ : (0 : ℝ) < 2 * π := by positivity
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hyw.cauchySeq (√(ε / (2 * π)))
        (Real.sqrt_pos.2 (div_pos hε hπ))
      refine ⟨N, fun n hn m hm => ?_⟩
      have h1 : ContDiff ℝ 1 fun z => θ n z - θ m z := (hθ1 n).sub (hθ1 m)
      have h2 : tsupport (fun z => θ n z - θ m z) ⊆ (hWin : Set ℂ) := by
        refine (tsupport_sub (θ n) (θ m)).trans (union_subset ?_ ?_)
        exacts [(hθW n).trans hWH, (hθW m).trans hWH]
      have e : ‖gradFeat (hWin : Set ℂ) fun z => θ n z - θ m z‖ = ‖y n - y m‖ := by
        rw [← (inclEnergy hW).norm_map (y n - y m), map_sub]
        refine congrArg norm ?_
        show _ = (inclEnergy hW (y n)).1 - (inclEnergy hW (y m)).1
        rw [hy]
        simp only
        rw [hJ, hJ, ht, ht]
        exact gradFeat_sub_compact (hθ1 n) (hθc n) (hθ1 m) (hθc m)
      rw [integral_sqGrad_eq h1 ((hθc n).sub (hθc m)) h2, e]
      have h3 := hN n hn m hm
      rw [dist_eq_norm] at h3
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3.le 2
      rw [Real.sq_sqrt (div_pos hε hπ).le] at h4
      refine (mul_le_mul_of_nonneg_left h4 hπ.le).trans (le_of_eq ?_)
      field_simp
    · obtain ⟨B, hB⟩ := hB
      have hπ : (0 : ℝ) < 2 * π := by positivity
      have hlim : Tendsto (fun n => 2 * π * (‖w - y n‖ * √(B / (2 * π)))) atTop (𝓝 0) := by
        have := (hwy.mul_const (√(B / (2 * π)))).const_mul (2 * π)
        rwa [zero_mul, mul_zero] at this
      refine squeeze_zero_norm' (hB.mono fun n hn => ?_) hlim
      obtain ⟨e, he⟩ : ∃ e : zsSub (W : Set ℂ), e.1 = η n :=
        ⟨⟨η n, hη n, hηc n, hηs n⟩, rfl⟩
      have hη1 : ContDiff ℝ 1 (η n) := (hη n).of_le (by simp)
      have hηH : tsupport (η n) ⊆ (hWin : Set ℂ) := (hηs n).trans hWH
      obtain ⟨g, hg'⟩ : ∃ g, g = gradLin W e := ⟨_, rfl⟩
      have hgn : ‖g‖ ≤ √(B / (2 * π)) := by
        have h1 : ‖g‖ = ‖gradFeat (hWin : Set ℂ) (η n)‖ := by
          rw [← (inclEnergy hW).norm_map g, ← he, Submodule.coe_norm, hg', hJ e]
        rw [integral_sqGrad_eq hη1 (hηc n) hηH, ← h1] at hn
        refine Real.le_sqrt_of_sq_le ?_
        rw [le_div_iff₀ hπ, mul_comm]
        exact hn
      have hu1 : ContDiff ℝ 1 fun z => f z - θ n z := hf1.sub (hθ1 n)
      have e1 : ⟪gradFeat (hWin : Set ℂ) (fun z => f z - θ n z), gradFeat (hWin : Set ℂ) (η n)⟫
          = ⟪w - y n, g⟫ := by
        have h1 := hsub (t n)
        rw [ht n] at h1
        have h2 : (inclEnergy hW g).1 = gradFeat hWin (η n) := by rw [← he, hg']; exact hJ e
        have h3 : ⟪gradFeat (hWin : Set ℂ) (fun z => f z - θ n z), gradFeat (hWin : Set ℂ) (η n)⟫
            = ⟪v - inclEnergy hW (y n), inclEnergy hW g⟫ := by
          rw [Submodule.coe_inner, h2]
          exact congrArg (fun a => ⟪a, gradFeat hWin (η n)⟫) h1
        have h4 : v - inclEnergy hW (y n)
            = (v - inclEnergy hW w) + inclEnergy hW (w - y n) := by
          rw [map_sub]; abel
        rw [h3, h4, inner_add_left, hwo, zero_add, (inclEnergy hW).inner_map_map]
      rw [integral_dd_eq_inner hu1 (hfc.sub (hθc n)) hη1 (hηc n) hηH, e1, Real.norm_eq_abs,
        abs_mul, abs_of_pos hπ]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hgn (norm_nonneg _))) hπ.le
    · rw [hWeq]; exact hharm
    · obtain ⟨jt, hjt⟩ : ∃ jt : Test W, (jt : ℂ → ℝ) = j := ⟨⟨j, hj, hjc, hjs⟩, rfl⟩
      have hφ : (asTest hWin jt : ℂ → ℝ) = j := by
        rw [← hjt]
        exact Lib.N2_3.coe_asTest jt (by rw [hjt]; exact hjs.trans hWH)
      set a := ambientVector W (asTest hWin jt) with ha
      have h1 : ∀ n, ⟪a, y n⟫ = ∫ z, θ n z * j z := fun n => by
        have := Lib.N26_1Fin.inner_aR (A := W) hWin_adm' hW (asTest hWin jt) (f := θ n)
          ⟨hθs n, hθc n, hθW n⟩
        rw [hφ] at this
        rw [← this, hy, ← ht n]
        rfl
      have h2 : Tendsto (fun n => ∫ z, θ n z * j z) atTop (𝓝 ⟪a, w⟫) :=
        ((tendsto_const_nhds (x := a)).inner hyw).congr h1
      have h3 : ∫ z, F z * j z = (∫ z, f z * j z) - ⟪a, w⟫ := by
        have := hpair jt
        rw [hjt] at this
        rw [this, ← hwi, Submodule.coe_inner, hv, ha, hjt]
      rw [h3]
      refine (tendsto_const_nhds.sub h2).congr fun n => ?_
      have i1 : Integrable fun z => f z * j z :=
        (hf.continuous.mul hj.continuous).integrable_of_hasCompactSupport hjc.mul_left
      have i2 : Integrable fun z => θ n z * j z :=
        ((hθs n).continuous.mul hj.continuous).integrable_of_hasCompactSupport hjc.mul_left
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  refine ⟨⟨C + 1, fun z hz => hd.bounded z (hWeq ▸ hz)⟩, fun a _ => ?_, fun z hz => ?_⟩
  · have := hd.boundary (z0 := (a : ℂ)) one_pos fun ρ hρ _ => by
      refine ⟨(a : ℂ) - ρ * Complex.I, by simp [abs_of_pos hρ], fun hm => ?_⟩
      have := hd.upper _ hm
      simp at this
      linarith
    rwa [h0, hWeq] at this
  · have hzK : z ∈ K := hK.frontier_subset hz.1
    obtain ⟨S, hSK, hzS, hSc, hSn⟩ := hcont z ⟨hzK, hz.2⟩
    obtain ⟨b, hbS, hbz⟩ := hSn.exists_ne z
    have := hd.boundary (z0 := z) (r0 := ‖b - z‖) (norm_pos_iff.2 (sub_ne_zero.2 hbz))
      fun ρ hρ hρb => by
        have h1 : ρ ∈ Icc ‖z - z‖ ‖b - z‖ := by
          rw [sub_self, norm_zero]; exact ⟨hρ.le, hρb.le⟩
        obtain ⟨c, hcS, hc⟩ := hSc.isPreconnected.intermediate_value hzS hbS
          (f := fun c => ‖c - z‖) (by fun_prop) h1
        refine ⟨c, mem_sphere_iff_norm.2 hc, fun hm => ?_⟩
        rw [hWeq] at hm
        exact hm.2 (hSK hcS)
    rwa [hWeq] at this

/-- **The law of Theorem 1.8 for such data.**  `R` is what is recorded of the lines stopped in `V` and `K` the
set they cover.  A Gaussian conditional law off `K` for the data `b` gives one for the data `g`, with the mean
corrected. -/
theorem conditional_law_general {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : ℝ → ℝ) (S : Set ℝ) (u : ℂ → ℝ) (b : Steps) (V : Set ℂ) (hd : NearData g S u b V)
    (h : Ω → HField) (hm : Measurable h) (hlaw : HasLawOn P h (gffLaw hWin u))
    {Z : Type} [MeasurableSpace Z] (R : Fld (win V hd.open_) → Z) (hR : Measurable R)
    (K : Z → Set ℂ) (hK : ∀ r, IsClosed (K r)) (hKV : ∀ r, K r ⊆ closure V) (M : Z → ℂ → ℝ)
    (κ : Kernel Z HField) [IsMarkovKernel κ]
    (hκ : b.law.map (fun y => (R (restrictField (win V hd.open_) y), y)) =
      (b.law.map (fun y => R (restrictField (win V hd.open_) y))) ⊗ₘ κ)
    (hG : ∀ᵐ r ∂(b.law.map (fun y => R (restrictField (win V hd.open_) y))),
      (∀ z ∈ K r ∩ H, ∃ C ⊆ K r, z ∈ C ∧ IsConnected C ∧ C.Nontrivial) ∧
      LocallyIntegrableOn (M r) (H \ K r) ∧
      (κ r).map (restrictField (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin)) =
        gffLaw (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin) (M r)) :
    ∃ (κ' : Kernel Z HField) (w : Z → ℂ → ℝ), IsMarkovKernel κ' ∧
      P.map (fun ω => (R (restrictField (win V hd.open_) (h ω)), h ω)) =
        (P.map (fun ω => R (restrictField (win V hd.open_) (h ω)))) ⊗ₘ κ' ∧
      ∀ᵐ r ∂(P.map (fun ω => R (restrictField (win V hd.open_) (h ω)))),
        IsCorrection g S b (K r) (w r) ∧
        (κ' r).map (restrictField (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin)) =
          gffLaw (⟨(K r)ᶜ, (hK r).isOpen_compl⟩ ⊓ hWin) (fun z => M r z + w r z) :=
  conditional_law_of_wall wall_regular P g S u b V hd h hm hlaw R hR K hK hKV M κ hκ hG

end IGBlueprint.PrintedIV.General
