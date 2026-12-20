import InteractingSLE.GFF.LocalSets.Projection

/-!
# Node 4.5: the covariance along decreasing domains (Hilbert part)

The variance `σ²_V(φ)` of the zero boundary field of an open `V ⊆ ℍ` is the squared norm of the
projection of the Gram vector of `ℍ` onto the closure of the gradients of the test functions of
`V`, all inside the gradient space of `ℍ` (`cov_eq_norm_proj`). Projections onto a decreasing
sequence of closed subspaces converge to the projection onto a closed subspace `L` below all of
them as soon as no nonzero vector lies in every subspace and is orthogonal to `L`
(`tendsto_starProjection_anti`). The criterion `eq_zero_of_approx` and the restriction to a part
of the domain (`restr`) are the tools for checking that condition.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N4_5O

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- **A vector is zero if it is approximated by vectors whose pairing with it is almost that of
vectors orthogonal to it.** -/
theorem eq_zero_of_approx {d : E}
    (hd : ∀ ε > 0, ∃ x y : E, ‖d - x‖ ≤ ε ∧ ⟪d, y⟫ = 0 ∧ |⟪d, x - y⟫| ≤ ε) : d = 0 := by
  have key : ∀ ε > 0, ‖d‖ ^ 2 ≤ ‖d‖ * ε + ε := by
    intro ε hε
    obtain ⟨x, y, h1, h2, h3⟩ := hd ε hε
    have e : ‖d‖ ^ 2 = ⟪d, d - x⟫ + ⟪d, x - y⟫ + ⟪d, y⟫ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right, inner_sub_right]; ring
    have i1 : ⟪d, d - x⟫ ≤ ‖d‖ * ε :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    have i2 : ⟪d, x - y⟫ ≤ ε := (le_abs_self _).trans h3
    linarith
  have h0 : ‖d‖ ^ 2 ≤ 0 := by
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have hε : 0 < δ / (2 * (‖d‖ + 1)) := by positivity
    have := key _ hε
    have h1 : ‖d‖ * (δ / (2 * (‖d‖ + 1))) + δ / (2 * (‖d‖ + 1)) = δ / 2 := by
      field_simp
    linarith
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg d])

/-- **Projections onto decreasing closed subspaces.** -/
theorem tendsto_starProjection_anti (K : ℕ → Submodule ℝ E) [∀ n, (K n).HasOrthogonalProjection]
    (hK : Antitone K) (hc : ∀ n, IsClosed (K n : Set E)) (L : Submodule ℝ E)
    [L.HasOrthogonalProjection] (hL : ∀ n, L ≤ K n)
    (hsyn : ∀ d : E, (∀ n, d ∈ K n) → d ∈ Lᗮ → d = 0) (c : E) :
    Tendsto (fun n => (K n).starProjection c) atTop (𝓝 (L.starProjection c)) := by
  set p : ℕ → E := fun n => (K n).starProjection c with hp
  have hpm : ∀ n m, n ≤ m → (K m).starProjection (p n) = p m := fun n m h => by
    have := congrArg (fun T => T c) (Submodule.starProjection_comp_starProjection_of_le (hK h))
    simpa using this
  have hmem : ∀ n, p n ∈ K n := fun n => Submodule.starProjection_apply_mem _ c
  have hpy : ∀ n m, n ≤ m → ‖p n‖ ^ 2 = ‖p m‖ ^ 2 + ‖p n - p m‖ ^ 2 := fun n m h => by
    have h0 : ⟪p m, p n - p m⟫ = 0 := by
      rw [real_inner_comm, ← hpm n m h]
      exact Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem _ _)
    have := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
    rw [add_sub_cancel] at this
    rw [sq, sq, sq]
    exact this
  set a : ℕ → ℝ := fun n => ‖p n‖ ^ 2 with ha
  have hanti : Antitone a := fun n m h => by
    simp only [ha]; rw [hpy n m h]; nlinarith [sq_nonneg ‖p n - p m‖]
  have hbdd : BddBelow (range a) := ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have hlim : Tendsto a atTop (𝓝 (⨅ n, a n)) := tendsto_atTop_ciInf hanti hbdd
  have hcau : CauchySeq p := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim) (ε ^ 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : ‖p N - p n‖ ^ 2 = a N - a n := by simp only [ha]; rw [hpy N n hn]; ring
    have h2 : a N - a n < ε ^ 2 := by
      have := hN N le_rfl
      have hi : ⨅ k, a k ≤ a n := ciInf_le hbdd n
      rw [Real.dist_eq] at this
      have := (abs_lt.1 this).2
      linarith
    rw [dist_eq_norm, norm_sub_rev]
    nlinarith [norm_nonneg (p N - p n)]
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hcau
  have hqK : ∀ n, q ∈ K n := fun n =>
    (hc n).mem_of_tendsto hq (eventually_atTop.2 ⟨n, fun m hm => hK hm (hmem m)⟩)
  set r := L.starProjection c
  have hrL : r ∈ L := Submodule.starProjection_apply_mem _ c
  have hpair : ∀ w ∈ L, ∀ n, ⟪p n - r, w⟫ = 0 := fun w hw n => by
    have e1 : ⟪p n, w⟫ = ⟪c, w⟫ := by
      rw [hp, Submodule.inner_starProjection_left_eq_right,
        (Submodule.starProjection_eq_self_iff).2 (hL n hw)]
    have e2 : ⟪r, w⟫ = ⟪c, w⟫ := by
      rw [Submodule.inner_starProjection_left_eq_right,
        (Submodule.starProjection_eq_self_iff).2 hw]
    rw [inner_sub_left, e1, e2, sub_self]
  have hd : q - r = 0 := by
    refine hsyn _ (fun n => (K n).sub_mem (hqK n) (hL n hrL)) ?_
    rw [Submodule.mem_orthogonal]
    intro w hw
    have ht : Tendsto (fun n => ⟪p n - r, w⟫) atTop (𝓝 ⟪q - r, w⟫) :=
      ((hq.sub tendsto_const_nhds).inner tendsto_const_nhds)
    rw [real_inner_comm]
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => (hpair w hw n).symm)
  rw [← sub_eq_zero.1 hd]
  exact hq

end Hilbert

section Cov

open QuantumZipper QuantumZipper.K3 QuantumZipper.Thm11Asm InteractingSLE.LocalSets LQGMetric
  LQGMetric.MarkovZB InteractingSLE

/-- The closure of the gradients of the test functions of `V`, inside the gradient space of `ℍ`. -/
abbrev KV (V : Set ℂ) : Submodule ℝ (GradSpace H) := gradClosure H (zeroSpace V)

theorem isDNSpace_H (V : Set ℂ) : IsDNSpace H (zeroSpace V) where
  smooth f hf := (isDNSpace_zeroSpace V).smooth f hf
  energy f hf := ((isDNSpace_zeroSpace univ).energy f ⟨hf.1, hf.2.1, subset_univ _⟩).mono_set
    (subset_univ _)
  zero_mem := (isDNSpace_zeroSpace V).zero_mem
  add_mem := (isDNSpace_zeroSpace V).add_mem
  smul_mem := (isDNSpace_zeroSpace V).smul_mem

theorem KV_mono {V W : Set ℂ} (h : V ⊆ W) : KV V ≤ KV W :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (image_mono fun _ hf =>
    ⟨hf.1, hf.2.1, hf.2.2.trans h⟩))

theorem isClosed_KV (V : Set ℂ) : IsClosed (KV V : Set (GradSpace H)) :=
  Submodule.isClosed_topologicalClosure _

theorem mem_closure_of_KV {V : Set ℂ} {v : GradSpace H} (hv : v ∈ KV V) :
    v ∈ closure (gradFeat H '' zeroSpace V) := by
  have e : (Submodule.span ℝ (gradFeat H '' zeroSpace V) : Set (GradSpace H)) =
      gradFeat H '' zeroSpace V := by
    ext w
    exact ⟨fun hw => mem_image_of_mem_span (isDNSpace_H V) hw, fun hw => Submodule.subset_span hw⟩
  have := Submodule.topologicalClosure_coe (Submodule.span ℝ (gradFeat H '' zeroSpace V))
  rw [e] at this
  change v ∈ ((Submodule.span ℝ (gradFeat H '' zeroSpace V)).topologicalClosure : Set _) at hv
  rwa [this] at hv

theorem norm_gradFeat_sq_H {V : Set ℂ} (hVH : V ⊆ H) {f : ℂ → ℝ} (hf : f ∈ zeroSpace V) :
    ‖gradFeat H f‖ ^ 2 = energyC f := by
  rw [norm_gradFeat_sq ((isDNSpace_H V).smooth f hf) ((isDNSpace_H V).energy f hf),
    energy_eq_of_tsupport_subset (hf.2.2.trans hVH)]
  rfl

theorem sup_le_cov {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H) (φ : TestOn upperHalfPlaneOpens)
    {f : ℂ → ℝ} (hf : f ∈ zeroSpace V) (hE : 0 < energyC f) :
    (∫ z, φ z * f z) ^ 2 / energyC f ≤ zeroGFFTestCov V φ φ := by
  have h := ofReal_zeroGFFTestCov_eq_iSup hV hVH φ
  have h1 : ENNReal.ofReal ((∫ z, φ z * f z) ^ 2 / energyC f) ≤
      ENNReal.ofReal (zeroGFFTestCov V φ φ) := by
    rw [h]
    exact le_iSup₂_of_le (f := fun f (_h : f ∈ {f | f ∈ zeroSpace V ∧ 0 < energyC f}) =>
      ENNReal.ofReal ((∫ z, φ z * f z) ^ 2 / energyC f)) f ⟨hf, hE⟩ le_rfl
  exact (ENNReal.ofReal_le_ofReal_iff (zeroGFFTestCov_self_nonneg hV hVH φ)).1 h1

theorem cov_le_of {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H) (φ : TestOn upperHalfPlaneOpens)
    {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ f ∈ zeroSpace V, 0 < energyC f → (∫ z, φ z * f z) ^ 2 / energyC f ≤ s) :
    zeroGFFTestCov V φ φ ≤ s := by
  have h1 : ENNReal.ofReal (zeroGFFTestCov V φ φ) ≤ ENNReal.ofReal s := by
    rw [ofReal_zeroGFFTestCov_eq_iSup hV hVH φ]
    exact iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal (h f hf.1 hf.2)
  exact (ENNReal.ofReal_le_ofReal_iff hs).1 h1

/-- **The variance is the squared norm of a projection** of the Gram vector of `ℍ`. -/
theorem cov_eq_norm_proj {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H)
    (φ : TestOn upperHalfPlaneOpens) :
    zeroGFFTestCov V φ φ = ‖(KV V).starProjection (covVec H φ)‖ ^ 2 := by
  set c := covVec H φ
  set v := (KV V).starProjection c
  have hvK : v ∈ KV V := Submodule.starProjection_apply_mem _ c
  have hσ0 := zeroGFFTestCov_self_nonneg hV hVH φ
  by_cases hpos : ∃ g ∈ zeroSpace H, 0 < dirichletEnergyOn H g
  · have hpair : ∀ f ∈ zeroSpace V, ⟪v, gradFeat H f⟫ = ∫ z, φ z * f z := by
      intro f hf
      have hfH : f ∈ zeroSpace H := ⟨hf.1, hf.2.1, hf.2.2.trans hVH⟩
      rw [Submodule.inner_starProjection_left_eq_right,
        (Submodule.starProjection_eq_self_iff).2 (gradFeat_mem_gradClosure hf)]
      have := inner_covVec_gradFeat QuantumZipper.isOpen_H subset_rfl (toTestFunH φ) hpos hfH
      refine this.trans ?_
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h' => hz (hfH.2.2 h'), mul_zero]
    refine le_antisymm (cov_le_of hV hVH φ (sq_nonneg _) fun f hf hE => ?_) ?_
    · rw [div_le_iff₀ hE, ← hpair f hf, ← norm_gradFeat_sq_H hVH hf]
      exact inner_sq_le v _
    · obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 (mem_closure_of_KV hvK)
      choose f hf hfx using hx
      have hk : ∀ k, ⟪v, x k⟫ ^ 2 ≤ zeroGFFTestCov V φ φ * ‖x k‖ ^ 2 := by
        intro k
        rw [← hfx k, hpair _ (hf k), norm_gradFeat_sq_H hVH (hf k)]
        rcases (energy_nonneg H (f k)).lt_or_eq with hE | hE
        · have hE' : 0 < energyC (f k) := by
            rwa [← norm_gradFeat_sq_H hVH (hf k), norm_gradFeat_sq ((isDNSpace_H V).smooth _ (hf k))
              ((isDNSpace_H V).energy _ (hf k))]
          have := sup_le_cov hV hVH φ (hf k) hE'
          rwa [div_le_iff₀ hE'] at this
        · have h0 : gradFeat H (f k) = 0 :=
            gradFeat_eq_zero_of_energy (isDNSpace_H V) (hf k) hE.symm
          have hE0 : energyC (f k) = 0 := by
            rw [← norm_gradFeat_sq_H hVH (hf k), h0, norm_zero]; ring
          rw [← hpair _ (hf k), h0, inner_zero_right, hE0]
          simp
      have hl1 : Tendsto (fun k => ⟪v, x k⟫ ^ 2) atTop (𝓝 (⟪v, v⟫ ^ 2)) :=
        (tendsto_const_nhds.inner hlim).pow 2
      have hl2 : Tendsto (fun k => zeroGFFTestCov V φ φ * ‖x k‖ ^ 2) atTop
          (𝓝 (zeroGFFTestCov V φ φ * ‖v‖ ^ 2)) :=
        (((continuous_norm.tendsto _).comp hlim).pow 2).const_mul _
      have hle := le_of_tendsto_of_tendsto' hl1 hl2 hk
      rw [real_inner_self_eq_norm_sq] at hle
      rcases (sq_nonneg ‖v‖).lt_or_eq with hv | hv
      · nlinarith
      · rw [← hv]; exact hσ0
  · have hc : c = 0 :=
      eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace H) hpos (covVec_mem H _)
    have hv0 : v = 0 := by simp only [v, hc, map_zero]
    rw [hv0, norm_zero]
    refine le_antisymm (cov_le_of hV hVH φ (by norm_num) fun f hf hE => ?_) (by simpa using hσ0)
    exact absurd ⟨f, ⟨hf.1, hf.2.1, hf.2.2.trans hVH⟩, by
      rw [energy_eq_of_tsupport_subset (hf.2.2.trans hVH)]; exact hE⟩ hpos

end Cov

section Restr

open QuantumZipper QuantumZipper.K3

variable {S : Set ℂ}

theorem gm_restrict (hS : MeasurableSet S) :
    gradMeasure (S ∩ H) = (gradMeasure H).restrict (S ×ˢ univ) := by
  rw [gradMeasure, gradMeasure, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict hS]

theorem gm_le (hS : MeasurableSet S) : gradMeasure (S ∩ H) ≤ gradMeasure H := by
  rw [gm_restrict hS]; exact Measure.restrict_le_self

/-- The restriction of a vector of the gradient space of `ℍ` to the part `S ∩ ℍ`. -/
def restr (hS : MeasurableSet S) (x : GradSpace H) : GradSpace (S ∩ H) :=
  ((Lp.memLp x).mono_measure (gm_le hS)).toLp _

theorem coeFn_restr (hS : MeasurableSet S) (x : GradSpace H) :
    restr hS x =ᵐ[gradMeasure (S ∩ H)] x :=
  MemLp.coeFn_toLp _

theorem ae_restr (hS : MeasurableSet S) {f g : ℂ × Fin 2 → ℝ} (h : f =ᵐ[gradMeasure H] g) :
    f =ᵐ[gradMeasure (S ∩ H)] g :=
  (Measure.absolutelyContinuous_of_le (gm_le hS)).ae_le h

theorem norm_restr_le (hS : MeasurableSet S) (x : GradSpace H) : ‖restr hS x‖ ≤ ‖x‖ := by
  rw [restr, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top x) (eLpNorm_mono_measure _ (gm_le hS))

theorem restr_sub (hS : MeasurableSet S) (x y : GradSpace H) :
    restr hS (x - y) = restr hS x - restr hS y := by
  refine Lp.ext ?_
  filter_upwards [coeFn_restr hS (x - y), coeFn_restr hS x, coeFn_restr hS y,
    Lp.coeFn_sub (restr hS x) (restr hS y), ae_restr hS (Lp.coeFn_sub x y)] with q h1 h2 h3 h4 h5
  rw [h1, h4, Pi.sub_apply, h2, h3, h5, Pi.sub_apply]

theorem coeFn_gradFeat {D : Set ℂ} {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    (hE : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) D) :
    gradFeat D f =ᵐ[gradMeasure D] gradVal f := by
  rw [gradFeat, dite_eq_left (memLp_gradVal hf hE)]
  exact MemLp.coeFn_toLp _

theorem energy_on {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) (D : Set ℂ) :
    IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) D :=
  ((isDNSpace_zeroSpace univ).energy f ⟨hf.1, hf.2.1, subset_univ _⟩).mono_set (subset_univ _)

theorem smooth_of {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) : ContDiff ℝ 1 f :=
  (isDNSpace_zeroSpace H).smooth f hf

theorem restr_gradFeat (hS : MeasurableSet S) {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) :
    restr hS (gradFeat H f) = gradFeat (S ∩ H) f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_restr hS (gradFeat H f),
    ae_restr hS (coeFn_gradFeat (smooth_of hf) (energy_on hf H)),
    coeFn_gradFeat (D := S ∩ H) (smooth_of hf) (energy_on hf _)] with q h1 h2 h3
  rw [h1, h2, h3]

theorem gradVal_eq_zero {u : ℂ → ℝ} {q : ℂ × Fin 2} (h : fderiv ℝ u q.1 = 0) :
    gradVal u q = 0 := by
  simp [gradVal, h]

/-- **A pairing with a gradient supported in `S` only sees the part in `S`.** -/
theorem inner_local (hS : MeasurableSet S) (x : GradSpace H) {u : ℂ → ℝ} (hu : u ∈ zeroSpace H)
    (hloc : ∀ z ∉ S, fderiv ℝ u z = 0) :
    ⟪x, gradFeat H u⟫ = ⟪restr hS x, gradFeat (S ∩ H) u⟫ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ q, ⟪x q, gradFeat H u q⟫ ∂gradMeasure H =
      ∫ q, ⟪x q, gradVal u q⟫ ∂gradMeasure H := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_gradFeat (smooth_of hu) (energy_on hu H)] with q hq
    rw [hq]
  have h2 : ∫ q, ⟪restr hS x q, gradFeat (S ∩ H) u q⟫ ∂gradMeasure (S ∩ H) =
      ∫ q, ⟪x q, gradVal u q⟫ ∂gradMeasure (S ∩ H) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_gradFeat (D := S ∩ H) (smooth_of hu) (energy_on hu _),
      coeFn_restr hS x] with q hq hq'
    rw [hq, hq']
  rw [h1, h2, gm_restrict hS, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro q hq
  have : q.1 ∉ S := fun h => hq ⟨h, mem_univ _⟩
  rw [gradVal_eq_zero (hloc _ this), inner_zero_right]

/-- **The pairing bound.** -/
theorem inner_bound (hS : MeasurableSet S) (d : GradSpace H) {f u : ℂ → ℝ}
    (hf : f ∈ zeroSpace H) (hu : u ∈ zeroSpace H) (hloc : ∀ z ∉ S, fderiv ℝ u z = 0) {C : ℝ}
    (hC : 0 ≤ C) (hE : ‖gradFeat H u‖ ≤ C * ‖gradFeat (S ∩ H) f‖) :
    |⟪d, gradFeat H u⟫| ≤ ‖restr hS d‖ * (C * (‖restr hS d‖ + ‖d - gradFeat H f‖)) := by
  rw [inner_local hS d hu hloc]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [← restr_gradFeat hS hu]
  refine (norm_restr_le hS _).trans (hE.trans (mul_le_mul_of_nonneg_left ?_ hC))
  rw [← restr_gradFeat hS hf]
  have e : restr hS (gradFeat H f) = restr hS d - restr hS (d - gradFeat H f) := by
    rw [restr_sub]; abel
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_restr_le hS _))

theorem norm_restr_sq (hS : MeasurableSet S) (x : GradSpace H) :
    ‖restr hS x‖ ^ 2 = ∫ q in S ×ˢ univ, x q ^ 2 ∂gradMeasure H := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← gm_restrict hS]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_restr hS x] with q hq
  rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- **The part of a vector in a shrinking family of sets with null intersection is small.** -/
theorem small_restr {T : ℕ → Set ℂ} (hT : ∀ k, MeasurableSet (T k)) (hanti : Antitone T)
    (hnull : volume (⋂ k, T k) = 0) (x : GradSpace H) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ‖restr (hT k) x‖ ≤ ε := by
  have hint : Integrable (fun q => x q ^ 2) (gradMeasure H) := (Lp.memLp x).integrable_sq
  have hlim := tendsto_setIntegral_of_antitone (μ := gradMeasure H) (f := fun q => x q ^ 2)
    (s := fun k => T k ×ˢ (univ : Set (Fin 2))) (fun k => (hT k).prod MeasurableSet.univ)
    (fun i j h => prod_mono (hanti h) subset_rfl) ⟨0, hint.integrableOn⟩
  have h0 : (gradMeasure H) (⋂ k, T k ×ˢ (univ : Set (Fin 2))) = 0 := by
    have e : (⋂ k, T k ×ˢ (univ : Set (Fin 2))) = (⋂ k, T k) ×ˢ univ := by
      ext q; simp [mem_iInter]
    rw [e, gradMeasure, Measure.prod_prod]
    rw [Measure.restrict_apply' QuantumZipper.isOpen_H.measurableSet]
    rw [measure_mono_null inter_subset_left hnull, zero_mul]
  rw [setIntegral_measure_zero _ h0] at hlim
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 hlim) (ε ^ 2) (by positivity)
  refine ⟨k, ?_⟩
  have := hk k le_rfl
  rw [Real.dist_eq, sub_zero, ← norm_restr_sq (hT k)] at this
  have h2 : ‖restr (hT k) x‖ ^ 2 < ε ^ 2 := (le_abs_self _).trans_lt this
  nlinarith [norm_nonneg (restr (hT k) x)]

end Restr

end IGBlueprint.Lib.N4_5O
