import IGBlueprint.Lib.N30_2BasisLocalization
import IGBlueprint.Lib.N25_2Cut
import LQGMetric.Field.MarkovGauss
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Node 30.4, `RingAc`: the Gaussian part

`core`: let `X` be an isometry from a Hilbert space `E` into the centred Gaussians of `L²(P)`, and `S` a closed subspace.
If the parts of the vectors `a i` in `Sᗮ` are images of their parts in `S` under the adjoint of a Hilbert--Schmidt map `A` from `Sᗮ`
to `S`, and all `b j` lie in `Sᗮ`, then the joint law of the processes `X (a i)` and `X (b j)` is absolutely continuous
with respect to the product of their laws. Given the part of `X` on `Sᗮ` the process `X (a i)` is the part of `X` on `S`
shifted by a random vector of `S`, and such a shift gives an equivalent law (Cameron--Martin).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N30_4FinRing
open IGBlueprint LQGMetric.MarkovGauss QuantumZipper.CameronMartin

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **A random shift, independent together with a second observation.** -/
theorem ac_add_pair {E F : Type} [MeasurableSpace E] [MeasurableSpace F] [Add E] [MeasurableAdd₂ E]
    {X Y : Ω → E} {Q : Ω → F} (hX : Measurable X) (hY : Measurable Y) (hQ : Measurable Q)
    (hi : IndepFun X (fun ω => (Y ω, Q ω)) P)
    (h : ∀ᵐ ω ∂P, (P.map X).map (· + Y ω) ≪ P.map X) :
    P.map (fun ω => (X ω + Y ω, Q ω)) ≪ (P.map X).prod (P.map Q) := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map Q) := (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map fun ω => (Y ω, Q ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hY.prodMk hQ).aemeasurable).2 inferInstance
  refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
  let T : E × (E × F) → E × F := fun p => (p.1 + p.2.1, p.2.2)
  have hT : Measurable T := (measurable_fst.add (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)
  have e : P.map (fun ω => (X ω + Y ω, Q ω)) = ((P.map X).prod (P.map fun ω => (Y ω, Q ω))).map T := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable (hY.prodMk hQ).aemeasurable).1 hi,
      Measure.map_map hT (hX.prodMk (hY.prodMk hQ))]
    rfl
  rw [Measure.prod_apply_symm hA, lintegral_map (measurable_measure_prodMk_right hA) hQ] at hA0
  have h0 := (lintegral_eq_zero_iff ((measurable_measure_prodMk_right hA).comp hQ)).1 hA0
  rw [e, Measure.map_apply hT hA, Measure.prod_apply_symm (hT hA),
    lintegral_map (measurable_measure_prodMk_right (hT hA)) (hY.prodMk hQ)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [h0, h] with ω h1 h2
  have h3 := h2 h1
  rwa [Measure.map_apply (measurable_add_const _) (measurable_prodMk_right hA)] at h3

omit [IsProbabilityMeasure P] in
/-- **Cameron--Martin for a shift by a covariance.** -/
theorem shift_equiv {I : Type} {ξ : I → Ω → ℝ} (hG : IsGaussianProcess ξ P) (hm : ∀ i, Measurable (ξ i))
    (hc : ∀ i, P[ξ i] = 0) (i₀ : I) :
    Equivalent ((P.map fun ω i => ξ i ω).map (· + fun i => cov[ξ i, ξ i₀; P])) (P.map fun ω i => ξ i ω) := by
  classical
  let σ : I →₀ ℝ := Finsupp.single i₀ 1
  have hp : Measurable fun ω i => ξ i ω := measurable_pi_iff.2 hm
  have hs : covShift ξ P σ = fun i => cov[ξ i, ξ i₀; P] := by
    funext i
    rw [covShift, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
    rfl
  have h1 := map_tiltMeasure_path hG hm hc σ
  rw [hs] at h1
  have hdens : Measurable fun ω => ((tiltDensity ξ P σ ω).toNNReal : ℝ≥0∞) :=
    (measurable_tiltDensity hG hm _).real_toNNReal.coe_nnreal_ennreal
  have hT1 : tiltMeasure ξ P σ ≪ P := withDensity_absolutelyContinuous _ _
  have hT2 : P ≪ tiltMeasure ξ P σ := withDensity_absolutelyContinuous' hdens.aemeasurable
    (Eventually.of_forall fun ω => by
      simp only [ne_eq, ENNReal.coe_eq_zero, Real.toNNReal_eq_zero, not_le]
      exact Real.exp_pos _)
  have e : (P.map fun ω i => ξ i ω).map (· + fun i => cov[ξ i, ξ i₀; P]) =
      (tiltMeasure ξ P σ).map fun ω i => ξ i ω := by
    rw [h1, Measure.map_map (measurable_add_const _) hp]
    rfl
  rw [e]
  exact ⟨hT1.map hp, hT2.map hp⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **The joint law of two parts of an isonormal process.** -/
theorem core (X : E →ₗᵢ[ℝ] Lp ℝ 2 P) (hG : IsGaussianProcess (fun v => (X v : Ω → ℝ)) P) (hc : ∀ v, P[(X v : Ω → ℝ)] = 0)
    (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) (A : Sᗮ →L[ℝ] E) (hA : ∀ v, A v ∈ S) {C : ℝ} (hC : 0 ≤ C)
    (hHS : ∀ (m : ℕ) (w : Fin m → Sᗮ), Orthonormal ℝ w → ∑ i, ‖A (w i)‖ ^ 2 ≤ C)
    {I J : Type} (a : I → E) (b : J → E) (ha : ∀ i, ∀ v : Sᗮ, ⟪a i, A v⟫ = ⟪a i, (v : E)⟫) (hb : ∀ j, b j ∈ Sᗮ)
    {F : I → Ω → ℝ} {G : J → Ω → ℝ} (hFm : ∀ i, Measurable (F i)) (hGm : ∀ j, Measurable (G j))
    (hF : ∀ i, F i =ᵐ[P] X (a i)) (hGX : ∀ j, G j =ᵐ[P] X (b j)) :
    P.map (fun ω => ((fun i => F i ω : I → ℝ), (fun j => G j ω : J → ℝ))) ≪
      (P.map fun ω i => F i ω).prod (P.map fun ω j => G j ω) := by
  have : CompleteSpace S := hS.completeSpace_coe
  let A' : Sᗮ →L[ℝ] S := A.codRestrict S hA
  obtain ⟨Y, hY⟩ := N30_2BasisLocalization.exists_localized_isometry (X.comp (Sᗮ).subtypeₗᵢ) A' hC
    (fun m w hw => hHS m w hw)
  -- measurable versions
  have hYm := (Lp.aestronglyMeasurable Y)
  let y : Ω → S := hYm.mk Y
  have hy : StronglyMeasurable y := hYm.stronglyMeasurable_mk
  have hyY : Y =ᵐ[P] y := hYm.ae_eq_mk
  let ξ : S → Ω → ℝ := fun v => (Lp.aestronglyMeasurable (X (v : E))).aemeasurable.mk _
  have hξm : ∀ v, Measurable (ξ v) := fun v => AEMeasurable.measurable_mk _
  have hξ : ∀ v : S, ξ v =ᵐ[P] X (v : E) := fun v => (AEMeasurable.ae_eq_mk _).symm
  let η : S → Ω → ℝ := fun q ω => ⟪q, y ω⟫
  have hηm : ∀ q, Measurable (η q) := fun q => (stronglyMeasurable_const.inner hy).measurable
  have hη : ∀ q : S, η q =ᵐ[P] X ((A'.adjoint q : Sᗮ) : E) := fun q => by
    have h1 := (innerSL ℝ q).coeFn_compLp Y
    rw [hY q] at h1
    filter_upwards [h1, hyY] with ω h2 h3
    show ⟪q, y ω⟫ = _
    rw [← h3]
    exact h2.symm
  have hcov : ∀ {f g : Ω → ℝ} {u v : E}, f =ᵐ[P] X u → g =ᵐ[P] X v → cov[f, g; P] = ⟪u, v⟫ := by
    intro f g u v h1 h2
    have h0 : cov[f, g; P] = cov[(X u : Ω → ℝ), (X v : Ω → ℝ); P] := by
      unfold covariance
      rw [integral_congr_ae h1, integral_congr_ae h2]
      exact integral_congr_ae (by filter_upwards [h1, h2] with ω k1 k2; rw [k1, k2])
    rw [h0, covariance_eq_inner (X u) (Lp.memLp (X v)) (hc u), Lp.toLp_coeFn,
      X.inner_map_map]
  -- independence
  have hind : IndepFun (fun ω (v : S) => ξ v ω) (fun ω => ((fun q => η q ω : S → ℝ), (fun j => G j ω : J → ℝ))) P := by
    have hg : IsGaussianProcess (Sum.elim ξ (Sum.elim η G)) P := by
      have h1 : IsGaussianProcess (fun t : S ⊕ (S ⊕ J) =>
          (X (Sum.elim (fun v : S => (v : E)) (Sum.elim (fun q => ((A'.adjoint q : Sᗮ) : E)) b) t) : Ω → ℝ)) P :=
        hG.comp_right _
      refine h1.congr fun t => ?_
      rcases t with v | q | j
      · exact (hξ v).symm
      · exact (hη q).symm
      · exact (hGX j).symm
    have h2 := hg.indepFun_of_covariance_eq_zero (fun v => (hξm v).aemeasurable)
      (fun t => by rcases t with q | j; exacts [(hηm q).aemeasurable, (hGm j).aemeasurable]) fun v t => by
        rcases t with q | j
        · exact (hcov (hξ v) (hη q)).trans ((A'.adjoint q).2 v v.2)
        · exact (hcov (hξ v) (hGX j)).trans (hb j v v.2)
    exact h2.comp (φ := id) (ψ := fun z : S ⊕ J → ℝ => ((fun q => z (Sum.inl q) : S → ℝ), (fun j => z (Sum.inr j) : J → ℝ)))
      measurable_id (by fun_prop)
  have hξp : Measurable fun ω (v : S) => ξ v ω := measurable_pi_iff.2 hξm
  have hηp : Measurable fun ω (q : S) => η q ω := measurable_pi_iff.2 hηm
  have hGp : Measurable fun ω j => G j ω := measurable_pi_iff.2 hGm
  have hFp : Measurable fun ω i => F i ω := measurable_pi_iff.2 hFm
  have hξG : IsGaussianProcess ξ P := by
    have h1 : IsGaussianProcess (fun v : S => (X (v : E) : Ω → ℝ)) P := hG.comp_right _
    exact h1.congr fun v => (hξ v).symm
  have hξc : ∀ v, P[ξ v] = 0 := fun v => (integral_congr_ae (hξ v)).trans (hc v)
  have hsh : ∀ ω, Equivalent ((P.map fun ω v => ξ v ω).map (· + fun q => η q ω)) (P.map fun ω v => ξ v ω) := fun ω => by
    have h1 := shift_equiv hξG hξm hξc (y ω)
    have h2 : (fun v => cov[ξ v, ξ (y ω); P]) = fun q => η q ω := funext fun v => hcov (hξ v) (hξ (y ω))
    rwa [h2] at h1
  -- the two processes
  have hdec : ∀ i, F i =ᵐ[P] fun ω => ξ (S.orthogonalProjectionOnto (a i)) ω + η (S.orthogonalProjectionOnto (a i)) ω := fun i => by
    set p := S.orthogonalProjectionOnto (a i) with hp
    have hd : a i - (p : E) ∈ Sᗮ := S.sub_starProjection_mem_orthogonal (a i)
    have h1 : a i = (p : E) + ((A'.adjoint p : Sᗮ) : E) := by
      have h0 : A'.adjoint p = ⟨a i - (p : E), hd⟩ := by
        refine ext_inner_right ℝ fun v => ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
        show ⟪(p : E), A v⟫ = ⟪a i - (p : E), (v : E)⟫
        have k1 : ⟪a i - (p : E), A v⟫ = 0 := by rw [real_inner_comm]; exact hd _ (hA v)
        have k2 : ⟪(p : E), (v : E)⟫ = 0 := v.2 _ p.2
        rw [inner_sub_left] at k1 ⊢
        rw [k2, sub_zero, ← ha i v]
        linarith
      rw [h0]
      exact (add_sub_cancel _ _).symm
    have h2 : X (a i) = X (p : E) + X ((A'.adjoint p : Sᗮ) : E) := by rw [← map_add, ← h1]
    filter_upwards [hF i, hξ p, hη p, Lp.coeFn_add (X (p : E)) (X ((A'.adjoint p : Sᗮ) : E))] with ω h3 h4 h5 h6
    rw [h3, h4, h5, h2, h6]; rfl
  let Φ : (S → ℝ) → I → ℝ := fun z i => z (S.orthogonalProjectionOnto (a i))
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hsum : Measurable fun ω (v : S) => ξ v ω + η v ω := measurable_pi_iff.2 fun v => (hξm v).add (hηm v)
  have l1 : P.map (fun ω => ((fun i => F i ω : I → ℝ), (fun j => G j ω : J → ℝ))) =
      (P.map fun ω => ((fun v => ξ v ω + η v ω : S → ℝ), (fun j => G j ω : J → ℝ))).map (Prod.map Φ id) := by
    rw [Measure.map_map (hΦ.prodMap measurable_id) (hsum.prodMk hGp)]
    have h1 := map_eq_of_forall_ae_eq (P := P) (T := I ⊕ J) (𝓧 := fun _ => ℝ)
      (X := Sum.elim F G) (Y := Sum.elim (fun i ω => ξ (S.orthogonalProjectionOnto (a i)) ω + η (S.orthogonalProjectionOnto (a i)) ω) G)
      (measurable_pi_iff.2 fun t => by rcases t with i | j; exacts [hFm i, hGm j]).aemeasurable
      (measurable_pi_iff.2 fun t => by
        rcases t with i | j
        exacts [(hξm _).add (hηm _), hGm j]).aemeasurable
      (fun t => by rcases t with i | j; exacts [hdec i, EventuallyEq.rfl])
    have hR : Measurable fun z : I ⊕ J → ℝ => ((fun i => z (Sum.inl i) : I → ℝ), (fun j => z (Sum.inr j) : J → ℝ)) := by
      fun_prop
    have h2 := congrArg (fun ν => ν.map fun z : I ⊕ J → ℝ => ((fun i => z (Sum.inl i) : I → ℝ), (fun j => z (Sum.inr j) : J → ℝ))) h1
    rw [Measure.map_map hR (measurable_pi_iff.2 fun t => by rcases t with i | j; exacts [hFm i, hGm j]),
      Measure.map_map hR (measurable_pi_iff.2 fun t => by
        rcases t with i | j
        exacts [(hξm _).add (hηm _), hGm j])] at h2
    exact h2
  have l2 : (P.map fun ω i => F i ω) = (P.map fun ω (v : S) => ξ v ω + η v ω).map Φ := by
    rw [Measure.map_map hΦ hsum]
    exact map_eq_of_forall_ae_eq (P := P) hFp.aemeasurable (hΦ.comp hsum).aemeasurable hdec
  have k1 := ac_add_pair (Q := fun ω j => G j ω) hξp hηp hGp hind (Eventually.of_forall fun ω => (hsh ω).1)
  have k2 := (N25_2.equivalent_add_indep hξp hηp (hind.comp measurable_id measurable_fst) (Eventually.of_forall hsh)).2
  have : IsProbabilityMeasure (P.map fun ω (v : S) => ξ v ω) := (Measure.isProbabilityMeasure_map_iff hξp.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map fun ω j => G j ω) := (Measure.isProbabilityMeasure_map_iff hGp.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map fun ω (v : S) => ξ v ω + η v ω) := (Measure.isProbabilityMeasure_map_iff hsum.aemeasurable).2 inferInstance
  rw [l1, l2]
  refine (k1.map (hΦ.prodMap measurable_id)).trans ?_
  rw [← Measure.map_prod_map _ _ hΦ measurable_id, Measure.map_id]
  exact (k2.map hΦ).prod Measure.AbsolutelyContinuous.rfl

end IGBlueprint.Lib.N30_4FinRing
