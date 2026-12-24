import IGBlueprint.Lib.N30_4FinRing
import IGBlueprint.Lib.N25_1MarkovGrid
import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N22_1EnergyOrthogonal
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N26_1FinField

/-!
# The field seen inside a cutoff region

Let `ψ` be a smooth cutoff with a gradient of compact support, `B` a part of `U` on which `ψ = 1`
and `V` a union of components of `U ∩ {ψ > 0}` containing `B`. Then the law on `B` of the field of
`U` is absolutely continuous with respect to the law on `B` of the field of `V`, for the same
harmonic mean. `B` may touch the boundary of `U`.

`core_abs` is the Gaussian part: the variant of the argument for two separated windows in which the
conclusion is one sided. `law_eq_of_comb`: two processes whose finite linear combinations have the
same laws have the same law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.PrintedIV1_10
open IGBlueprint LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGerm LQGMetric.MarkovGauss
  InteractingSLE.GFF QuantumZipper QuantumZipper.K3 QuantumZipper.CameronMartin
  N22_1Fin N30_2CompletedMultiplier N30_2MultiplierRiesz N30_2BoundaryHilbertSchmidt
  N30_2BoundaryGaussian IGBlueprint.Lib.N30_4FinRing

section Gauss

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **One sided comparison with the part on `S`.** If the parts of the `a i` off `S` are read from
`S` through a Hilbert--Schmidt map, then the law of `X (a i)` is absolutely continuous with respect
to the law of `X (p i)`, where `p i` is the part of `a i` in `S`. -/
theorem core_abs (X : E →ₗᵢ[ℝ] Lp ℝ 2 P) (hG : IsGaussianProcess (fun v => (X v : Ω → ℝ)) P)
    (hc : ∀ v, P[(X v : Ω → ℝ)] = 0)
    (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) (A : Sᗮ →L[ℝ] E) (hA : ∀ v, A v ∈ S) {C : ℝ}
    (hC : 0 ≤ C)
    (hHS : ∀ (m : ℕ) (w : Fin m → Sᗮ), Orthonormal ℝ w → ∑ i, ‖A (w i)‖ ^ 2 ≤ C)
    {I : Type} (a : I → E) (ha : ∀ i, ∀ v : Sᗮ, ⟪a i, A v⟫ = ⟪a i, (v : E)⟫)
    (p : I → S) (hp : ∀ i, a i - (p i : E) ∈ Sᗮ)
    {F G : I → Ω → ℝ} (hFm : ∀ i, Measurable (F i)) (hGm : ∀ i, Measurable (G i))
    (hF : ∀ i, F i =ᵐ[P] X (a i)) (hGX : ∀ i, G i =ᵐ[P] X (p i : E)) :
    P.map (fun ω i => F i ω) ≪ P.map (fun ω i => G i ω) := by
  have : CompleteSpace S := hS.completeSpace_coe
  let A' : Sᗮ →L[ℝ] S := A.codRestrict S hA
  obtain ⟨Y, hY⟩ := N30_2BasisLocalization.exists_localized_isometry (X.comp (Sᗮ).subtypeₗᵢ) A' hC
    (fun m w hw => hHS m w hw)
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
  have hξp : Measurable fun ω (v : S) => ξ v ω := measurable_pi_iff.2 hξm
  have hηp : Measurable fun ω (q : S) => η q ω := measurable_pi_iff.2 hηm
  have hind : IndepFun (fun ω (v : S) => ξ v ω) (fun ω (q : S) => η q ω) P := by
    have hg : IsGaussianProcess (Sum.elim ξ η) P := by
      have h1 : IsGaussianProcess (fun t : S ⊕ S =>
          (X (Sum.elim (fun v : S => (v : E)) (fun q => ((A'.adjoint q : Sᗮ) : E)) t) : Ω → ℝ)) P :=
        hG.comp_right _
      refine h1.congr fun t => ?_
      rcases t with v | q
      · exact (hξ v).symm
      · exact (hη q).symm
    exact hg.indepFun_of_covariance_eq_zero (fun v => (hξm v).aemeasurable)
      (fun q => (hηm q).aemeasurable) fun v q =>
        (hcov (hξ v) (hη q)).trans ((A'.adjoint q).2 v v.2)
  have hξG : IsGaussianProcess ξ P := by
    have h1 : IsGaussianProcess (fun v : S => (X (v : E) : Ω → ℝ)) P := hG.comp_right _
    exact h1.congr fun v => (hξ v).symm
  have hξc : ∀ v, P[ξ v] = 0 := fun v => (integral_congr_ae (hξ v)).trans (hc v)
  have hsh : ∀ ω, Equivalent ((P.map fun ω v => ξ v ω).map (· + fun q => η q ω))
      (P.map fun ω v => ξ v ω) := fun ω => by
    have h1 := shift_equiv hξG hξm hξc (y ω)
    have h2 : (fun v => cov[ξ v, ξ (y ω); P]) = fun q => η q ω :=
      funext fun v => hcov (hξ v) (hξ (y ω))
    rwa [h2] at h1
  have hdec : ∀ i, F i =ᵐ[P] fun ω => ξ (p i) ω + η (p i) ω := fun i => by
    have h1 : a i = (p i : E) + ((A'.adjoint (p i) : Sᗮ) : E) := by
      have h0 : A'.adjoint (p i) = ⟨a i - (p i : E), hp i⟩ := by
        refine ext_inner_right ℝ fun v => ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
        show ⟪(p i : E), A v⟫ = ⟪a i - (p i : E), (v : E)⟫
        have k1 : ⟪a i - (p i : E), A v⟫ = 0 := by rw [real_inner_comm]; exact hp i _ (hA v)
        have k2 : ⟪(p i : E), (v : E)⟫ = 0 := v.2 _ (p i).2
        rw [inner_sub_left] at k1 ⊢
        rw [k2, sub_zero, ← ha i v]
        linarith
      rw [h0]
      exact (add_sub_cancel _ _).symm
    have h2 : X (a i) = X (p i : E) + X ((A'.adjoint (p i) : Sᗮ) : E) := by rw [← map_add, ← h1]
    filter_upwards [hF i, hξ (p i), hη (p i),
      Lp.coeFn_add (X (p i : E)) (X ((A'.adjoint (p i) : Sᗮ) : E))] with ω h3 h4 h5 h6
    rw [h3, h4, h5, h2, h6]; rfl
  let Φ : (S → ℝ) → I → ℝ := fun z i => z (p i)
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hsum : Measurable fun ω (v : S) => ξ v ω + η v ω :=
    measurable_pi_iff.2 fun v => (hξm v).add (hηm v)
  have hFp : Measurable fun ω i => F i ω := measurable_pi_iff.2 hFm
  have hGp : Measurable fun ω i => G i ω := measurable_pi_iff.2 hGm
  have l1 : (P.map fun ω i => F i ω) = (P.map fun ω (v : S) => ξ v ω + η v ω).map Φ := by
    rw [Measure.map_map hΦ hsum]
    exact map_eq_of_forall_ae_eq (P := P) hFp.aemeasurable (hΦ.comp hsum).aemeasurable hdec
  have l2 : (P.map fun ω i => G i ω) = (P.map fun ω (v : S) => ξ v ω).map Φ := by
    rw [Measure.map_map hΦ hξp]
    exact map_eq_of_forall_ae_eq (P := P) hGp.aemeasurable (hΦ.comp hξp).aemeasurable
      fun i => (hGX i).trans (hξ (p i)).symm
  have k := (N25_2.equivalent_add_indep hξp hηp hind (Eventually.of_forall hsh)).1
  rw [l1, l2]
  exact k.map hΦ

/-- The law of a centred Gaussian variable is fixed by its variance. -/
theorem law_of_gauss {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {I : Type} {W : I → Ω → ℝ} (hW : IsGaussianProcess W P) (i : I)
    (h : Y =ᵐ[P] W i) (h0 : P[W i] = 0) {v : ℝ} (hv : cov[W i, W i; P] = v) :
    P.map Y = gaussianReal 0 v.toNNReal := by
  have hg : HasGaussianLaw (W i) P := hW.hasGaussianLaw_eval i
  have hm : AEMeasurable (W i) P := hg.aemeasurable
  rw [Measure.map_congr h]
  have := hg.isGaussian_map
  rw [IsGaussian.eq_gaussianReal (P.map (W i)), integral_map hm aestronglyMeasurable_id,
    variance_map aemeasurable_id hm]
  congr 1
  all_goals first
    | exact h0
    | exact this
    | rw [Function.id_comp, ← covariance_self hm, hv]

/-- **Processes with the same laws of all finite linear combinations have the same law.** -/
theorem law_eq_of_comb {Ω Ω' I : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : I → Ω → ℝ}
    {G : I → Ω' → ℝ} (hF : ∀ i, Measurable (F i)) (hG : ∀ i, Measurable (G i))
    (h : ∀ (s : Finset I) (c : s → ℝ), P.map (fun ω => ∑ i : s, c i * F i ω) =
      Q.map (fun ω => ∑ i : s, c i * G i ω)) :
    P.map (fun ω i => F i ω) = Q.map (fun ω i => G i ω) := by
  have hFp : Measurable fun ω i => F i ω := measurable_pi_iff.2 hF
  have hGp : Measurable fun ω i => G i ω := measurable_pi_iff.2 hG
  have key : ∀ s : Finset I, P.map (fun ω (i : s) => F i ω) = Q.map (fun ω (i : s) => G i ω) := by
    intro s
    classical
    have hFs : Measurable fun ω (i : s) => F i ω := measurable_pi_iff.2 fun i => hF i
    have hGs : Measurable fun ω (i : s) => G i ω := measurable_pi_iff.2 fun i => hG i
    have : IsProbabilityMeasure (P.map fun ω (i : s) => F i ω) :=
      (Measure.isProbabilityMeasure_map_iff hFs.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (Q.map fun ω (i : s) => G i ω) :=
      (Measure.isProbabilityMeasure_map_iff hGs.aemeasurable).2 inferInstance
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    let c : s → ℝ := fun i => L (Pi.single i 1)
    have hL : ∀ x : s → ℝ, L x = ∑ i : s, c i * x i := fun x => by
      conv_lhs => rw [pi_eq_sum_univ' x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hchar : ∀ t : ℝ → ℂ, Measurable t →
        ∫ x, t (L x) ∂(P.map fun ω (i : s) => F i ω) =
          ∫ x, t (L x) ∂(Q.map fun ω (i : s) => G i ω) := fun t ht => by
      have hsF : Measurable fun ω => ∑ i : s, c i * F i ω :=
        Finset.measurable_sum _ fun i _ => (hF i).const_mul _
      have hsG : Measurable fun ω => ∑ i : s, c i * G i ω :=
        Finset.measurable_sum _ fun i _ => (hG i).const_mul _
      have m : Measurable fun x : s → ℝ => t (L x) := ht.comp L.continuous.measurable
      rw [integral_map (f := fun x : s → ℝ => t (L x)) hFs.aemeasurable m.aestronglyMeasurable,
        integral_map (f := fun x : s → ℝ => t (L x)) hGs.aemeasurable m.aestronglyMeasurable]
      simp only [hL]
      rw [← integral_map hsF.aemeasurable ht.aestronglyMeasurable,
        ← integral_map hsG.aemeasurable ht.aestronglyMeasurable, h s c]
    rw [charFunDual_apply, charFunDual_apply]
    exact hchar (fun y => Complex.exp (y * Complex.I)) (by fun_prop)
  refine IsProjectiveLimit.unique
    (P := fun s : Finset I => (P.map fun ω i => F i ω).map s.restrict) (fun s => rfl) (fun s => ?_)
  dsimp only
  rw [Measure.map_map (Finset.measurable_restrict s) hGp,
    Measure.map_map (Finset.measurable_restrict s) hFp]
  exact (key s).symm

end Gauss

/-- A smooth compactly supported function on a set which splits into two disjoint open parts: its
restriction to one part is again such a function. -/
theorem indicator_mem_zeroSpace {X V : Set ℂ} (hV : IsOpen V) (hR : IsOpen (X \ V)) {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace X) : V.indicator f ∈ zeroSpace (X ∩ V) ∧ f - V.indicator f ∈ zeroSpace (X \ V) := by
  have hin : ∀ z ∈ V, V.indicator f =ᶠ[𝓝 z] f := fun z hz => by
    filter_upwards [hV.mem_nhds hz] with x hx using indicator_of_mem hx f
  have hout : ∀ z ∉ V, V.indicator f =ᶠ[𝓝 z] 0 := fun z hz => by
    by_cases h : z ∈ X
    · filter_upwards [hR.mem_nhds ⟨h, hz⟩] with x hx using indicator_of_notMem hx.2 f
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun k => h (hf.2.2 k)] with x hx
      by_cases hxV : x ∈ V
      · rw [indicator_of_mem hxV, hx]
      · rw [indicator_of_notMem hxV]; rfl
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (V.indicator f) := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ V
    · exact hf.1.contDiffAt.congr_of_eventuallyEq (hin z hz)
    · exact contDiffAt_const.congr_of_eventuallyEq (hout z hz)
  have hsub : tsupport (V.indicator f) ⊆ tsupport f :=
    closure_mono fun x hx => by
      rw [Function.mem_support, indicator_apply_ne_zero] at hx
      exact hx.2
  have h1 : tsupport (V.indicator f) ⊆ X ∩ V := fun z hz => by
    have hzX := hf.2.2 (hsub hz)
    refine ⟨hzX, by_contra fun h => ?_⟩
    exact notMem_tsupport_iff_eventuallyEq.2 (hout z h) hz
  have h2 : tsupport (f - V.indicator f) ⊆ tsupport f :=
    closure_mono fun x hx hfx => hx (by
      rw [Pi.sub_apply, hfx, zero_sub, neg_eq_zero]
      exact indicator_apply_eq_zero.2 fun _ => hfx)
  refine ⟨⟨hsm, hf.2.1.of_isClosed_subset (isClosed_tsupport _) hsub, h1⟩,
    ⟨hf.1.sub hsm, hf.2.1.of_isClosed_subset (isClosed_tsupport _) h2, fun z hz => ?_⟩⟩
  refine ⟨hf.2.2 (h2 hz), fun hzV => ?_⟩
  refine notMem_tsupport_iff_eventuallyEq.2 ?_ hz
  filter_upwards [hin z hzV] with x hx
  rw [Pi.sub_apply, hx, sub_self]; rfl

/-- **The field seen inside the cutoff region.** The law on `B` of the field of `U` is absolutely
continuous with respect to the law on `B` of the field of `V`. -/
theorem ac_window {U V B : Window} (hU : ZBAdmissible U) {m : ℂ → ℝ} (hm : Harmonic (points U) m)
    (hVU : V ≤ U) (hBV : B ≤ V) {ψ : ℂ → ℝ} (hψ : smooth ψ) (hψK : HasCompactSupport (fderiv ℝ ψ))
    (h1 : EqOn ψ 1 (points B)) (hVψ : points V ⊆ {z | 0 < ψ z})
    (hclo : IsOpen ((points U ∩ {z | 0 < ψ z}) \ points V)) (hne : (points V).Nonempty) :
    (gffLaw U m).map (restrictField B) ≪ (gffLaw V m).map (restrictField B) := by
  have hBU : B ≤ U := hBV.trans hVU
  have hV : ZBAdmissible V := zbAdmissible_mono hVU hU
  have hneU : (points U).Nonempty := hne.mono hVU
  have hmU : LocallyIntegrableOn m (points U) :=
    (N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet
  have hmV : LocallyIntegrableOn m (points V) := hmU.mono_set hVU
  set μ := gffLaw U m with hμdef
  set ν := gffLaw V m with hνdef
  have : IsProbabilityMeasure μ := N25_2.isProbabilityMeasure_gffLaw hU hmU
  have : IsProbabilityMeasure ν := N25_2.isProbabilityMeasure_gffLaw hV hmV
  have hA := anch_of_adm hU hneU
  have hμ : GreenLaw U (regular U m) μ := fun φ => by
    rw [N25_2.regular_apply hmU]
    exact N26_1Fin.gff_char hU (N25_2.gff_gffLaw hU hmU) φ
  obtain ⟨X, hG, hc, hX⟩ := mu_iso le_rfl hA hneU hμ
  obtain ⟨χ, hχ, hχK, hχb, hχ1, hχs⟩ := sharpen hψ hψK
  let W : Window := ⟨{z | 0 < ψ z}, isOpen_lt continuous_const hψ.continuous⟩
  let S := supportedEnergy U (W : Set ℂ)
  obtain ⟨C, hC, hHS⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (v : Fin k → Sᗮ), Orthonormal ℝ v →
      ∑ i, ‖((mulGrad U χ hχ).comp Sᗮ.subtypeL) (v i)‖ ^ 2 ≤ C :=
    cutoff_hilbertSchmidt (U := U) (B := W) hneU hU hχ hχs hχK zero_le_one hχb
  let T := supportedEnergy U (V : Set ℂ)
  have : CompleteSpace T := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hTS : T ≤ S := Submodule.topologicalClosure_mono (Submodule.map_mono (Submodule.comap_mono
    fun f hf => ⟨hf.1, hf.2.1, hf.2.2.trans (inter_subset_inter_right _ hVψ)⟩))
  let a : Test B → HE U := fun φ => vec U (testIncl B U φ)
  let p : Test B → S := fun φ => ⟨T.starProjection (a φ), hTS (T.starProjection_apply_mem _)⟩
  have ha : ∀ φ, ∀ v : Sᗮ, ⟪a φ, ((mulGrad U χ hχ).comp Sᗮ.subtypeL) v⟫ = ⟪a φ, (v : HE U)⟫ := by
    intro φ v
    show ⟪vec U (testIncl B U φ), mulGrad U χ hχ (v : HE U)⟫ = ⟪vec U (testIncl B U φ), (v : HE U)⟫
    refine (denseRange_gradLin U).induction_on (v : HE U) ?_ fun f => ?_
    · exact isClosed_eq (continuous_const.inner (mulGrad U χ hχ).continuous)
        (continuous_const.inner continuous_id)
    · rw [actual_mulGrad_test hneU hU hχ hχK zero_le_one hχb, inner_vec hA hneU, inner_vec hA hneU,
        coe_testIncl hBU]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show χ z * f.1 z * φ z = f.1 z * φ z
      by_cases hz : z ∈ points B
      · rw [hχ1 z (h1 hz), one_mul]
      · rw [show φ z = 0 from φ.zero_on_compl hz, mul_zero, mul_zero]
  have hp : ∀ φ, a φ - (p φ : HE U) ∈ Sᗮ := fun φ => by
    refine (Submodule.mem_orthogonal' _ _).2 fun u hu => ?_
    have hcl : IsClosed {u : HE U | ⟪a φ - (p φ : HE U), u⟫ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    refine closure_minimal ?_ hcl hu
    rintro _ ⟨f, hf, rfl⟩
    show ⟪a φ - T.starProjection (a φ), gradLin U f⟫ = 0
    have hfX : f.1 ∈ zeroSpace (points U ∩ {z | 0 < ψ z}) := hf
    obtain ⟨k1, k2⟩ := indicator_mem_zeroSpace V.isOpen hclo hfX
    let g1 : zsSub (U : Set ℂ) := ⟨(points V).indicator f.1,
      k1.1, k1.2.1, fun z hz => (k1.2.2 hz).1.1⟩
    let g2 : zsSub (U : Set ℂ) := ⟨f.1 - (points V).indicator f.1,
      k2.1, k2.2.1, fun z hz => (k2.2.2 hz).1.1⟩
    have hfg : f = g1 + g2 := Subtype.ext (add_sub_cancel _ _).symm
    have e1 : ⟪a φ - T.starProjection (a φ), gradLin U g1⟫ = 0 := by
      refine T.starProjection_inner_eq_zero _ _ (Submodule.le_topologicalClosure _ ?_)
      exact ⟨g1, ⟨k1.1, k1.2.1, fun z hz => ⟨(k1.2.2 hz).1.1, (k1.2.2 hz).2⟩⟩, rfl⟩
    have e2 : ⟪a φ, gradLin U g2⟫ = 0 := by
      show ⟪vec U (testIncl B U φ), gradLin U g2⟫ = 0
      rw [inner_vec hA hneU, coe_testIncl hBU]
      refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans (integral_zero _ _)
      show (f.1 z - (points V).indicator f.1 z) * φ z = 0
      by_cases hz : z ∈ points B
      · rw [indicator_of_mem (show z ∈ points V from hBV hz), sub_self, zero_mul]
      · rw [show φ z = 0 from φ.zero_on_compl hz, mul_zero]
    have e3 : ⟪T.starProjection (a φ), gradLin U g2⟫ = 0 := by
      have hd : Disjoint (points V) ((points U ∩ {z | 0 < ψ z}) \ points V) := disjoint_sdiff_right
      have m2 : gradLin U g2 ∈ supportedEnergy U ((points U ∩ {z | 0 < ψ z}) \ points V) :=
        Submodule.le_topologicalClosure _
          ⟨g2, ⟨k2.1, k2.2.1, fun z hz => ⟨(k2.2.2 hz).1.1, k2.2.2 hz⟩⟩, rfl⟩
      have m1 := N22_1.supportedEnergy_orthogonal (U := U) hd (T.starProjection_apply_mem (a φ))
      exact Submodule.inner_left_of_mem_orthogonal m2 m1
    rw [hfg, map_add, inner_add_right, e1, zero_add, inner_sub_left, e2, e3, sub_zero]
  let F : Test B → Fld U → ℝ := fun φ => Zp (regular U m) (testIncl B U φ)
  let G : Test B → Fld U → ℝ := fun φ =>
    (Lp.aestronglyMeasurable (X (p φ : HE U))).aemeasurable.mk _
  have hFm : ∀ φ, Measurable (F φ) := fun φ => measurable_Zp _ _
  have hGm : ∀ φ, Measurable (G φ) := fun φ => AEMeasurable.measurable_mk _
  have hGX : ∀ φ, G φ =ᵐ[μ] X (p φ : HE U) := fun φ => (AEMeasurable.ae_eq_mk _).symm
  have hac := core_abs X hG hc S (Submodule.isClosed_topologicalClosure _)
    ((mulGrad U χ hχ).comp Sᗮ.subtypeL)
    (fun v => cutoff_range_supported hneU hU hχ hχs hχK zero_le_one hχb v.1) hC hHS a ha p hp
    hFm hGm (fun φ => hX _) hGX
  let G' : Test B → Fld V → ℝ := fun φ => Zp (regular V m) (testIncl B V φ)
  have hG'm : ∀ φ, Measurable (G' φ) := fun φ => measurable_Zp _ _
  have hlaw : (μ.map fun h φ => G φ h) = ν.map fun h φ => G' φ h := by
    refine law_eq_of_comb hGm hG'm fun s c => ?_
    let Φ : Test B := ∑ i : s, c i • (i : Test B)
    have hz := (N25_2.isZeroBoundaryGFF_gffLaw hV hmV).process
    have r : (fun h : Fld V => ∑ i : s, c i * G' i h) =
        fun h => (h - regular V m) (testIncl B V Φ) := by
      funext h
      have e : testIncl B V Φ = ∑ i : s, c i • testIncl B V (i : Test B) := by
        simp only [Φ, map_sum, map_smul]
      show _ = Zp (regular V m) (testIncl B V Φ) h
      rw [e, Zp_sum]
    have eva : X (vec U (testIncl B U Φ)) = X (∑ i : s, c i • a (i : Test B)) := by
      have e : vec U (testIncl B U Φ) = ∑ i : s, c i • a (i : Test B) := by
        have e0 : testIncl B U Φ = ∑ i : s, c i • testIncl B U (i : Test B) := by
          simp only [Φ, map_sum, map_smul]
        have := map_sum (vecL hA hneU) (fun i : s => c i • testIncl B U (i : Test B)) Finset.univ
        simp only [map_smul] at this
        rw [e0]
        exact this
      rw [e]
    have eX : ∑ i : s, c i • X (p (i : Test B) : HE U) =
        X (T.starProjection (vec U (testIncl B U Φ))) := by
      have e : vec U (testIncl B U Φ) = ∑ i : s, c i • a (i : Test B) := by
        have e0 : testIncl B U Φ = ∑ i : s, c i • testIncl B U (i : Test B) := by
          simp only [Φ, map_sum, map_smul]
        have := map_sum (vecL hA hneU) (fun i : s => c i • testIncl B U (i : Test B)) Finset.univ
        simp only [map_smul] at this
        rw [e0]
        exact this
      rw [e, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul]
    set w := T.starProjection (vec U (testIncl B U Φ)) with hw
    have l : (fun h => ∑ i : s, c i * G i h) =ᵐ[μ] X w := by
      have h1 : ∀ᵐ h ∂μ, ∀ i : s, G i h = X (p (i : Test B) : HE U) h :=
        ae_all_iff.2 fun i => hGX i
      have h2 := Lp.coeFn_finsetSum Finset.univ fun i : s => c i • X (p (i : Test B) : HE U)
      have h3 : ∀ᵐ h ∂μ, ∀ i : s, (c i • X (p (i : Test B) : HE U) : Lp ℝ 2 μ) h
          = c i * X (p (i : Test B) : HE U) h :=
        ae_all_iff.2 fun i => by
          filter_upwards [Lp.coeFn_smul (c i) (X (p (i : Test B) : HE U))] with h hh
          rw [hh]; rfl
      filter_upwards [h1, h2, h3] with h k1 k2 k3
      rw [← eX, k2, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [k1 i, k3 i]
    have vU : cov[(X w : Fld U → ℝ), (X w : Fld U → ℝ); μ] = zeroGFFTestCov V Φ Φ := by
      rw [covariance_eq_inner (X w) (Lp.memLp (X w)) (hc w), Lp.toLp_coeFn, X.inner_map_map,
        real_inner_self_eq_norm_sq]
      have ev : vec U (testIncl B U Φ) = testVector (testIncl B U Φ) := by
        refine he_ext fun f => ?_
        rw [inner_vec hA hneU]
        exact (inner_zbRiesz_gradFeat hU (exists_pos_energy_zeroSpace_m7d U.isOpen hneU)
          (testIncl B U Φ) f.2).symm
      rw [hw, ev]
      exact (N25_1.norm_sq_proj_supportedEnergy hU hVU _).trans (by rw [coe_testIncl hBU])
    have vV : cov[fun h : Fld V => (h - regular V m) (testIncl B V Φ),
        fun h => (h - regular V m) (testIncl B V Φ); ν] = zeroGFFTestCov V Φ Φ := by
      rw [hz.covariance_eq, coe_testIncl hBV]
    rw [r, law_of_gauss (W := fun (_ : Unit) => (X w : Fld U → ℝ)) (hG.comp_right fun _ => w) ()
        l (hc w) vU,
      law_of_gauss (W := fun φ (h : Fld V) => (h - regular V m) φ) hz.gaussian (testIncl B V Φ)
        EventuallyEq.rfl (hz.centered _) vV]
  let τ : (Test B → ℝ) → Test B → ℝ := fun x φ => x φ + ∫ z, m z * φ z
  have hτ : Measurable τ := measurable_pi_iff.2 fun φ => (measurable_pi_apply φ).add_const _
  have hrU : Measurable (restrictField (U := U) B) := N2_3R.measurable_restrictField hBU
  have hrV : Measurable (restrictField (U := V) B) := N2_3R.measurable_restrictField hBV
  have heU : (N25_2.ev ∘ restrictField (U := U) B) = τ ∘ fun h φ => F φ h := by
    funext h φ
    show restrictField B h φ = (h (testIncl B U φ) - regular U m (testIncl B U φ)) + ∫ z, m z * φ z
    rw [N25_2.regular_apply hmU, coe_testIncl hBU, sub_add_cancel, N25_2.restrictField_eq hBU]
    rfl
  have heV : (N25_2.ev ∘ restrictField (U := V) B) = τ ∘ fun h φ => G' φ h := by
    funext h φ
    show restrictField B h φ = (h (testIncl B V φ) - regular V m (testIncl B V φ)) + ∫ z, m z * φ z
    rw [N25_2.regular_apply hmV, coe_testIncl hBV, sub_add_cancel, N25_2.restrictField_eq hBV]
    rfl
  refine N25_2.ac_of_map_ev ?_
  have hFp : Measurable fun h φ => F φ h := measurable_pi_iff.2 hFm
  have hG'p : Measurable fun h φ => G' φ h := measurable_pi_iff.2 hG'm
  rw [Measure.map_map N25_2.measurable_ev hrU, Measure.map_map N25_2.measurable_ev hrV, heU, heV,
    ← Measure.map_map hτ hFp, ← Measure.map_map hτ hG'p, ← hlaw]
  exact hac.map hτ

end IGBlueprint.Lib.PrintedIV1_10
