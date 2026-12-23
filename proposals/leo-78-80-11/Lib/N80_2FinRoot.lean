import IGBlueprint.Lib.N80_2FinLaw
import IGBlueprint.Lib.N79_1Standard

/-!
# Node 80.2: the conditional law, and the node from the three pieces

The proofs are those of the other group (`80.2/Root80_2.lean`), with their names; what the four files repeat stands once, in `N80_2FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root802

open QuantumZipper LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
  IGBlueprint.Lib.N76_1CircleRead IGBlueprint.Lib.N76_1CircleIndex IGBlueprint.Lib.N76_1ZeroWidth
  IGBlueprint.Lib.N76_1CoupledProbe IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1PushedTest
  IGBlueprint.Lib.N76_1TargetSmooth IGBlueprint.Lib.N76_1SourceMixture IGBlueprint.Lib.N76_1TargetDensity
  IGBlueprint.Lib.N76_1BumpScale IGBlueprint.Lib.N76_1Fin

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology

/-! ### The records are standard Borel -/


set_option synthInstance.maxSize 1000 in
theorem outer_standard : StandardBorelSpace OuterObservation := by
  have : StandardBorelSpace Marks := Lib.N79_1Std.list_standard (α := ℝ × ℝ)
  exact Lib.N79_1Std.standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

set_option synthInstance.maxSize 1000 in
theorem cut_standard : StandardBorelSpace AnnularCut := by
  have : StandardBorelSpace OuterObservation := outer_standard
  exact Lib.N79_1Std.standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

/-! ### The conditional law -/

theorem disint {W : Window} (μ : Measure (Fld W)) (F : Fld W → AnnularCut)
    (R : AnnularCut → Measure (Fld W) → Prop) (h : Conditional μ F id R) :
    ∃ κ : Kernel AnnularCut (Fld W), IsMarkovKernel κ ∧ (∀ᵐ J ∂μ.map F, R J (κ J)) ∧
      (∀ᵐ x ∂μ, R (F x) (κ (F x))) ∧ κ ∘ₘ μ.map F = μ ∧
      ∀ A B, MeasurableSet A → MeasurableSet B →
        μ {x | F x ∈ A ∧ x ∈ B} = ∫⁻ J in A, κ J B ∂μ.map F := by
  obtain ⟨K, ⟨hF, -, hK, hprob, heq⟩, hR⟩ := h
  let K' := hK.mk K
  have hK' : Measurable K' := hK.measurable_mk
  let G : AnnularCut → Measure (Fld W) := fun J =>
    if K' J univ = 1 then K' J else Measure.dirac 0
  have hG : Measurable G := Measurable.ite
    ((Measure.measurable_coe MeasurableSet.univ).comp hK' (measurableSet_singleton 1))
    hK' measurable_const
  let κ : Kernel AnnularCut (Fld W) := ⟨G, hG⟩
  have hκ : IsMarkovKernel κ := ⟨fun J => by
    show IsProbabilityMeasure (G J)
    by_cases hJ : K' J univ = 1
    · rw [show G J = K' J from if_pos hJ]; exact ⟨hJ⟩
    · rw [show G J = Measure.dirac 0 from if_neg hJ]; infer_instance⟩
  have hae : ∀ᵐ J ∂μ.map F, κ J = K J := by
    filter_upwards [hK.ae_eq_mk, hprob] with J h1 h2
    have h3 : K' J univ = 1 := by
      show (hK.mk K) J univ = 1
      rw [← h1]; exact h2.measure_univ
    show G J = K J
    rw [show G J = K' J from if_pos h3]
    exact h1.symm
  have hR' : ∀ᵐ J ∂μ.map F, R J (κ J) := by
    filter_upwards [hae, hR] with J h1 h2
    rw [h1]; exact h2
  have joint : ∀ A B, MeasurableSet A → MeasurableSet B →
      μ {x | F x ∈ A ∧ x ∈ B} = ∫⁻ J in A, κ J B ∂μ.map F := by
    intro A B hA hB
    have h1 : (μ.map F).restrict A = (μ.restrict (F ⁻¹' A)).map F :=
      Measure.restrict_map_of_aemeasurable hF hA
    have h2 : AEMeasurable (fun J => K J B) ((μ.map F).restrict A) :=
      ((Measure.measurable_coe hB).comp_aemeasurable hK).restrict
    rw [lintegral_congr_ae (show (fun J => κ J B) =ᵐ[(μ.map F).restrict A] fun J => K J B from
      ae_restrict_of_ae (hae.mono fun J h => by simp only [h]))]
    refine (heq A B hA hB).trans ?_
    rw [h1] at h2 ⊢
    exact (lintegral_map' h2 hF.restrict).symm
  refine ⟨κ, hκ, hR', ae_of_ae_map hF hR', ?_, joint⟩
  ext B hB
  rw [Measure.bind_apply hB κ.aemeasurable,
    lintegral_congr_ae (show (fun J => κ J B) =ᵐ[μ.map F] fun J => K J B from
      hae.mono fun J h => by simp only [h]),
    lintegral_map' (show AEMeasurable (fun J => K J B) (μ.map F) from
      (Measure.measurable_coe hB).comp_aemeasurable hK) hF]
  have := heq univ B MeasurableSet.univ hB
  simpa using this.symm

/-- What holds for almost every value `F x` holds for almost every point under the law of `F`,
whether or not it is a measurable property: the space of values is countably separated and `F` has
a disintegration. -/
theorem ae_of_disint {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [Nonempty X] (μ : Measure Ω) (F : Ω → X)
    (hF : AEMeasurable F μ) (κ : Kernel X Ω) [IsMarkovKernel κ]
    (joint : ∀ A B, MeasurableSet A → MeasurableSet B →
      μ {x | F x ∈ A ∧ x ∈ B} = ∫⁻ J in A, κ J B ∂μ.map F)
    (Q : X → Prop) (hQ : ∀ᵐ x ∂μ, Q (F x)) : ∀ᵐ J ∂μ.map F, Q J := by
  obtain ⟨S, hS, hsep⟩ := exists_seq_separating X MeasurableSet.empty univ
  set G := hF.mk F with hGdef
  have hG : Measurable G := hF.measurable_mk
  have hFG : F =ᵐ[μ] G := hF.ae_eq_mk
  have joint' : ∀ A B, MeasurableSet A → MeasurableSet B →
      μ (G ⁻¹' A ∩ B) = ∫⁻ J in A, κ J B ∂μ.map F := by
    intro A B hA hB
    rw [← joint A B hA hB]
    refine measure_congr (hFG.mono fun x hx => propext ?_)
    change (G x ∈ A ∧ x ∈ B) ↔ (F x ∈ A ∧ x ∈ B)
    rw [hx]
  have zero : ∀ A, MeasurableSet A → ∀ᵐ J ∂μ.map F, J ∈ A → κ J (G ⁻¹' Aᶜ) = 0 := by
    intro A hA
    have h1 := joint' A (G ⁻¹' Aᶜ) hA (hG hA.compl)
    rw [← preimage_inter, inter_compl_self, preimage_empty, measure_empty] at h1
    exact (ae_restrict_iff' hA).1
      ((lintegral_eq_zero_iff (κ.measurable_coe (hG hA.compl))).1 h1.symm)
  have h1 : ∀ᵐ J ∂μ.map F, ∀ n, ∀ᵐ x ∂κ J, (G x ∈ S n ↔ J ∈ S n) := by
    refine ae_all_iff.2 fun n => ?_
    filter_upwards [zero _ (hS n), zero _ (hS n).compl] with J ha hb
    by_cases hJ : J ∈ S n
    · exact (measure_eq_zero_iff_ae_notMem.1 (ha hJ)).mono fun x hx =>
        iff_of_true (not_not.1 hx) hJ
    · exact (measure_eq_zero_iff_ae_notMem.1 (hb hJ)).mono fun x hx =>
        iff_of_false (fun h => hx (fun h' => h' h)) hJ
  have hbad : ∀ᵐ x ∂μ, Q (F x) ∧ F x = G x := hQ.and hFG
  set T := toMeasurable μ {x | ¬ (Q (F x) ∧ F x = G x)} with hTdef
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hT0 : μ T = 0 := by rw [hTdef, measure_toMeasurable]; exact ae_iff.1 hbad
  have h2 : ∀ᵐ J ∂μ.map F, κ J T = 0 := by
    have h := joint' univ T MeasurableSet.univ hT
    rw [preimage_univ, univ_inter, hT0, Measure.restrict_univ] at h
    exact (lintegral_eq_zero_iff (κ.measurable_coe hT)).1 h.symm
  filter_upwards [h1, h2] with J hJ hJT
  have h3 : ∀ᵐ x ∂κ J, G x = J ∧ x ∉ T := by
    filter_upwards [ae_all_iff.2 hJ, measure_eq_zero_iff_ae_notMem.1 hJT] with x hx hxT
    exact ⟨hsep _ (mem_univ _) _ (mem_univ _) hx, hxT⟩
  obtain ⟨x, hxG, hxT⟩ := h3.exists
  have h4 : Q (F x) ∧ F x = G x := by
    by_contra h
    exact hxT (subset_toMeasurable _ _ h)
  rw [h4.2, hxG] at h4
  exact h4.1

theorem transfer (hConv : PieceConv) (hMean : PieceMean) (hVar : PieceVar) (p : PairParameters)
    (hp : p.good) {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) (hm : J.outer.matched p)
    (ho : J.outer = I.outer) (hpre : I.stub.StrictPrefix J.stub) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (htI : testCircle I a) (htJ : testCircle J a) (ρ : Measure (Fld I.window))
    (hρ : HasLawOn ρ (restrictField J.window) (J.gaussian p)) :
    ρ.map (fixedCircle p I a) = gaussianReal (Real.log a⁻¹ * J.slope p)
        (Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus).toNNReal ∧
      0 ≤ Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus := by
  obtain ⟨-, h1, h2⟩ := fixed_law hConv hMean hVar p hp J hJ hm ha htJ
  have e : fixedCircle p I a = fixedCircle p J a ∘ restrictField J.window :=
    funext fun h => fixed_restrict p hI hJ ho (region_sub ho hpre) ha htI htJ h
  refine ⟨?_, h2⟩
  rw [e, ← AEMeasurable.map_map_of_aemeasurable (meas_fixed p J hJ a).aemeasurable hρ.1, hρ.2, h1]

theorem lintegral_sq (m : ℝ) (v : ℝ≥0) (c : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((x - c)^2) ∂gaussianReal m v = ENNReal.ofReal (v + (m - c)^2) := by
  have hL : MemLp (fun x : ℝ => x - c) 2 (gaussianReal m v) :=
    (memLp_id_gaussianReal' 2 (by simp)).sub (memLp_const c)
  rw [← ofReal_integral_eq_lintegral_ofReal hL.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  congr 1
  have h1 := variance_eq_sub hL
  have h2 : Var[fun x : ℝ => x - c; gaussianReal m v] = v := by
    rw [variance_sub_const (by fun_prop)]
    exact variance_id_gaussianReal
  have h3 : ∫ x, x - c ∂gaussianReal m v = m - c := by
    have hi : Integrable (fun x : ℝ => x) (gaussianReal m v) :=
      (memLp_id_gaussianReal 1).integrable (by simp)
    rw [integral_sub hi (integrable_const c), integral_id_gaussianReal]
    simp
  rw [h2, h3] at h1
  simp only [Pi.pow_apply] at h1
  linarith

/-! ### The root -/

theorem n80_2_root (h791 : T79_1) (_h801 : T80_1) (hConv : PieceConv) (hMean : PieceMean)
    (hVar : PieceVar) : T80_2 := by
  intro p hp M _ hM a ha
  show ∃ s₀ > Real.log a⁻¹, ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
    s₀ ≤ I.modulus → testCircle I a →
    NormalAt ((I.gaussian p).map (fixedCircle p I a))
      (Real.log a⁻¹ * I.slope p) (Real.log a⁻¹-(Real.log a⁻¹)^2/I.modulus) ∧
    (∀ s ∈ Ioo s₀ I.modulus,
      (∀ᵐ J ∂I.growthLaw p s, testCircle J a ∧ J.separated) →
      NormalAt ((I.growthLaw p s).map (fun J => J.slope p-I.slope p)) 0
        (s⁻¹-I.modulus⁻¹)) ∧
    ∀ F : Fld I.window → AnnularCut, AEMeasurable F (I.gaussian p) →
      (∀ᵐ h ∂I.gaussian p, I.grownIn p h (F h).modulus (F h) ∧
        (F h).modulus ∈ Icc (I.modulus-2) I.modulus ∧ testCircle (F h) a) →
      Conditional (I.gaussian p) F id
        (fun J R => HasLawOn R (restrictField J.window) (J.gaussian p)) →
      2 < I.modulus →
      (∫ h, ((F h).slope p-I.slope p)^2 ∂I.gaussian p) ≤
        (I.modulus-2)⁻¹-I.modulus⁻¹
  set L := Real.log a⁻¹ with hLdef
  have hL : 0 < L := Real.log_pos ((one_lt_inv₀ ha.1).2 ha.2)
  refine ⟨L + 3, by linarith, fun I hI hsep hIM hs₀ htI => ?_⟩
  have hmI : I.outer.matched p := hIM ▸ hM
  obtain ⟨hPI, hlawI, hvI⟩ := fixed_law hConv hMean hVar p hp I hI hmI ha htI
  rw [← hLdef] at hlawI hvI
  have hZm : Measurable (fixedCircle p I a) := meas_fixed p I hI a
  set Z := fixedCircle p I a with hZ
  set μ := I.gaussian p with hμ
  set S := I.modulus with hS
  set cI := I.slope p with hcI
  refine ⟨?_, ?_, ?_⟩
  · rw [hlawI]
    refine ⟨inferInstance, hvI, fun t => ?_⟩
    rw [integral_cis hvI]
    unfold charGaussian
    congr 1
    push_cast
    ring
  · intro s hs hae
    have hsS : s ∈ Ioo 0 S := ⟨by linarith [hs.1], hs.2⟩
    have hs0 : 0 < s := hsS.1
    obtain ⟨-, -, -, -, -, -, -, hg⟩ := h791 p I hp hI hsep hmI
    obtain ⟨hgrows, -, -⟩ := hg s hsS
    obtain ⟨hFm, hin, hcond⟩ := hgrows
    set F := I.unselectedGrowth p s with hFdef
    have hν : I.growthLaw p s = μ.map F := rfl
    rw [hν] at hae ⊢
    haveI : IsProbabilityMeasure (μ.map F) := (Measure.isProbabilityMeasure_map_iff hFm).2 inferInstance
    obtain ⟨κ, hκ, hR, -, hcomp, joint⟩ := disint μ F _ hcond
    have hG : ∀ᵐ J ∂μ.map F,
        J.marked ∧ J.outer = I.outer ∧ J.modulus = s ∧ I.stub.StrictPrefix J.stub := by
      have : StandardBorelSpace AnnularCut := cut_standard
      have : Nonempty AnnularCut := ⟨I⟩
      exact ae_of_disint μ F hFm κ joint
        (fun J => J.marked ∧ J.outer = I.outer ∧ J.modulus = s ∧ I.stub.StrictPrefix J.stub)
        (hin.mono fun h ⟨_, _, hA⟩ => ⟨hA.2.1, hA.1, hA.2.2.1, hA.2.2.2.2.1⟩)
    set vs := L - L^2/s with hvs
    have hlaw : ∀ᵐ J ∂μ.map F, (κ J).map Z = gaussianReal (L * J.slope p) vs.toNNReal ∧ 0 ≤ vs := by
      filter_upwards [hG, hae, hR] with J hJ hJa hJR
      obtain ⟨hJm, ho, hmod, hpre⟩ := hJ
      have := transfer hConv hMean hVar p hp hI hJm (ho ▸ hmI) ho hpre ha htI hJa.1 (κ J) hJR.1
      rw [hmod] at this
      exact this
    have hvs0 : 0 ≤ vs := by
      haveI : (ae (μ.map F)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
      obtain ⟨J, hJ⟩ := hlaw.exists
      exact hJ.2
    let mk : AnnularCut → ℝ := fun J => ∫ h, Z h ∂κ J
    have hmk : Measurable mk := (hZm.stronglyMeasurable.integral_kernel (κ := κ)).measurable
    have hslope : (fun J : AnnularCut => J.slope p - cI) =ᵐ[μ.map F] fun J => mk J / L - cI := by
      filter_upwards [hlaw] with J hJ
      have : mk J = L * J.slope p := by
        show ∫ h, Z h ∂κ J = _
        rw [← integral_map (f := fun x : ℝ => x) hZm.aemeasurable (by fun_prop), hJ.1,
          integral_id_gaussianReal]
      rw [this, mul_div_cancel_left₀ _ hL.ne']
    have hg' : AEMeasurable (fun J : AnnularCut => J.slope p - cI) (μ.map F) :=
      ((hmk.div_const L).sub_const cI).aemeasurable.congr hslope.symm
    refine ⟨(Measure.isProbabilityMeasure_map_iff hg').2 inferInstance, sub_nonneg.2 (inv_anti₀ hs0 hs.2.le), fun t => ?_⟩
    have hcis : Continuous fun x : ℝ => cis (t * x) := by unfold cis; fun_prop
    rw [integral_map hg' hcis.aestronglyMeasurable]
    set u := t / L with hu
    have huL : u * L = t := div_mul_cancel₀ _ hL.ne'
    have hcis' : Continuous fun x : ℝ => cis (u * x) := by unfold cis; fun_prop
    have h1 : ∫ h, cis (u * Z h) ∂μ = ∫ J, ∫ h, cis (u * Z h) ∂κ J ∂μ.map F := by
      have hi : Integrable (fun h => cis (u * Z h)) (κ ∘ₘ μ.map F) := by
        rw [hcomp]
        refine Integrable.of_bound (hcis'.measurable.comp hZm).aestronglyMeasurable 1
          (ae_of_all _ fun h => ?_)
        simp only [cis, Complex.norm_exp_ofReal_mul_I, le_refl]
      conv_lhs => rw [← hcomp]
      rw [Measure.comp_eq_comp_const_apply] at hi ⊢
      rw [Kernel.integral_comp hi]
      rfl
    have h2 : ∫ h, cis (u * Z h) ∂μ =
        Complex.exp (u * (L * cI : ℝ) * Complex.I - (L - L^2/S : ℝ) * u^2 / 2) := by
      rw [← integral_map (f := fun x : ℝ => cis (u * x)) hZm.aemeasurable hcis'.aestronglyMeasurable,
        hlawI, integral_cis hvI]
    have h3 : ∫ J, ∫ h, cis (u * Z h) ∂κ J ∂μ.map F =
        (∫ J, cis (t * (J.slope p - cI)) ∂μ.map F) *
          Complex.exp (u * (L * cI : ℝ) * Complex.I - (vs:ℂ) * u^2 / 2) := by
      rw [← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [hlaw] with J hJ
      rw [← integral_map (f := fun x : ℝ => cis (u * x)) hZm.aemeasurable hcis'.aestronglyMeasurable,
        hJ.1, integral_cis hvs0]
      unfold cis
      rw [← Complex.exp_add]
      congr 1
      rw [← huL]
      push_cast
      ring
    have h4 := h2.symm.trans (h1.trans h3)
    have h5 : Complex.exp (u * (L * cI : ℝ) * Complex.I - (L - L^2/S : ℝ) * u^2 / 2) =
        charGaussian (t * 0) (t^2 * (s⁻¹ - S⁻¹)) *
          Complex.exp (u * (L * cI : ℝ) * Complex.I - (vs:ℂ) * u^2 / 2) := by
      unfold charGaussian
      rw [← Complex.exp_add]
      congr 1
      rw [← huL, hvs]
      have hLc : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      push_cast
      ring
    exact (mul_right_cancel₀ (Complex.exp_ne_zero _) (h5.symm.trans h4)).symm
  · intro F hFm hin hcond h2S
    obtain ⟨κ, hκ, -, hR, hcomp, -⟩ := disint μ F _ hcond
    have hlaw : ∀ᵐ h ∂μ, (κ (F h)).map Z = gaussianReal (L * (F h).slope p)
          (L - L^2/(F h).modulus).toNNReal ∧ 0 ≤ L - L^2/(F h).modulus ∧ S - 2 ≤ (F h).modulus := by
      filter_upwards [hin, hR] with h hh hR
      obtain ⟨⟨_, _, hA⟩, hmod, htJ⟩ := hh
      have := transfer hConv hMean hVar p hp hI hA.2.1 (hA.1 ▸ hmI) hA.1 hA.2.2.2.2.1 ha htI htJ
        (κ (F h)) hR
      exact ⟨this.1, this.2, hmod.1⟩
    let mk : AnnularCut → ℝ := fun J => ∫ h, Z h ∂κ J
    have hmk : Measurable mk := (hZm.stronglyMeasurable.integral_kernel (κ := κ)).measurable
    have hslope : (fun h => (F h).slope p - cI) =ᵐ[μ] fun h => mk (F h) / L - cI := by
      filter_upwards [hlaw] with h hh
      have : mk (F h) = L * (F h).slope p := by
        show ∫ x, Z x ∂κ (F h) = _
        rw [← integral_map (f := fun x : ℝ => x) hZm.aemeasurable (by fun_prop), hh.1,
          integral_id_gaussianReal]
      rw [this, mul_div_cancel_left₀ _ hL.ne']
    have hdm : AEMeasurable (fun h => (F h).slope p - cI) μ :=
      (((hmk.comp_aemeasurable hFm).div_const L).sub_const cI).congr hslope.symm
    have hS2 : L + 1 ≤ S - 2 := by linarith
    have hS2pos : 0 < S - 2 := by linarith
    set w := L - L^2/(S-2) with hw
    have hw0 : 0 ≤ w := by
      rw [hw, sub_nonneg, div_le_iff₀ hS2pos, sq]
      exact mul_le_mul_of_nonneg_left (by linarith) hL.le
    set B := (S-2)⁻¹ - S⁻¹ with hB
    have hB0 : 0 ≤ B := sub_nonneg.2 (inv_anti₀ hS2pos (by linarith))
    have hvS : L - L^2/S = w + L^2 * B := by rw [hw, hB]; ring
    let q : AnnularCut → ℝ≥0∞ := fun J => ∫⁻ h, ENNReal.ofReal ((Z h - L * cI)^2) ∂κ J
    have hsq : Measurable fun h => ENNReal.ofReal ((Z h - L * cI)^2) :=
      ((hZm.sub_const _).pow_const 2).ennreal_ofReal
    have hq : Measurable q := hsq.lintegral_kernel
    have htot : ∫⁻ h, q (F h) ∂μ = ENNReal.ofReal (L - L^2/S) := by
      rw [← lintegral_map' hq.aemeasurable hFm]
      show ∫⁻ J, ∫⁻ h, ENNReal.ofReal ((Z h - L * cI)^2) ∂κ J ∂μ.map F = _
      rw [← Measure.lintegral_bind κ.aemeasurable hsq.aemeasurable, hcomp,
        ← lintegral_map (f := fun x : ℝ => ENNReal.ofReal ((x - L * cI)^2)) (by fun_prop) hZm, hlawI,
        lintegral_sq, Real.coe_toNNReal _ hvI, sub_self, zero_pow two_ne_zero, add_zero]
    have hlow : ∀ᵐ h ∂μ, ENNReal.ofReal w +
        ENNReal.ofReal (L^2) * ENNReal.ofReal (((F h).slope p - cI)^2) ≤ q (F h) := by
      filter_upwards [hlaw] with h hh
      have e : q (F h) = ENNReal.ofReal
          ((L - L^2/(F h).modulus) + (L * (F h).slope p - L * cI)^2) := by
        show ∫⁻ x, ENNReal.ofReal ((Z x - L * cI)^2) ∂κ (F h) = _
        rw [← lintegral_map (f := fun y : ℝ => ENNReal.ofReal ((y - L * cI)^2)) (by fun_prop) hZm,
          hh.1, lintegral_sq, Real.coe_toNNReal _ hh.2.1]
      rw [e, ← ENNReal.ofReal_mul (sq_nonneg L), ← ENNReal.ofReal_add hw0 (by positivity)]
      refine ENNReal.ofReal_le_ofReal (add_le_add ?_ (le_of_eq (by ring)))
      rw [hw]
      exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg L) hS2pos hh.2.2) _
    have hmain := lintegral_mono_ae hlow
    rw [htot, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hvS,
      ENNReal.ofReal_add hw0 (mul_nonneg (sq_nonneg L) hB0),
      ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (sq_nonneg L),
      ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (pow_pos hL 2)).ne' ENNReal.ofReal_ne_top] at hmain
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (hdm.pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hmain

end IGBlueprint.Root802
