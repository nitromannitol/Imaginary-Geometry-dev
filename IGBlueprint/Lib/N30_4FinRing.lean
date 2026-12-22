import IGBlueprint.Lib.N30_4FinRingIso
import IGBlueprint.Lib.N30_4FinCurDefs
import IGBlueprint.Lib.N30_2BoundaryGaussian

/-!
# Node 30.4: `RingAc`

`ringAc_cutoff`: a Green field on two windows which are separated by a smooth cutoff `ψ` (one on `B`, zero on `O`, with a gradient of
compact support) is absolutely continuous with respect to the product of its laws on the two windows. The part of
the field on `O` is read from the vectors orthogonal to the energy near `B`; cutting off these vectors is Hilbert--Schmidt
(`cutoff_hilbertSchmidt`), so `core` applies. `ringAc`: the case of a ring between two circles.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N30_4FinRing
open IGBlueprint LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGerm InteractingSLE.GFF N22_1Fin QuantumZipper
  N30_2CompletedMultiplier N30_2MultiplierRiesz N30_2BoundaryHilbertSchmidt N30_2BoundaryGaussian

/-- A sharper cutoff: it vanishes near the set where `ψ` is small. -/
theorem sharpen {ψ : ℂ → ℝ} (hψ : smooth ψ) (hψK : HasCompactSupport (fderiv ℝ ψ)) :
    ∃ χ : ℂ → ℝ, smooth χ ∧ HasCompactSupport (fderiv ℝ χ) ∧ (∀ z, |χ z| ≤ 1) ∧ (∀ z, ψ z = 1 → χ z = 1) ∧
      tsupport χ ⊆ {z | 0 < ψ z} := by
  let g : ℝ → ℝ := fun x => Real.smoothTransition (3 * x - 1)
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨fun z => g (ψ z), hg.comp hψ, ?_, fun z => ?_, fun z hz => ?_, ?_⟩
  · refine hψK.mono fun z hz => ?_
    contrapose! hz
    rw [Function.notMem_support] at hz ⊢
    have h1 : HasFDerivAt ψ (0 : ℂ →L[ℝ] ℝ) z := by
      rw [← hz]; exact ((ContDiff.differentiable hψ (by simp)) z).hasFDerivAt
    have h2 : HasFDerivAt g (fderiv ℝ g (ψ z)) (ψ z) := ((hg.differentiable (by simp)) _).hasFDerivAt
    have h3 := (h2.comp z h1).fderiv
    rw [ContinuousLinearMap.comp_zero] at h3
    exact h3
  · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · exact Real.smoothTransition.one_of_one_le (by rw [hz]; norm_num)
  · have hc : IsClosed {z | 1 / 3 ≤ ψ z} := isClosed_le continuous_const hψ.continuous
    refine (closure_minimal (fun z hz => ?_) hc).trans fun z hz => ?_
    · by_contra h
      rw [mem_ofPred_eq, not_le] at h
      exact hz (Real.smoothTransition.zero_of_nonpos (by linarith))
    · have h : 1 / 3 ≤ ψ z := hz
      show 0 < ψ z
      linarith

/-- An absolute continuity of the pairings gives one of the fields. -/
theorem ac_of_ev {B O : Window} {ν₁ ν₂ : Measure (Fld B × Fld O)}
    (h : ν₁.map (Prod.map N25_2.ev N25_2.ev) ≪ ν₂.map (Prod.map N25_2.ev N25_2.ev)) : ν₁ ≪ ν₂ := by
  have hm : Measurable (Prod.map (N25_2.ev (W := B)) (N25_2.ev (W := O))) :=
    N25_2.measurable_ev.prodMap N25_2.measurable_ev
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  have e : (inferInstance : MeasurableSpace (Fld B × Fld O)) =
      MeasurableSpace.comap (Prod.map (N25_2.ev (W := B)) (N25_2.ev (W := O))) inferInstance := by
    show (MeasurableSpace.comap N25_2.ev MeasurableSpace.pi).comap Prod.fst ⊔
      (MeasurableSpace.comap N25_2.ev MeasurableSpace.pi).comap Prod.snd =
      (MeasurableSpace.pi.comap Prod.fst ⊔ MeasurableSpace.pi.comap Prod.snd).comap _
    rw [MeasurableSpace.comap_sup]
    simp only [MeasurableSpace.comap_comp]
    rfl
  have hs' : MeasurableSet[MeasurableSpace.comap (Prod.map (N25_2.ev (W := B)) (N25_2.ev (W := O))) inferInstance] s := by
    rw [← e]; exact hs
  obtain ⟨t, ht, rfl⟩ := hs'
  rw [← Measure.map_apply hm ht] at h0 ⊢
  exact h h0

variable {U W : Window} {M : Fld U} {μ : Measure (Fld U)} [IsProbabilityMeasure μ]

/-- The centred pairings with the tests of a smaller window. -/
def Zr (M : Fld U) (B : Window) (φ : Test B) (h : Fld U) : ℝ := Zp M (testIncl B U φ) h

/-- From the centred pairings to the restrictions of the field. -/
theorem ac_restrict {B O : Window} (hB : B ≤ U) (hO : O ≤ U)
    (h : μ.map (fun h => ((fun φ => Zr M B φ h : Test B → ℝ), (fun φ => Zr M O φ h : Test O → ℝ))) ≪
      (μ.map fun h φ => Zr M B φ h).prod (μ.map fun h φ => Zr M O φ h)) :
    μ.map (fun h => (restrictField B h, restrictField O h)) ≪
      (μ.map (restrictField B)).prod (μ.map (restrictField O)) := by
  have hZ : ∀ V : Window, Measurable fun (h : Fld U) (φ : Test V) => Zr M V φ h := fun V =>
    measurable_pi_iff.2 fun φ => measurable_Zp M _
  let τ : ∀ V : Window, (Test V → ℝ) → Test V → ℝ := fun V x φ => x φ + M (testIncl V U φ)
  have hτ : ∀ V, Measurable (τ V) := fun V => measurable_pi_iff.2 fun φ => (measurable_pi_apply φ).add_const _
  have hr : ∀ {V : Window}, V ≤ U → Measurable (restrictField (U := U) V) := fun hV => N2_3R.measurable_restrictField hV
  have he : ∀ {V : Window}, V ≤ U → ∀ h : Fld U, N25_2.ev (restrictField V h) = τ V fun φ => Zr M V φ h := fun {V} hV h => by
    funext φ
    show restrictField V h φ = h (testIncl V U φ) - M (testIncl V U φ) + M (testIncl V U φ)
    rw [N25_2.restrictField_eq hV, sub_add_cancel]; rfl
  have hl : ∀ {V : Window}, V ≤ U → (μ.map (restrictField V)).map N25_2.ev = (μ.map fun h φ => Zr M V φ h).map (τ V) := fun {V} hV => by
    rw [Measure.map_map N25_2.measurable_ev (hr hV), Measure.map_map (hτ V) (hZ V)]
    congr 1
    exact funext (he hV)
  have hp : ∀ {V : Window}, V ≤ U → IsProbabilityMeasure (μ.map (restrictField (U := U) V)) := fun hV =>
    (Measure.isProbabilityMeasure_map_iff (hr hV).aemeasurable).2 inferInstance
  have hq : ∀ V : Window, IsProbabilityMeasure (μ.map fun (h : Fld U) (φ : Test V) => Zr M V φ h) := fun V =>
    (Measure.isProbabilityMeasure_map_iff (hZ V).aemeasurable).2 inferInstance
  have := hp hB
  have := hp hO
  have := hq B
  have := hq O
  refine ac_of_ev ?_
  rw [← Measure.map_prod_map _ _ N25_2.measurable_ev N25_2.measurable_ev, hl hB, hl hO,
    Measure.map_prod_map _ _ (hτ B) (hτ O),
    Measure.map_map (N25_2.measurable_ev.prodMap N25_2.measurable_ev) ((hr hB).prodMk (hr hO))]
  refine (le_of_eq ?_).absolutelyContinuous.trans (h.map ((hτ B).prodMap (hτ O)))
  rw [Measure.map_map ((hτ B).prodMap (hτ O)) ((hZ B).prodMk (hZ O))]
  congr 1
  exact funext fun h => Prod.ext (he hB h) (he hO h)

/-- **Two windows separated by a smooth cutoff.** -/
theorem ringAc_cutoff (hWU : W ≤ U) (hW : ZBAdmissible W)
    (hμ : ∀ φ : Test U, ∫ h, cis (h φ) ∂μ = charGaussian (M φ) (greenCov (points W) φ φ))
    {ψ : ℂ → ℝ} (hψ : smooth ψ) (hψK : HasCompactSupport (fderiv ℝ ψ)) {B O : Window} (hB : B ≤ U) (hO : O ≤ U)
    (h1 : EqOn ψ 1 (points B)) (h0 : EqOn ψ 0 (points O)) :
    μ.map (fun h => (restrictField B h, restrictField O h)) ≪
      (μ.map (restrictField B)).prod (μ.map (restrictField O)) := by
  refine ac_restrict (M := M) hB hO ?_
  have hBm : ∀ φ : Test B, Measurable (Zr M B φ) := fun φ => measurable_Zp M _
  have hOm : ∀ φ : Test O, Measurable (Zr M O φ) := fun φ => measurable_Zp M _
  by_cases hne : (points W).Nonempty
  swap
  · -- the field is constant
    have hz : ∀ φ, Zp M φ =ᵐ[μ] 0 := Zp_empty hne hμ
    have hg : IsGaussianProcess (Zp M) μ := gp_of fun φ => ⟨0, by
      rw [Measure.map_congr (hz φ), gaussianReal_zero_var]
      exact (Measure.map_const μ (0 : ℝ)).trans (by simp)⟩
    have h2 : IsGaussianProcess (Sum.elim (Zr M B) (Zr M O)) μ := by
      have h3 : IsGaussianProcess (fun t : Test B ⊕ Test O => Zp M (Sum.elim (testIncl B U) (testIncl O U) t)) μ :=
        hg.comp_right _
      exact h3.congr fun t => by rcases t with t | t <;> exact EventuallyEq.rfl
    have h4 := h2.indepFun_of_covariance_eq_zero (fun φ => (hBm φ).aemeasurable) (fun φ => (hOm φ).aemeasurable)
      fun φ φ' => by
        unfold covariance
        rw [show ∫ x, Zr M B φ x ∂μ = 0 from (integral_congr_ae (hz _)).trans (integral_zero _ _)]
        refine (integral_congr_ae ?_).trans (integral_zero _ _)
        filter_upwards [hz (testIncl B U φ)] with x hx
        rw [show Zr M B φ x = 0 from hx]; simp
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_iff.2 hBm).aemeasurable
      (measurable_pi_iff.2 hOm).aemeasurable).1 h4]
  · have hA := anch_of_adm hW hne
    obtain ⟨X, hG, hc, hX⟩ := mu_iso hWU hA hne hμ
    obtain ⟨χ, hχ, hχK, hχb, hχ1, hχs⟩ := sharpen hψ hψK
    let V : Window := ⟨{z | 0 < ψ z}, isOpen_lt continuous_const hψ.continuous⟩
    let S := supportedEnergy W (V : Set ℂ)
    obtain ⟨C, hC, hHS⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (v : Fin m → Sᗮ), Orthonormal ℝ v →
        ∑ i, ‖((mulGrad W χ hχ).comp Sᗮ.subtypeL) (v i)‖ ^ 2 ≤ C :=
      cutoff_hilbertSchmidt (U := W) (B := V) hne hW hχ hχs hχK zero_le_one hχb
    refine core X hG hc S (Submodule.isClosed_topologicalClosure _) ((mulGrad W χ hχ).comp Sᗮ.subtypeL)
      (fun v => cutoff_range_supported hne hW hχ hχs hχK zero_le_one hχb v.1) hC hHS
      (fun φ : Test B => vec W (testIncl B U φ)) (fun φ : Test O => vec W (testIncl O U φ)) (fun φ v => ?_) (fun φ => ?_)
      hBm hOm (fun φ => hX _) (fun φ => hX _)
    · show ⟪vec W (testIncl B U φ), mulGrad W χ hχ (v : HE W)⟫ = ⟪vec W (testIncl B U φ), (v : HE W)⟫
      refine (denseRange_gradLin W).induction_on (v : HE W) ?_ fun f => ?_
      · exact isClosed_eq (continuous_const.inner (mulGrad W χ hχ).continuous) (continuous_const.inner continuous_id)
      · rw [actual_mulGrad_test hne hW hχ hχK zero_le_one hχb, inner_vec hA hne, inner_vec hA hne, coe_testIncl hB]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        show χ z * f.1 z * φ z = f.1 z * φ z
        by_cases hz : z ∈ points B
        · rw [hχ1 z (h1 hz), one_mul]
        · rw [show φ z = 0 from φ.zero_on_compl hz, mul_zero, mul_zero]
    · refine (Submodule.mem_orthogonal' _ _).2 fun u hu => ?_
      have hcl : IsClosed {u : HE W | ⟪vec W (testIncl O U φ), u⟫ = 0} :=
        isClosed_eq (continuous_const.inner continuous_id) continuous_const
      refine closure_minimal ?_ hcl hu
      rintro _ ⟨f, hf, rfl⟩
      show ⟪vec W (testIncl O U φ), gradLin W f⟫ = 0
      rw [inner_vec hA hne, coe_testIncl hO]
      refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans (integral_zero _ _)
      show f.1 z * φ z = 0
      by_cases hz : z ∈ points O
      · have h2 : z ∉ tsupport f.1 := fun h => by
          have h3 : 0 < ψ z := (hf.2.2 h).2
          rw [h0 hz] at h3
          exact lt_irrefl _ h3
        rw [image_eq_zero_of_notMem_tsupport h2, zero_mul]
      · rw [show φ z = 0 from φ.zero_on_compl hz, mul_zero]

end IGBlueprint.Lib.N30_4FinRing

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint

/-- **Two regions separated by a ring.** -/
theorem ringAc : RingAc := by
  intro U W M μ hP hWU hW hμ c s t hst B O hB hO hBs hOt
  obtain ⟨ψ, -, h1⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := ⟨Metric.ball c t, Metric.isOpen_ball⟩)
    (isCompact_closedBall c s) (Metric.closedBall_subset_ball hst)
  refine N30_4FinRing.ringAc_cutoff hWU hW hμ (ψ := ψ) ψ.contDiff (ψ.hasCompactSupport.fderiv (𝕜 := ℝ)) hB hO
    (fun z hz => h1 (hBs hz)) fun z hz => ?_
  exact image_eq_zero_of_notMem_tsupport fun h => (disjoint_left.1 hOt hz) (ψ.tsupport_subset h)

end IGBlueprint.Lib.N30_4Fin
