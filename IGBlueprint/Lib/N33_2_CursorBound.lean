import IGBlueprint.S33VisitsData
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N33_2_RawLag
import IGBlueprint.Lib.N33_2_KeepLag
import IGBlueprint.Lib.N33_2_FiniteGaussian
import LQGMetric.Field.ZeroBoundaryVar
import InteractingSLE.GFF.Markov

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 21: the one-cursor lower bound for the lagged conditional character. -/

namespace IGBlueprint.Lib.N33_2

/-- The variance of a test supported in a smaller window is smaller there. -/
theorem greenCov_window_mono {U V W : Window} (hu : Greenian U) (hVU : V ≤ U) (hWV : W ≤ V)
    (φ : Test U) (hφ : tsupport φ ⊆ points W) :
    greenCov (points W) φ φ ≤ greenCov (points V) φ φ := by
  have hV := InteractingSLE.GFF.zbAdmissible_mono hVU hu.2
  have hW := InteractingSLE.GFF.zbAdmissible_mono (hWV.trans hVU) hu.2
  let fV : Test V := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ.trans hWV⟩
  let fW : Test W := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  change QuantumZipper.zeroGFFTestCov (W : Set ℂ) fW fW
    ≤ QuantumZipper.zeroGFFTestCov (V : Set ℂ) fV fV
  refine (ENNReal.ofReal_le_ofReal_iff (LQGMetric.zeroGFFTestCov_self_nonneg hV fV)).1 ?_
  rw [LQGMetric.ofReal_zeroGFFTestCov_self hW fW, LQGMetric.ofReal_zeroGFFTestCov_self hV fV]
  refine iSup₂_le fun f hf => ?_
  have hfW : tsupport f ⊆ (W : Set ℂ) := hf.1.2.2
  have hE : ∀ D : Set ℂ, tsupport f ⊆ D → QuantumZipper.dirichletEnergyOn D f
      = (2 * Real.pi)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
    intro D hD
    unfold QuantumZipper.dirichletEnergyOn
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ fun h => hz (hD h), norm_zero]
    ring
  have hEq : QuantumZipper.dirichletEnergyOn (V : Set ℂ) f
      = QuantumZipper.dirichletEnergyOn (W : Set ℂ) f := by
    rw [hE _ (hfW.trans hWV), hE _ hfW]
  refine le_iSup₂_of_le f ⟨⟨hf.1.1, hf.1.2.1, hfW.trans hWV⟩, hEq ▸ hf.2⟩ ?_
  rw [hEq]
  exact le_of_eq rfl

theorem CursorBound {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (U : Window) (P : Measure Ω) [IsProbabilityMeasure P] (e : Visits Ω Y) (he : e.valid U P)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F) (S : Ω → ℝ≥0∞)
    (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) (m : ℂ → ℝ) (h : Ω → Fld U) (hh : GFF P h m) (ht : e.tested P h m) (hu : Greenian U) (hr : Recorded P hs.measurableSpace (e.atTime S)) (hk : ∀ j, ∃ g : ℝ≥0 × Y → Y, Measurable g ∧ ∀ᵐ x ∂P, ∀ t : ℝ≥0, e.cursor j x ≤ (t:ℝ≥0∞) →
      g (t,e.record t x) = e.record (e.cursor j x).toNNReal x) (hv : ∀ j, let T := e.cursor j
      let Q := P.restrict {x | T x < e.T x}
      let G := readSigma Q (e.raw T)
      ∀ φ : Test U, ∃ f : Ω → ℝ, Measurable[G] f ∧ ∀ᵐ x ∂Q,
        tsupport φ ⊆ points (e.atTime T x) →
        condExp G Q (fun y => cis (h y φ)) x = charGaussian (f x) (greenCov (points (e.atTime T x)) φ φ)) (d : ℝ≥0) (hd : 0 < d) (L : MeasurableSpace Ω)
    (hL : ∀ D : Set Ω, MeasurableSet[L] D ↔ MeasurableSet[mΩ] D ∧
      ∀ t : ℝ≥0, MeasurableSet[F (t+d)] (D ∩ {x | S x ≤ (t : ℝ≥0∞)})) (φ : Test U) (N j : ℕ) (hj : j < N) :
    let D := {x | (S x < e.cursor j x ∧ e.cursor j x < e.T x ∧
       (∀ i < N, S x < e.cursor i x → e.cursor j x ≤ e.cursor i x) ∧
       (∀ i < j, e.cursor i x ≠ e.cursor j x)) ∧ e.cursor j x < S x + (d : ℝ≥0∞) ∧
        tsupport φ ⊆ points (e.atTime (e.cursor j) x)}
    (∫ x in D, Real.exp (-greenCov (points (e.atTime S x)) φ φ) ∂P) ≤
      ∫ x in D, ‖condExp L P (fun y => cis (h y φ)) x‖ ^ 2 ∂P := by
  letI : MeasurableSpace Ω := mΩ
  intro D
  set T := e.cursor j with hT
  set A : Set Ω := {x | T x < e.T x} with hA
  set Q := P.restrict A with hQ
  obtain ⟨G, hGdef⟩ : ∃ G : @id Type (MeasurableSpace Ω), G = readSigma Q (e.raw T) := ⟨_, rfl⟩
  have hGm : @LE.le (MeasurableSpace Ω) _ G mΩ := by
    rw [show (G : MeasurableSpace Ω) = _ from hGdef]
    exact MeasurableSpace.generateFrom_le fun _ hA => hA.1
  have hraw : AEMeasurable (e.raw T) P := he.1.2.2.2.1 j
  -- an ambient version of the lagged winner event, readable at the cursor
  obtain ⟨B, ⟨B₀, hB₀, hBB⟩, hae⟩ := RawLag U P e he F hf S hs hl d hd N j hj (tsupport φ)
    φ.hasCompactSupport
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : Set Ω, D₁ = hraw.mk _ ⁻¹' B₀ := ⟨_, rfl⟩
  have hD₁m : MeasurableSet D₁ := hD₁ ▸ hraw.measurable_mk hB₀
  have hBD₁ : ∀ᵐ x ∂P, x ∈ B ↔ x ∈ D₁ := by
    refine hraw.ae_eq_mk.mono fun x hx => ?_
    rw [← hBB, hD₁, mem_preimage, mem_preimage, hx]
  have hDD₁ : ∀ᵐ x ∂P, x ∈ D ↔ x ∈ D₁ := by
    filter_upwards [hae, hBD₁] with x h1 h2
    exact h1.trans h2
  have hDeq : D =ᵐ[P] D₁ := eventuallyEq_set.2 hDD₁
  have hD₁G : MeasurableSet[G] D₁ := by
    rw [show (G : MeasurableSpace Ω) = _ from hGdef]
    refine MeasurableSpace.measurableSet_generateFrom ⟨hD₁m, B, ⟨B₀, hB₀, hBB⟩, ?_⟩
    exact (ae_restrict_of_ae hBD₁).mono fun x hx => hx.symm
  -- the conditional character at the cursor
  set Yc : Ω → ℂ := fun y => cis (h y φ) with hYc
  have hYm : Measurable Yc :=
    continuous_cis.measurable.comp ((N25_2.measurable_eval φ).comp hh.2.1)
  have hYn : ∀ x, ‖Yc x‖ = 1 := fun x => norm_cis _
  have hYiP : Integrable Yc P :=
    Integrable.of_bound hYm.aestronglyMeasurable 1 (.of_forall fun x => (hYn x).le)
  have hYiQ : Integrable Yc Q :=
    Integrable.of_bound hYm.aestronglyMeasurable 1 (.of_forall fun x => (hYn x).le)
  set Z : Ω → ℂ := Q[Yc|G] with hZ
  have hZm : StronglyMeasurable[G] Z := stronglyMeasurable_condExp
  have hZma : StronglyMeasurable Z := hZm.mono hGm
  obtain ⟨g, hg⟩ : ∃ g : Ω → ℂ, g = D₁.indicator Z := ⟨_, rfl⟩
  have hgG : StronglyMeasurable[G] g := hg ▸ hZm.indicator hD₁G
  have hgm : Measurable g := (hgG.mono hGm).measurable
  have hZb : ∀ᵐ x ∂Q, ‖Z x‖ ≤ 1 :=
    ae_bdd_norm_condExp_of_ae_bdd_norm (m := G) (.of_forall fun x => (hYn x).le)
  have hDA : D ⊆ A := fun x hx => hx.1.2.1
  have hD₁A : ∀ᵐ x ∂P, x ∈ D₁ → x ∈ A := hDD₁.mono fun x hx h => hDA (hx.2 h)
  have hgb : ∀ᵐ x ∂P, ‖g x‖ ≤ 1 := by
    filter_upwards [ae_imp_of_ae_restrict hZb, hD₁A] with x h1 h2
    rw [hg]
    by_cases hx : x ∈ D₁
    · rw [indicator_of_mem hx]; exact h1 (h2 hx)
    · rw [indicator_of_notMem hx, norm_zero]; exact zero_le_one
  -- `g` is measurable for the lagged field
  have hLm : L ≤ mΩ := fun s hsL => ((hL s).1 hsL).1
  have hLknown : ∀ s : Set Ω, MeasurableSet[mΩ] s → Known P L s → MeasurableSet[L] s := by
    intro s hsm ⟨b, hb, hab⟩
    refine (hL s).2 ⟨hsm, fun t => ?_⟩
    have h1 := ((hL b).1 hb).2 t
    have hst : MeasurableSet[mΩ] (s ∩ {x | S x ≤ (t : ℝ≥0∞)}) :=
      hsm.inter (F.le t _ (hs t))
    refine (hf (t+d) _).2 ⟨hst, fun u hu' => ?_⟩
    obtain ⟨c, hc, hbc⟩ := ((hf (t+d) _).1 h1).2 u hu'
    refine ⟨c, hc, ?_⟩
    filter_upwards [hab, hbc] with x h2 h3
    exact Iff.trans (and_congr_left fun _ => h2) h3
  have hkeep : ∀ s : Set ℂ, MeasurableSet s → MeasurableSet[L] (D₁ ∩ Z ⁻¹' s) := by
    intro s hsm
    have hmem : MeasurableSet[G] (D₁ ∩ Z ⁻¹' s) := hD₁G.inter (hZm.measurable hsm)
    have hK := KeepLag U P e he F hf S hs hl hk d hd L hL N j hj (tsupport φ)
      φ.hasCompactSupport (D₁ ∩ Z ⁻¹' s)
      (by rw [show (G : MeasurableSpace Ω) = _ from hGdef] at hmem; exact hmem)
    refine hLknown _ (hGm _ hmem) (known_ae hK ?_)
    filter_upwards [hDD₁] with x hx
    change x ∈ D₁ ∩ Z ⁻¹' s ↔ (x ∈ D₁ ∩ Z ⁻¹' s ∧ x ∈ D)
    exact ⟨fun h => ⟨h, hx.2 h.1⟩, fun h => h.1⟩
  have hD₁L : MeasurableSet[L] D₁ := by
    have := hkeep univ MeasurableSet.univ
    rwa [preimage_univ, inter_univ] at this
  have hgL : Measurable[L] g := by
    intro s hsm
    have e1 : g ⁻¹' s = (D₁ ∩ Z ⁻¹' s) ∪ (D₁ᶜ ∩ {_x | (0 : ℂ) ∈ s}) := by
      ext x
      rw [hg]
      by_cases hx : x ∈ D₁
      · simp [hx]
      · simp [hx]
    rw [e1]
    refine (hkeep s hsm).union (hD₁L.compl.inter ?_)
    exact @MeasurableSet.const Ω L _
  -- the two pairings
  set c : Ω → ℂ := fun x => (starRingEnd ℂ) (g x) with hc
  have hcG : StronglyMeasurable[G] c := Complex.continuous_conj.comp_stronglyMeasurable hgG
  have hcL : StronglyMeasurable[L] c :=
    Complex.continuous_conj.comp_stronglyMeasurable hgL.stronglyMeasurable
  have hcb : ∀ᵐ x ∂P, ‖c x‖ ≤ 1 := hgb.mono fun x hx => by
    simpa only [hc, RCLike.norm_conj] using hx
  have hcm : Measurable c := (hcG.mono hGm).measurable
  have hcYi : ∀ μ : Measure Ω, IsFiniteMeasure μ → (∀ᵐ x ∂μ, ‖c x‖ ≤ 1) →
      Integrable (fun x => c x * Yc x) μ := by
    intro μ _ hμ
    refine Integrable.of_bound (hcm.mul hYm).aestronglyMeasurable 1 (hμ.mono fun x hx => ?_)
    rw [norm_mul, hYn, mul_one]
    exact hx
  have hcQ : ∀ᵐ x ∂Q, ‖c x‖ ≤ 1 := ae_restrict_of_ae hcb
  have hzero : ∀ᵐ x ∂P, x ∉ A → c x = 0 := by
    filter_upwards [hD₁A] with x hx hxA
    have : x ∉ D₁ := fun h => hxA (hx h)
    simp only [hc, hg, indicator_of_notMem this, map_zero]
  have hQP : ∀ F' : Ω → ℂ, (∫ x, c x * F' x ∂Q) = ∫ x, c x * F' x ∂P := by
    intro F'
    refine setIntegral_eq_integral_of_ae_compl_eq_zero (hzero.mono fun x hx hxA => ?_)
    rw [hx hxA, zero_mul]
  have hpull : ∀ (μ : Measure Ω) (_ : IsFiniteMeasure μ) (M : MeasurableSpace Ω), M ≤ mΩ →
      StronglyMeasurable[M] c → (∀ᵐ x ∂μ, ‖c x‖ ≤ 1) → Integrable Yc μ →
      (∫ x, c x * Yc x ∂μ) = ∫ x, c x * (μ[Yc|M]) x ∂μ := by
    intro μ _ M hM hcM hμ hYμ
    letI : MeasurableSpace Ω := mΩ
    have h1 : μ[fun x => c x * Yc x|M] =ᵐ[μ] fun x => c x * (μ[Yc|M]) x :=
      condExp_bilin_of_stronglyMeasurable_left (μ := μ) (B := ContinuousLinearMap.mul ℝ ℂ)
        hcM (hcYi μ inferInstance hμ) hYμ
    rw [← integral_condExp hM (μ := μ) (f := fun x => c x * Yc x), integral_congr_ae h1]
  set R : Ω → ℂ := P[Yc|L] with hR
  have hRm : StronglyMeasurable R := stronglyMeasurable_condExp.mono hLm
  have hRb : ∀ᵐ x ∂P, ‖R x‖ ≤ 1 :=
    ae_bdd_norm_condExp_of_ae_bdd_norm (m := L) (.of_forall fun x => (hYn x).le)
  have hpair : (∫ x, c x * g x ∂P) = ∫ x, c x * R x ∂P := by
    have h1 : (∫ x, c x * Z x ∂P) = ∫ x, c x * R x ∂P := by
      rw [← hQP Z, ← hpull Q inferInstance G hGm hcG hcQ hYiQ, hQP Yc]
      exact hpull P inferInstance L hLm hcL hcb hYiP
    rw [← h1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ D₁
    · simp only [hg, indicator_of_mem hx]
    · simp only [hc, hg, indicator_of_notMem hx, map_zero, zero_mul]
  -- Young's inequality
  have hsqi : ∀ F' : Ω → ℂ, AEStronglyMeasurable F' P → (∀ᵐ x ∂P, ‖F' x‖ ≤ 1) →
      Integrable (fun x => ‖F' x‖ ^ 2) P := by
    intro F' hF hb
    refine Integrable.of_bound (hF.norm.pow 2) 1 (hb.mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) hx
  have hgi : Integrable (fun x => ‖g x‖ ^ 2) P := hsqi g hgm.aestronglyMeasurable hgb
  have hRi : Integrable (fun x => ‖D₁.indicator R x‖ ^ 2) P :=
    hsqi _ (hRm.indicator hD₁m).aestronglyMeasurable (hRb.mono fun x hx =>
      (norm_indicator_le_norm_self _ _).trans hx)
  have hcRi : Integrable (fun x => c x * R x) P := by
    refine Integrable.of_bound (hcm.mul hRm.measurable).aestronglyMeasurable 1 ?_
    filter_upwards [hcb, hRb] with x h1 h2
    rw [norm_mul]
    exact mul_le_one₀ h1 (norm_nonneg _) h2
  have hre : (∫ x, ‖g x‖ ^ 2 ∂P) = ∫ x, (c x * R x).re ∂P := by
    have h1 := congrArg Complex.re hpair
    have hcgi : Integrable (fun x => c x * g x) P := by
      refine Integrable.of_bound (hcm.mul hgm).aestronglyMeasurable 1 ?_
      filter_upwards [hcb, hgb] with x h2 h3
      rw [norm_mul]
      exact mul_le_one₀ h2 (norm_nonneg _) h3
    have h2 := integral_re hcgi
    have h3 := integral_re hcRi
    simp only [RCLike.re_to_complex] at h2 h3
    rw [← h2, ← h3] at h1
    rw [← h1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ‖g x‖ ^ 2 = ((starRingEnd ℂ) (g x) * g x).re
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hyoung : (∫ x, (c x * R x).re ∂P)
      ≤ ∫ x, (‖g x‖ ^ 2 + ‖D₁.indicator R x‖ ^ 2) / 2 ∂P := by
    refine integral_mono hcRi.re ((hgi.add hRi).div_const 2) fun x => ?_
    by_cases hx : x ∈ D₁
    · rw [indicator_of_mem hx]
      have h1 : (c x * R x).re ≤ ‖g x‖ * ‖R x‖ := by
        refine (Complex.re_le_norm _).trans_eq ?_
        rw [norm_mul]
        congr 1
        exact RCLike.norm_conj _
      change (c x * R x).re ≤ (‖g x‖ ^ 2 + ‖R x‖ ^ 2) / 2
      nlinarith [sq_nonneg (‖g x‖ - ‖R x‖)]
    · have h1 : c x = 0 := by simp only [hc, hg, indicator_of_notMem hx, map_zero]
      change (c x * R x).re ≤ (‖g x‖ ^ 2 + ‖D₁.indicator R x‖ ^ 2) / 2
      rw [h1, zero_mul, Complex.zero_re]
      positivity
  have hfin : (∫ x, ‖g x‖ ^ 2 ∂P) ≤ ∫ x, ‖D₁.indicator R x‖ ^ 2 ∂P := by
    have h1 := hre.le.trans hyoung
    rw [integral_div, integral_add hgi hRi] at h1
    linarith
  have hind : ∀ F' : Ω → ℂ, (∫ x, ‖D₁.indicator F' x‖ ^ 2 ∂P) = ∫ x in D, ‖F' x‖ ^ 2 ∂P := by
    intro F'
    rw [setIntegral_congr_set hDeq, ← integral_indicator hD₁m]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ D₁
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, norm_zero]; norm_num
  rw [← hind R]
  refine le_trans ?_ hfin
  rw [hg, hind Z]
  -- the variance at the stop is at least the variance at the cursor
  refine integral_mono_of_nonneg (.of_forall fun x => (Real.exp_pos _).le) ?_ ?_
  · refine Integrable.of_bound ((hZma.aestronglyMeasurable.norm.pow 2).restrict) 1 ?_
    rw [Measure.restrict_congr_set hDeq]
    refine (ae_restrict_iff' hD₁m).2 ?_
    filter_upwards [ae_imp_of_ae_restrict hZb, hD₁A] with x h1 h2 hx
    change ‖‖Z x‖ ^ 2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (h1 (h2 hx))
  obtain ⟨f, -, hfv⟩ := hv j φ
  have hchar : ∀ᵐ x ∂P, x ∈ A → tsupport φ ⊆ points (e.atTime T x) →
      Z x = charGaussian (f x) (greenCov (points (e.atTime T x)) φ φ) := by
    have h1 : ∀ᵐ x ∂Q, tsupport φ ⊆ points (e.atTime T x) →
        Z x = charGaussian (f x) (greenCov (points (e.atTime T x)) φ φ) := by
      rw [hZ, show (G : MeasurableSpace Ω) = _ from hGdef]
      exact hfv
    exact (ae_imp_of_ae_restrict h1).mono fun x hx hxA => hx hxA
  change ∀ᵐ x ∂P.restrict D, _
  rw [Measure.restrict_congr_set hDeq]
  refine (ae_restrict_iff' hD₁m).2 ?_
  filter_upwards [hchar, hDD₁, hl, he.2] with x h1 h2 hlx hvx hx
  have hxD : x ∈ D := h2.2 hx
  have hxD' := hxD
  obtain ⟨⟨hSc, hcT, -, -⟩, -, hsupp⟩ := hxD
  have hScur : (S x).toNNReal ≤ (T x).toNNReal :=
    ENNReal.toNNReal_mono (ne_top_of_lt hcT) hSc.le
  have hTc : (((T x).toNNReal : ℝ≥0) : ℝ≥0∞) = T x := ENNReal.coe_toNNReal (ne_top_of_lt hcT)
  obtain ⟨hVU, hanti, -, -⟩ := hvx.2 (T x).toNNReal (by rw [hTc]; exact hcT)
  have hmono : e.atTime T x ≤ e.atTime S x := hanti _ hScur
  have hSU : e.atTime S x ≤ U := by
    have hSc' : (((S x).toNNReal : ℝ≥0) : ℝ≥0∞) = S x :=
      ENNReal.coe_toNNReal (ne_top_of_lt hlx)
    exact (hvx.2 (S x).toNNReal (by rw [hSc']; exact hlx)).1
  have hle := greenCov_window_mono hu hSU hmono φ hsupp
  have hn : ‖Z x‖ ^ 2 = Real.exp (-greenCov (points (e.atTime T x)) φ φ) := by
    rw [h1 (hDA hxD') hsupp]
    unfold charGaussian
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1
    simp
    ring
  change Real.exp (-greenCov (points (e.atTime S x)) φ φ) ≤ ‖Z x‖ ^ 2
  rw [hn]
  exact Real.exp_le_exp.2 (neg_le_neg hle)

end IGBlueprint.Lib.N33_2
