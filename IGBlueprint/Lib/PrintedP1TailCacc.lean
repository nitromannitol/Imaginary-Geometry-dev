import IGBlueprint.Lib.PrintedP1TailCaccStmt
import IGBlueprint.Lib.PrintedP1TailApprox

/-!
# The Caccioppoli identity for a harmonic function with finite energy near the boundary

Let `f n` be test functions converging to `χ' u` in Dirichlet norm. The gradient pairing of the limit
with `χ² f n` vanishes because `u` is harmonic, so the energy of `χ f n` is the integral of
`(f n)² |∇χ|²` up to an error that tends to zero. The square integral bound of the zero boundary space
gives the convergence of `f n` in `L²`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric QuantumZipper QuantumZipper.K3 LQGMetric InnerProductSpace
open scoped Real ContDiff ENNReal RealInnerProductSpace

namespace IGBlueprint.PrintedIV.Tail

private def dot (f g : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ f z 1 * fderiv ℝ g z 1 + fderiv ℝ f z Complex.I * fderiv ℝ g z Complex.I

private def lapT (ψ : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ ψ y 1) z 1 + fderiv ℝ (fun y => fderiv ℝ ψ y Complex.I) z Complex.I

private lemma contDiff_dir {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (e : ℂ) : ContDiff ℝ ∞ fun y => fderiv ℝ ψ y e :=
  (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma lapT_test {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ContDiff ℝ ∞ (lapT ψ) ∧ HasCompactSupport (lapT ψ) ∧ tsupport (lapT ψ) ⊆ tsupport ψ := by
  have h : ∀ e : ℂ, tsupport (fun z => fderiv ℝ (fun y => fderiv ℝ ψ y e) z e) ⊆ tsupport ψ := fun e =>
    (tsupport_fderiv_apply_subset ℝ e).trans (tsupport_fderiv_apply_subset ℝ e)
  exact ⟨(contDiff_dir (contDiff_dir hψ 1) 1).add (contDiff_dir (contDiff_dir hψ _) _),
    ((hc.fderiv_apply (𝕜 := ℝ) 1).fderiv_apply (𝕜 := ℝ) 1).add
      ((hc.fderiv_apply (𝕜 := ℝ) Complex.I).fderiv_apply (𝕜 := ℝ) Complex.I),
    (tsupport_add _ _).trans (union_subset (h 1) (h _))⟩

private lemma ibp_dir {A : Set ℂ} (hA : IsOpen A) {w ψ : ℂ → ℝ} (hw : ∀ z ∈ A, ContDiffAt ℝ ∞ w z)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ A) (e : ℂ) :
    (Integrable fun z => fderiv ℝ w z e * fderiv ℝ ψ z e) ∧
    (Integrable fun z => w z * fderiv ℝ (fun y => fderiv ℝ ψ y e) z e) ∧
    ∫ z, fderiv ℝ w z e * fderiv ℝ ψ z e = -∫ z, w z * fderiv ℝ (fun y => fderiv ℝ ψ y e) z e := by
  set d : ℂ → ℝ := fun y => fderiv ℝ ψ y e with hd
  have hds : ContDiff ℝ ∞ d := contDiff_dir hψ e
  have hdc : HasCompactSupport d := hc.fderiv_apply (𝕜 := ℝ) e
  have hdt : tsupport d ⊆ A := (tsupport_fderiv_apply_subset ℝ e).trans hs
  have h0 : ∀ z ∉ A, d =ᶠ[𝓝 z] 0 := fun z hz => notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hdt h)
  have hP : A.indicator (fun z => w z * d z) = fun z => w z * d z := by
    refine indicator_eq_self.2 fun z hz => ?_
    by_contra h
    exact hz (by simp [(h0 z h).self_of_nhds])
  have g1 := (glue (n := ⊤) hA (F := fun z => w z * d z) (fun z hz => (hw z hz).mul hds.contDiffAt)
    fun z hz => by
      filter_upwards [h0 z hz] with y hy _
      rw [hy, Pi.zero_apply, mul_zero]).1
  rw [hP] at g1
  have g2 : ContDiff ℝ 1 fun z => w z * d z := g1.of_le (mod_cast le_top)
  have hint : ∀ (a b : ℂ → ℝ), ContinuousOn a A → Continuous b → HasCompactSupport b → tsupport b ⊆ A →
      Integrable fun z => a z * b z := fun a b ha hb hbc hbs =>
    ((ha.mul hb.continuousOn).continuous_of_tsupport_subset hA
      ((tsupport_mul_subset_right (f := a) (g := b)).trans hbs)).integrable_of_hasCompactSupport hbc.mul_left
  have hwc : ContinuousOn w A := fun z hz => (hw z hz).continuousAt.continuousWithinAt
  have hdw : ContinuousOn (fun z => fderiv ℝ w z e) A := fun z hz =>
    (((hw z hz).fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have i1 : Integrable fun z => fderiv ℝ w z e * d z := hint _ _ hdw hds.continuous hdc hdt
  have i2 : Integrable fun z => w z * fderiv ℝ d z e :=
    hint _ _ hwc (contDiff_dir hds e).continuous (hdc.fderiv_apply (𝕜 := ℝ) e)
      ((tsupport_fderiv_apply_subset ℝ e).trans hdt)
  refine ⟨i1, i2, ?_⟩
  have hpt : ∀ z, fderiv ℝ (fun y => w y * d y) z e = fderiv ℝ w z e * d z + w z * fderiv ℝ d z e := by
    intro z
    by_cases hz : z ∈ A
    · rw [fderiv_fun_mul ((hw z hz).differentiableAt (by simp)) (hds.differentiable (by simp) z)]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    · have h1 : (fun y => w y * d y) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [h0 z hz] with y hy
        rw [hy, Pi.zero_apply, mul_zero]
      rw [h1.fderiv_eq, (h0 z hz).fderiv_eq, (h0 z hz).self_of_nhds]
      simp
  have zero : ∫ z, fderiv ℝ (fun y => w y * d y) z e = 0 := by
    have hPc : HasCompactSupport fun z => w z * d z := hdc.mul_left
    have hi : Integrable fun z => fderiv ℝ (fun y => w y * d y) z e :=
      ((g2.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hPc.fderiv_apply (𝕜 := ℝ) e)
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := e)
      (f := fun _ : ℂ => (1:ℝ)) (g := fun z => w z * d z) (by simp) (by simpa using hi)
      (by simpa using g2.continuous.integrable_of_hasCompactSupport (μ := volume) hPc)
      (fun _ _ => differentiableAt_const _) (fun z _ => g2.differentiable one_ne_zero z)
    simpa using this
  simp only [hpt] at zero
  rw [integral_add i1 i2] at zero
  exact eq_neg_of_add_eq_zero_left zero

private lemma ibp_dot {A : Set ℂ} (hA : IsOpen A) {w ψ : ℂ → ℝ} (hw : ∀ z ∈ A, ContDiffAt ℝ ∞ w z)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ A) :
    ∫ z, dot w ψ z = -∫ z, w z * lapT ψ z := by
  obtain ⟨a1, a2, a3⟩ := ibp_dir hA hw hψ hc hs 1
  obtain ⟨b1, b2, b3⟩ := ibp_dir hA hw hψ hc hs Complex.I
  unfold dot lapT
  simp only [mul_add]
  rw [integral_add a1 b1, integral_add a2 b2, a3, b3, neg_add]

private lemma norm_grad {D : Set ℂ} {f : ℂ → ℝ} (hf : f ∈ zeroSpace D) :
    ‖gradFeat D f‖ ^ 2 = (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
  have hV := isDNSpace_zeroSpace D
  rw [norm_gradFeat_sq (hV.smooth _ hf) (hV.energy _ hf), Holes.dirichletEnergyOn_eq hf.2.2]

private lemma inner_grad {D : Set ℂ} {f g : ℂ → ℝ} (hf : f ∈ zeroSpace D) (hg : g ∈ zeroSpace D) :
    ⟪gradFeat D f, gradFeat D g⟫ = (2 * π)⁻¹ * ∫ z, dot f g z := by
  have hV := isDNSpace_zeroSpace D
  have hd : Integrable fun z => dot f g z := by
    have c : ∀ h ∈ zeroSpace D, ∀ e : ℂ, Continuous fun z => fderiv ℝ h z e := fun h hh e =>
      (contDiff_dir hh.1 e).continuous
    exact (((c f hf 1).mul (c g hg 1)).add ((c f hf _).mul (c g hg _))).integrable_of_hasCompactSupport
      (((hg.2.1.fderiv_apply (𝕜 := ℝ) 1).mul_left).add ((hg.2.1.fderiv_apply (𝕜 := ℝ) Complex.I).mul_left))
  have i1 := Holes.int_sq_fderiv hf.1 hf.2.1
  have i2 := Holes.int_sq_fderiv hg.1 hg.2.1
  have hsum : ∫ z, ‖fderiv ℝ (f + g) z‖ ^ 2
      = (∫ z, ‖fderiv ℝ f z‖ ^ 2) + 2 * (∫ z, dot f g z) + ∫ z, ‖fderiv ℝ g z‖ ^ 2 := by
    have h : ∀ z, ‖fderiv ℝ (f + g) z‖ ^ 2 = ‖fderiv ℝ f z‖ ^ 2 + 2 * dot f g z + ‖fderiv ℝ g z‖ ^ 2 := by
      intro z
      rw [fderiv_add (hf.1.differentiable (by simp) z) (hg.1.differentiable (by simp) z)]
      simp only [norm_sq_clm, ContinuousLinearMap.add_apply, dot]
      ring
    have i3 : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 + 2 * dot f g z := i1.add (hd.const_mul 2)
    rw [integral_congr_ae (Eventually.of_forall h), integral_add i3 i2,
      integral_add i1 (hd.const_mul 2), integral_const_mul]
  have h1 := norm_add_sq_real (gradFeat D f) (gradFeat D g)
  rw [← gradFeat_add hV hf hg, norm_grad (hV.add_mem f hf g hg), norm_grad hf, norm_grad hg, hsum] at h1
  linarith

private lemma inner_toLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : X → ℝ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) : ⟪ha.toLp a, hb.toLp b⟫ = ∫ x, a x * b x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
  rw [h1, h2, real_inner_comm, RCLike.inner_apply, conj_trivial]

/-- Multiplication by a bounded continuous function preserves limits in `L²`. -/
private lemma tendsto_mul_bdd {μ : Measure ℂ} {F : ℕ → ℂ → ℝ} {V m : ℂ → ℝ} {B : ℝ} (hm : Continuous m)
    (hB : ∀ z, ‖m z‖ ≤ B) (hF : ∀ n, MemLp (F n) 2 μ) (hV : MemLp V 2 μ)
    (h : Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hV.toLp V))) :
    ∃ (hk : ∀ n, MemLp (fun z => m z * F n z) 2 μ) (hk' : MemLp (fun z => m z * V z) 2 μ),
      Tendsto (fun n => (hk n).toLp _) atTop (𝓝 (hk'.toLp _)) := by
  have mk : ∀ G : ℂ → ℝ, MemLp G 2 μ → MemLp (fun z => m z * G z) 2 μ := fun G hG =>
    hG.of_le_mul (c := B) (hm.aestronglyMeasurable.mul hG.aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _))
  refine ⟨fun n => mk _ (hF n), mk _ hV, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have h0 := (tendsto_iff_norm_sub_tendsto_zero.1 h).const_mul B
  rw [mul_zero] at h0
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub ((mk _ (hF n)).toLp _) ((mk _ hV).toLp _),
    Lp.coeFn_sub ((hF n).toLp (F n)) (hV.toLp V), (mk _ (hF n)).coeFn_toLp, (mk _ hV).coeFn_toLp,
    (hF n).coeFn_toLp, hV.coeFn_toLp] with z e1 e2 e3 e4 e5 e6
  rw [e1, e2, Pi.sub_apply, Pi.sub_apply, e3, e4, e5, e6, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)

theorem caccioppoli : CaccioppoliStmt := by
  intro A hA hne hP u χ χ' hu hχ hχc hχ' hχ'c h1 hmem φ
  have hAo : IsOpen (points A) := A.isOpen
  have hV := isDNSpace_zeroSpace (points A)
  have hpos := exists_pos_energy_zeroSpace_m7d hAo hne
  have hus : ∀ z ∈ points A, ContDiffAt ℝ ∞ u z := fun z hz => (HarmonicAt.analyticAt (hu z hz)).contDiffAt
  set v : ℂ → ℝ := fun z => χ' z * u z with hv
  have hvc : ContinuousOn v (points A) := hχ'.continuous.continuousOn.mul
    fun z hz => (hus z hz).continuousAt.continuousWithinAt
  have hvu : ∀ z ∈ tsupport χ, v z = u z := fun z hz => by simp [hv, (h1 z hz).self_of_nhds]
  obtain ⟨f, G, hf, hft, -, hfv⟩ := exists_approx_of_member hA hpos hvc hmem
  obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.subset_ball 0
  obtain ⟨C, hC⟩ := hP 0 R
  set U : Set ℂ := points A ∩ ball 0 R with hUdef
  have hUo : IsOpen U := hAo.inter isOpen_ball
  set μ : Measure ℂ := volume.restrict U with hμ
  have hfs : ∀ n z, z ∉ points A → f n z = 0 := fun n z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz ((hf n).2.2 h)
  -- the square integral on the ball is controlled by the gradient feature
  have P0 : ∀ g ∈ zeroSpace (points A), ∫ x, g x ^ 2 ∂μ ≤ max C 0 * (2 * π * ‖gradFeat (points A) g‖ ^ 2) := by
    intro g hg
    have hi : Integrable fun x => g x ^ 2 :=
      (hg.1.continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hg.2.1.isCompact fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
    have e : 2 * π * ‖gradFeat (points A) g‖ ^ 2 = ∫ x, ‖fderiv ℝ g x‖ ^ 2 := by
      rw [norm_grad hg, mul_inv_cancel_left₀ (by positivity)]
    rw [e]
    calc ∫ x, g x ^ 2 ∂μ ≤ ∫ x in ball 0 R, g x ^ 2 :=
          setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun x => sq_nonneg _)
            (HasSubset.Subset.eventuallyLE inter_subset_right)
      _ ≤ C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 := hC g hg
      _ ≤ max C 0 * ∫ x, ‖fderiv ℝ g x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun _ => sq_nonneg _)
  have hfm : ∀ n, MemLp (f n) 2 μ := fun n =>
    ((hf n).1.continuous.memLp_of_hasCompactSupport (hf n).2.1).restrict _
  -- convergence in `L²` of the ball
  have hcau : CauchySeq fun n => (hfm n).toLp (f n) := by
    set K : ℝ := max C 0 * (2 * π) with hK
    have hK0 : 0 ≤ K := mul_nonneg (le_max_right _ _) (by positivity)
    have hd : ∀ n m, dist ((hfm n).toLp (f n)) ((hfm m).toLp (f m))
        ≤ Real.sqrt K * dist (gradFeat (points A) (f n)) (gradFeat (points A) (f m)) := by
      intro n m
      have hmem' : f n + (-1 : ℝ) • f m ∈ zeroSpace (points A) :=
        hV.add_mem _ (hf n) _ (hV.smul_mem _ _ (hf m))
      have hg : gradFeat (points A) (f n + (-1 : ℝ) • f m)
          = gradFeat (points A) (f n) - gradFeat (points A) (f m) := by
        rw [gradFeat_add hV (hf n) (hV.smul_mem _ _ (hf m)), gradFeat_smul hV _ (hf m), neg_one_smul,
          sub_eq_add_neg]
      have h2 := P0 _ hmem'
      rw [hg] at h2
      have h3 : dist ((hfm n).toLp (f n)) ((hfm m).toLp (f m)) ^ 2
          = ∫ x, (f n + (-1 : ℝ) • f m) x ^ 2 ∂μ := by
        have hs : f n + (-1 : ℝ) • f m = f n - f m := by rw [neg_one_smul, sub_eq_add_neg]
        rw [dist_eq_norm, ← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, inner_toLp, hs]
        simp only [sq]
      refine (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).1 ?_
      rw [mul_pow, Real.sq_sqrt hK0, h3, dist_eq_norm, hK, mul_assoc]
      exact h2
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc : (0:ℝ) < Real.sqrt K + 1 := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hft.cauchySeq (ε / (Real.sqrt K + 1)) (div_pos hε hc)
    refine ⟨N, fun n hn m hm => (hd n m).trans_lt ?_⟩
    calc Real.sqrt K * _ ≤ Real.sqrt K * (ε / (Real.sqrt K + 1)) :=
          mul_le_mul_of_nonneg_left (hN n hn m hm).le (Real.sqrt_nonneg _)
      _ < (Real.sqrt K + 1) * (ε / (Real.sqrt K + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hc)
      _ = ε := mul_div_cancel₀ _ hc.ne'
  obtain ⟨H, hH⟩ := cauchySeq_tendsto_of_complete hcau
  have pair : ∀ w : ℂ → ℝ, MemLp w 2 μ → Tendsto (fun n => ∫ x, w x * f n x ∂μ) atTop (𝓝 (∫ x, w x * H x ∂μ)) := by
    intro w hw
    have h2 : ⟪hw.toLp w, H⟫ = ∫ x, w x * H x ∂μ := by
      conv_lhs => rw [← Lp.toLp_coeFn H (Lp.memLp H)]
      exact inner_toLp hw (Lp.memLp H)
    rw [← h2]
    exact (tendsto_const_nhds.inner hH).congr fun n => inner_toLp hw (hfm n)
  have hres : ∀ g : ℂ → ℝ, tsupport g ⊆ U → ∀ a : ℂ → ℝ, ∫ x, g x * a x ∂μ = ∫ x, g x * a x := fun g hg a =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hg h), zero_mul]
  have hHv : ∀ᵐ x ∂μ, H x = v x := by
    have hHl : LocallyIntegrableOn (fun x => H x - v x) U volume := by
      refine (locallyIntegrableOn_iff hUo.isLocallyClosed).2 fun k hk hkc => ?_
      have : IsFiniteMeasure (volume.restrict k) := isFiniteMeasure_restrict.2 hkc.measure_lt_top.ne
      have i1 : IntegrableOn (fun x => H x) k volume := by
        have e : μ.restrict k = volume.restrict k := Measure.restrict_restrict_of_subset hk
        have : IsFiniteMeasure (μ.restrict k) := by rw [e]; infer_instance
        have h2 : MemLp (fun x => H x) 2 (μ.restrict k) := (Lp.memLp H).restrict k
        exact (h2.integrable one_le_two).mono_measure e.symm.le
      exact i1.sub ((hvc.mono (hk.trans inter_subset_left)).integrableOn_compact hkc)
    have h0 := hUo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hHl fun g hg hgc hgs => by
      have hgm : MemLp g 2 μ := (hg.continuous.memLp_of_hasCompactSupport hgc).restrict _
      have l1 := pair g hgm
      have l2 : Tendsto (fun n => ∫ x, g x * f n x ∂μ) atTop (𝓝 (∫ x, g x * v x ∂μ)) := by
        have h2 := hfv ⟨g, hg, hgc, hgs.trans inter_subset_left⟩
        change Tendsto (fun n => ∫ z, f n z * g z) atTop (𝓝 (∫ z, v z * g z)) at h2
        have e : ∀ a : ℂ → ℝ, ∫ x, g x * a x ∂μ = ∫ z, a z * g z := fun a => by
          rw [hres g hgs]
          exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
        rw [e v]
        exact h2.congr fun n => (e (f n)).symm
      have e := tendsto_nhds_unique l1 l2
      rw [hres g hgs, hres g hgs] at e
      have i1 : Integrable fun x => g x * H x := by
        have h3 : Integrable (fun x => g x * H x) μ := hgm.integrable_mul (Lp.memLp H)
        exact IntegrableOn.integrable_of_forall_notMem_eq_zero h3 fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hx (hgs h), zero_mul]
      have i2 : Integrable fun x => g x * v x :=
        ((hg.continuous.continuousOn.mul hvc).continuous_of_tsupport_subset hAo
          ((tsupport_mul_subset_left (f := g) (g := v)).trans (hgs.trans inter_subset_left))).integrable_of_hasCompactSupport
          hgc.mul_right
      simp only [smul_eq_mul, mul_sub]
      rw [integral_sub i1 i2, e, sub_self]
    refine (ae_restrict_iff' hUo.measurableSet).2 ?_
    filter_upwards [h0] with x hx hxU
    exact sub_eq_zero.1 (hx hxU)
  have hvm : MemLp v 2 μ := (Lp.memLp H).ae_eq hHv
  have hHt : hvm.toLp v = H := by
    refine Lp.ext ?_
    filter_upwards [hvm.coeFn_toLp, hHv] with x e1 e2
    rw [e1, e2]
  rw [← hHt] at hH
  -- the gradient pairing of the limit with a test function near the support of `χ` vanishes
  have hG0 : ∀ ψ ∈ zeroSpace (points A), tsupport ψ ⊆ tsupport χ → ⟪G, gradFeat (points A) ψ⟫ = 0 := by
    intro ψ hψ hψχ
    obtain ⟨l1, l2, l3⟩ := lapT_test hψ.1 hψ.2.1
    have t1 : Tendsto (fun n => ⟪gradFeat (points A) (f n), gradFeat (points A) ψ⟫) atTop
        (𝓝 ⟪G, gradFeat (points A) ψ⟫) := hft.inner tendsto_const_nhds
    have t2 : Tendsto (fun n => ⟪gradFeat (points A) (f n), gradFeat (points A) ψ⟫) atTop
        (𝓝 ((2 * π)⁻¹ * -∫ z, v z * lapT ψ z)) := by
      have h2 := hfv ⟨lapT ψ, l1, l2, l3.trans hψ.2.2⟩
      change Tendsto (fun n => ∫ z, f n z * lapT ψ z) atTop (𝓝 (∫ z, v z * lapT ψ z)) at h2
      refine (h2.neg.const_mul _).congr fun n => ?_
      rw [inner_grad (hf n) hψ, ibp_dot hAo (fun z _ => (hf n).1.contDiffAt) hψ.1 hψ.2.1 hψ.2.2]
    have e1 : ∫ z, v z * lapT ψ z = ∫ z, u z * lapT ψ z :=
      integral_congr_ae (Eventually.of_forall fun z => by
        by_cases hz : z ∈ tsupport χ
        · simp only [hvu z hz]
        · simp only [image_eq_zero_of_notMem_tsupport fun h => hz (hψχ (l3 h)), mul_zero])
    have e2 : ∫ z, dot u ψ z = 0 := (harmonic_ibp hAo hu hψ.1 hψ.2.1 hψ.2.2).2
    rw [ibp_dot hAo hus hψ.1 hψ.2.1 hψ.2.2, ← e1] at e2
    rw [tendsto_nhds_unique t1 t2, e2, mul_zero]
  obtain ⟨Z, hZ⟩ := hχc.exists_bound_of_continuous hχ.continuous
  obtain ⟨Z1, hZ1⟩ := (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hχc.fderiv (𝕜 := ℝ))
  have hZ0 : 0 ≤ Z := (norm_nonneg _).trans (hZ 0)
  set ψ : ℕ → ℂ → ℝ := fun n z => χ z ^ 2 * f n z with hψdef
  set g : ℕ → ℂ → ℝ := fun n z => χ z * f n z with hgdef
  have hgm : ∀ n, g n ∈ zeroSpace (points A) := fun n =>
    ⟨hχ.mul (hf n).1, hχc.mul_right, (tsupport_mul_subset_right (f := χ) (g := f n)).trans (hf n).2.2⟩
  have hψm : ∀ n, ψ n ∈ zeroSpace (points A) := fun n =>
    ⟨(hχ.pow 2).mul (hf n).1, (hf n).2.1.mul_left,
      (tsupport_mul_subset_right (f := fun z => χ z ^ 2) (g := f n)).trans (hf n).2.2⟩
  have hψχ : ∀ n, tsupport (ψ n) ⊆ tsupport χ := fun n => by
    refine closure_mono fun z hz h => hz ?_
    simp [hψdef, h]
  -- the energy of `χ f n`
  have hen : ∀ n, ∫ z, ‖fderiv ℝ (g n) z‖ ^ 2
      = (∫ z, dot (f n) (ψ n) z) + ∫ x, (‖fderiv ℝ χ x‖ * f n x) ^ 2 ∂μ := by
    intro n
    have hd : Integrable fun z => dot (f n) (ψ n) z := by
      have c : ∀ h ∈ zeroSpace (points A), ∀ e : ℂ, Continuous fun z => fderiv ℝ h z e := fun h hh e =>
        (contDiff_dir hh.1 e).continuous
      exact (((c _ (hf n) 1).mul (c _ (hψm n) 1)).add ((c _ (hf n) _).mul (c _ (hψm n) _))).integrable_of_hasCompactSupport
        ((((hψm n).2.1.fderiv_apply (𝕜 := ℝ) 1).mul_left).add
          (((hψm n).2.1.fderiv_apply (𝕜 := ℝ) Complex.I).mul_left))
    have e2 : ∫ x, (‖fderiv ℝ χ x‖ * f n x) ^ 2 ∂μ = ∫ x, (‖fderiv ℝ χ x‖ * f n x) ^ 2 :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        by_cases hxA : x ∈ points A
        · have : x ∉ tsupport χ := fun h => hx ⟨hxA, hR h⟩
          rw [fderiv_of_notMem_tsupport ℝ this, norm_zero, zero_mul, zero_pow two_ne_zero]
        · rw [hfs n x hxA, mul_zero, zero_pow two_ne_zero]
    have i2 : Integrable fun x => (‖fderiv ℝ χ x‖ * f n x) ^ 2 :=
      (((hχ.continuous_fderiv (by simp)).norm.mul (hf n).1.continuous).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (hf n).2.1.isCompact fun z hz => by
          simp [image_eq_zero_of_notMem_tsupport hz])
    rw [e2, ← integral_add hd i2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have dχ := (hχ.differentiable (by simp) z).hasFDerivAt
    have df := ((hf n).1.differentiable (by simp) z).hasFDerivAt
    have a1 : fderiv ℝ (g n) z = χ z • fderiv ℝ (f n) z + f n z • fderiv ℝ χ z := (dχ.mul df).fderiv
    have a2 : fderiv ℝ (ψ n) z = χ z ^ 2 • fderiv ℝ (f n) z + f n z • ((2 * χ z) • fderiv ℝ χ z) := by
      have h3 : HasFDerivAt (fun y => χ y ^ 2) ((2 * χ z) • fderiv ℝ χ z) z := by
        simpa using dχ.pow 2
      exact (h3.mul df).fderiv
    simp only [dot, mul_pow, a1, a2, norm_sq_clm, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  -- the error tends to zero
  have hbd : ∃ M : ℝ, ∀ n, ‖gradFeat (points A) (ψ n)‖ ^ 2 ≤ M := by
    obtain ⟨E, hE⟩ := (hft.norm.pow 2).bddAbove_range
    have hE' : ∀ n, ‖gradFeat (points A) (f n)‖ ^ 2 ≤ E := fun n => hE ⟨n, rfl⟩
    refine ⟨(2 * π)⁻¹ * (2 * Z ^ 4 * (2 * π * E) + 8 * Z ^ 2 * Z1 ^ 2 * (max C 0 * (2 * π * E))), fun n => ?_⟩
    rw [norm_grad (hψm n)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have i1 := Holes.int_sq_fderiv (hf n).1 (hf n).2.1
    have i2 : Integrable (U.indicator fun z => f n z ^ 2) :=
      (((hf n).1.continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (hf n).2.1.isCompact fun z hz => by
          simp [image_eq_zero_of_notMem_tsupport hz])).indicator hUo.measurableSet
    have hb : ∀ z, ‖fderiv ℝ (ψ n) z‖ ^ 2 ≤ 2 * Z ^ 4 * ‖fderiv ℝ (f n) z‖ ^ 2
        + 8 * Z ^ 2 * Z1 ^ 2 * U.indicator (fun z => f n z ^ 2) z := by
      intro z
      have dχ := (hχ.differentiable (by simp) z).hasFDerivAt
      have df := ((hf n).1.differentiable (by simp) z).hasFDerivAt
      have a2 : fderiv ℝ (ψ n) z = χ z ^ 2 • fderiv ℝ (f n) z + f n z • ((2 * χ z) • fderiv ℝ χ z) := by
        have h3 : HasFDerivAt (fun y => χ y ^ 2) ((2 * χ z) • fderiv ℝ χ z) z := by
          simpa using dχ.pow 2
        exact (h3.mul df).fderiv
      have hχz : |χ z| ≤ Z := hZ z
      set X := χ z ^ 2 • fderiv ℝ (f n) z
      set Y := f n z • ((2 * χ z) • fderiv ℝ χ z) with hY
      have hXY : ‖X + Y‖ ^ 2 ≤ 2 * ‖X‖ ^ 2 + 2 * ‖Y‖ ^ 2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le X Y) 2).trans ?_
        nlinarith [sq_nonneg (‖X‖ - ‖Y‖)]
      have hX : ‖X‖ ^ 2 ≤ Z ^ 4 * ‖fderiv ℝ (f n) z‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hχz 4) (sq_nonneg _)
      have hY2 : ‖Y‖ ^ 2 ≤ 4 * Z ^ 2 * Z1 ^ 2 * U.indicator (fun z => f n z ^ 2) z := by
        by_cases hz : z ∈ U
        · rw [indicator_of_mem hz, hY, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
            Real.norm_eq_abs, sq_abs, sq_abs]
          have a3 : (2 * χ z) ^ 2 ≤ 4 * Z ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hχz 2
            rw [sq_abs] at this
            nlinarith
          have a4 := pow_le_pow_left₀ (norm_nonneg _) (hZ1 z) 2
          calc f n z ^ 2 * ((2 * χ z) ^ 2 * ‖fderiv ℝ χ z‖ ^ 2)
              ≤ f n z ^ 2 * (4 * Z ^ 2 * Z1 ^ 2) := mul_le_mul_of_nonneg_left
                (mul_le_mul a3 a4 (sq_nonneg _) (by positivity)) (sq_nonneg _)
            _ = _ := by ring
        · have : Y = 0 := by
            by_cases hzA : z ∈ points A
            · have h2 : z ∉ tsupport χ := fun h => hz ⟨hzA, hR h⟩
              rw [hY, fderiv_of_notMem_tsupport ℝ h2, smul_zero, smul_zero]
            · rw [hY, hfs n z hzA, zero_smul]
          rw [this, indicator_of_notMem hz]
          simp
      rw [a2]
      linarith
    have j1 : Integrable fun z => 2 * Z ^ 4 * ‖fderiv ℝ (f n) z‖ ^ 2 := i1.const_mul _
    have j2 : Integrable fun z => 8 * Z ^ 2 * Z1 ^ 2 * U.indicator (fun z => f n z ^ 2) z := i2.const_mul _
    refine (integral_mono (Holes.int_sq_fderiv (hψm n).1 (hψm n).2.1) (j1.add j2) hb).trans ?_
    rw [integral_add' j1 j2, integral_const_mul, integral_const_mul, integral_indicator hUo.measurableSet]
    have b1 : ∫ z, ‖fderiv ℝ (f n) z‖ ^ 2 ≤ 2 * π * E := by
      have h2 := hE' n
      rw [norm_grad (hf n), inv_mul_le_iff₀ (by positivity)] at h2
      exact h2
    refine add_le_add (mul_le_mul_of_nonneg_left b1 (by positivity)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (P0 _ (hf n)).trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
    exact mul_le_mul_of_nonneg_left (hE' n) (by positivity)
  have herr : Tendsto (fun n => ∫ z, dot (f n) (ψ n) z) atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := hbd
    have h0 := (tendsto_iff_norm_sub_tendsto_zero.1 hft).const_mul (2 * π * Real.sqrt M)
    rw [mul_zero] at h0
    refine squeeze_zero_norm (fun n => ?_) h0
    have e : ∫ z, dot (f n) (ψ n) z
        = 2 * π * ⟪gradFeat (points A) (f n) - G, gradFeat (points A) (ψ n)⟫ := by
      rw [inner_sub_left, hG0 _ (hψm n) (hψχ n), sub_zero, inner_grad (hf n) (hψm n),
        mul_inv_cancel_left₀ (by positivity)]
    rw [e, norm_mul, Real.norm_of_nonneg (show (0:ℝ) ≤ 2 * π by positivity),
      show 2 * π * Real.sqrt M * ‖gradFeat (points A) (f n) - G‖
        = 2 * π * (‖gradFeat (points A) (f n) - G‖ * Real.sqrt M) by ring]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (by positivity)
    exact Real.le_sqrt_of_sq_le (hM n)
  -- the limit of the square integral
  obtain ⟨hk, hk', hkt⟩ := tendsto_mul_bdd (m := fun z => ‖fderiv ℝ χ z‖) (B := Z1)
    (hχ.continuous_fderiv (by simp)).norm (fun z => by rw [norm_norm]; exact hZ1 z) hfm hvm hH
  have hsq : Tendsto (fun n => ∫ x, (‖fderiv ℝ χ x‖ * f n x) ^ 2 ∂μ) atTop
      (𝓝 (∫ x, (‖fderiv ℝ χ x‖ * v x) ^ 2 ∂μ)) := by
    have e : ∀ (a : ℂ → ℝ) (ha : MemLp a 2 μ), ‖ha.toLp a‖ ^ 2 = ∫ x, a x ^ 2 ∂μ := fun a ha => by
      rw [← real_inner_self_eq_norm_sq, inner_toLp]
      simp only [sq]
    rw [← e _ hk']
    exact (hkt.norm.pow 2).congr fun n => e _ (hk n)
  have hlim : ∫ x, (‖fderiv ℝ χ x‖ * v x) ^ 2 ∂μ = ∫ z in points A, ‖fderiv ℝ χ z‖ ^ 2 * u z ^ 2 := by
    have h2 : ∫ x, (‖fderiv ℝ χ x‖ * v x) ^ 2 ∂μ = ∫ x, ‖fderiv ℝ χ x‖ ^ 2 * u x ^ 2 ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => by
        by_cases hx : x ∈ tsupport χ
        · simp only [hvu x hx, mul_pow]
        · simp [fderiv_of_notMem_tsupport ℝ hx])
    rw [h2]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hAo.measurableSet inter_subset_left fun x hx => by
      have : x ∉ tsupport χ := fun h => hx.2 ⟨hx.1, hR h⟩
      simp [fderiv_of_notMem_tsupport ℝ this]).symm
  -- the pairing with the test function
  have hw : MemLp (fun z => χ z * φ z) 2 μ :=
    ((hχ.continuous.mul φ.contDiff.continuous).memLp_of_hasCompactSupport hχc.mul_right).restrict _
  have hws : tsupport (fun z => χ z * φ z) ⊆ U := fun z hz =>
    ⟨φ.tsupport_subset (tsupport_mul_subset_right (f := χ) (g := fun z => φ z) hz),
      hR (tsupport_mul_subset_left (f := χ) (g := fun z => φ z) hz)⟩
  have hpair : Tendsto (fun n => ∫ z, g n z * φ z) atTop (𝓝 (∫ z, χ z * u z * φ z)) := by
    have e : ∫ x, χ x * φ x * H x ∂μ = ∫ z, χ z * u z * φ z := by
      have h2 : ∫ x, χ x * φ x * H x ∂μ = ∫ x, χ x * φ x * v x ∂μ :=
        integral_congr_ae (by filter_upwards [hHv] with x hx; rw [hx])
      rw [h2, hres _ hws]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport χ
      · simp only [hvu x hx]; ring
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [← e]
    refine (pair _ hw).congr fun n => ?_
    rw [hres _ hws]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hgdef]; ring)
  have hcov : 0 ≤ greenCov (points A) φ φ := by
    have e4 : greenCov (points A) φ φ = ‖zbRiesz A φ‖ ^ 2 := by
      show zeroGFFTestCov (A : Set ℂ) φ φ = _
      rw [zeroGFFTestCov_eq_inner hA, real_inner_self_eq_norm_sq]
    rw [e4]; exact sq_nonneg _
  have hE : Tendsto (fun n => dirichletEnergyOn (points A) (g n) * greenCov (points A) φ φ) atTop
      (𝓝 ((2 * π)⁻¹ * (∫ z in points A, ‖fderiv ℝ χ z‖ ^ 2 * u z ^ 2) * greenCov (points A) φ φ)) := by
    have h2 := ((herr.add hsq).const_mul (2 * π)⁻¹).mul_const (greenCov (points A) φ φ)
    rw [zero_add, hlim] at h2
    refine h2.congr fun n => ?_
    rw [Holes.dirichletEnergyOn_eq (hgm n).2.2, hen n]
  exact le_of_tendsto_of_tendsto' (hpair.pow 2) hE fun n => sq_pairing_le hA hpos (hgm n) φ

end IGBlueprint.PrintedIV.Tail
