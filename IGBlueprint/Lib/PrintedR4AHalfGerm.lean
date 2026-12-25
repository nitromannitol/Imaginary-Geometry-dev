import IGBlueprint.Lib.ExtMillerWuGi
import IGBlueprint.Lib.N2_3Restrict
import InteractingSLE.GFF.LocalSets.GermCutoff
import InteractingSLE.GFF.LocalSets.Characterization
import InteractingSLE.Spec.Sec7.LocalExtDLocal

/-!
# Events invariant under shifts are functions of the field in a window

An event of the field with boundary data which is invariant, up to null sets, under the shifts by
test functions supported away from a compact set `K`, agrees almost surely with an event of the
field restricted to any open neighbourhood of `K`. The proof conditions on the harmonic part of the
Markov decomposition off `K` and then uses a germ lemma for a cut-off without compact support.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace Metric
open scoped RealInnerProductSpace ENNReal NNReal

namespace IGBlueprint.Lib.HalfGerm

open InteractingSLE InteractingSLE.LocalSets QuantumZipper QuantumZipper.K3 QuantumZipper.Thm11Asm
  LQGMetric LQGMetric.MarkovZB

/-! ### The germ lemma for a cut-off without compact support -/

/-- **Variance of a cut-off residual.** The cut-off vanishes, inside the half-plane, off `W`, and
its derivative vanishes off a ball. -/
theorem cut_le {W : Opens ℂ} (hW : (W : Set ℂ) ⊆ QuantumZipper.H) (hne : (W : Set ℂ).Nonempty)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχ1 : ∀ z, |χ z| ≤ 1) {L : ℝ}
    (hL : ∀ z, ‖fderiv ℝ χ z‖ ≤ L) {p : ℂ} {R : ℝ} (hR : 0 < R)
    (hχK : ∀ z, z ∉ ball p R → fderiv ℝ χ z = 0) (hχW : tsupport χ ∩ QuantumZipper.H ⊆ W)
    (Φ : TestOn upperHalfPlaneOpens) (g : zsSub (W : Set ℂ)) :
    zeroGFFTestCov QuantumZipper.H (smulTest χ hχ (Φ - lapTest W g)) (smulTest χ hχ (Φ - lapTest W
        g)) ≤
      (2 + 4 * L ^ 2 * R * (|p.im| + R)) * ‖covVec W Φ - gradFeat W g.1‖ ^ 2 := by
  set K := 2 + 4 * L ^ 2 * R * (|p.im| + R) with hK
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hK0 : 0 ≤ K := by positivity
  set b := smulTest χ hχ (Φ - lapTest W g)
  have hWle : W ≤ upperHalfPlaneOpens := hW
  have hpos := exists_pos_energy_zeroSpace_m7d W.isOpen hne
  have hkW : ∀ f ∈ zeroSpace QuantumZipper.H, (fun z => χ z * f z) ∈ zeroSpace W := fun f hf =>
    ⟨hχ.mul hf.1, hf.2.1.mul_left, fun z hz =>
      hχW ⟨tsupport_mul_subset_left hz, hf.2.2 (tsupport_mul_subset_right hz)⟩⟩
  have hpair : ∀ f ∈ zeroSpace QuantumZipper.H, ∫ z, b z * f z =
      ⟪covVec W Φ - gradFeat W g.1, gradFeat W (fun z => χ z * f z)⟫ := by
    intro f hf
    have hk := hkW f hf
    have e1 : ⟪covVec W Φ, gradFeat W (fun z => χ z * f z)⟫ =
        ∫ z in (W : Set ℂ), Φ z * (χ z * f z) :=
      inner_covVec_gradFeat W.isOpen hW (toTestFunH Φ) hpos hk
    rw [inner_sub_left, e1, inner_gradFeat_gradFeat W.isOpen hW hpos g.2 hk]
    have hint1 : ∫ z in (W : Set ℂ), Φ z * (χ z * f z) = ∫ z, Φ z * (χ z * f z) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (f := fun z => χ z * f z) fun h' => hz (hk.2.2 h'),
          mul_zero]
    have hlap : ∀ z, cmTest (zsTest g.2) z = lapTest W g z := fun z => by rw [coe_lapTest hWle]
    rw [hint1]
    have hc1 : Integrable fun z => Φ z * (χ z * f z) :=
      (Φ.continuous.mul (hχ.continuous.mul hf.1.continuous)).integrable_of_hasCompactSupport
        (Φ.hasCompactSupport.mul_right)
    have hc2 : Integrable fun z => (χ z * f z) * cmTest (zsTest g.2) z :=
      ((hχ.continuous.mul hf.1.continuous).mul (cmTest (zsTest g.2)).continuous)
        |>.integrable_of_hasCompactSupport (hf.2.1.mul_left.mul_right)
    rw [← integral_sub hc1 hc2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [b, smulTest_apply, hlap, FunLike.coe_sub, Pi.sub_apply]
    ring
  have hle : ENNReal.ofReal (zeroGFFTestCov QuantumZipper.H b b) ≤
      ENNReal.ofReal (K * ‖covVec W Φ - gradFeat W g.1‖ ^ 2) := by
    rw [ofReal_zeroGFFTestCov_eq_iSup QuantumZipper.isOpen_H subset_rfl b]
    refine iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨hfH, hE⟩ := hf
    rw [div_le_iff₀ hE, hpair f hfH]
    have hk := hkW f hfH
    have hcs := abs_real_inner_le_norm (covVec W Φ - gradFeat W g.1)
      (gradFeat W (fun z => χ z * f z))
    have hnk : ‖gradFeat W (fun z => χ z * f z)‖ ^ 2 ≤ K * energyC f := by
      rw [norm_gradFeat_sq_eq_energyC hk]
      exact energyC_mul_le hχ hχ1 hL hR hχK hfH
    calc ⟪covVec W Φ - gradFeat W g.1, gradFeat W (fun z => χ z * f z)⟫ ^ 2
        = |⟪covVec W Φ - gradFeat W g.1, gradFeat W (fun z => χ z * f z)⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖covVec W Φ - gradFeat W g.1‖ * ‖gradFeat W (fun z => χ z * f z)‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = ‖covVec W Φ - gradFeat W g.1‖ ^ 2 * ‖gradFeat W (fun z => χ z * f z)‖ ^ 2 := mul_pow _ _ _
      _ ≤ ‖covVec W Φ - gradFeat W g.1‖ ^ 2 * (K * energyC f) :=
          mul_le_mul_of_nonneg_left hnk (sq_nonneg _)
      _ = K * ‖covVec W Φ - gradFeat W g.1‖ ^ 2 * energyC f := by ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle

/-- **The germ lemma**, for a cut-off which equals `1` outside a compact set and `0` near the
closure of `ℍ ∖ O`. -/
theorem germ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistOn upperHalfPlaneOpens}
    (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P) {W : Opens ℂ}
    (hW : (W : Set ℂ) ⊆ QuantumZipper.H) (hne : (W : Set ℂ).Nonempty)
    {G : DistOn upperHalfPlaneOpens → DistOn upperHalfPlaneOpens}
    (hd : GFF.IsMarkovDecomposition W upperHalfPlaneOpens h (fun ω => G (h ω)) P)
    {O : Set ℂ} {χ : ℂ → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχ01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1) {R : ℝ} (hR : 0 < R)
    (hχK : ∀ z, z ∉ ball (0 : ℂ) R → fderiv ℝ χ z = 0) (hχW : tsupport χ ∩ QuantumZipper.H ⊆ W)
    (hχO : tsupport (fun z => 1 - χ z) ∩ QuantumZipper.H ⊆ O) (Φ : TestOn upperHalfPlaneOpens) :
    ∃ Z : Ω → ℝ, Measurable[fieldSigmaOn h O] Z ∧
      (fun ω => markovCompl G (h ω) Φ) =ᵐ[P] Z := by
  have hhm := hh.measurable
  have hWle : W ≤ upperHalfPlaneOpens := hW
  have hχ1 : ∀ z, |χ z| ≤ 1 := fun z => abs_le.2 ⟨by linarith [(hχ01 z).1], (hχ01 z).2⟩
  have hcs : HasCompactSupport (fderiv ℝ χ) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun z hz =>
      hχK z fun h' => hz (ball_subset_closedBall h')
  obtain ⟨L, hL⟩ := hcs.exists_bound_of_continuous (hχ.continuous_fderiv (by simp))
  have h1χ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z => 1 - χ z := contDiff_const.sub hχ
  obtain ⟨g, hg1, hg2⟩ := exists_tendsto_integral_sq_of_isMarkovDecomposition hWle hd Φ
  set a : ℕ → TestOn upperHalfPlaneOpens := fun n =>
    smulTest (fun z => 1 - χ z) h1χ (Φ - lapTest W (g n))
  set b : ℕ → TestOn upperHalfPlaneOpens := fun n => smulTest χ hχ (Φ - lapTest W (g n))
  have hab : ∀ n, Φ = lapTest W (g n) + a n + b n := fun n => by
    ext z
    simp only [a, b, smulTest_apply, FunLike.coe_add, FunLike.coe_sub, Pi.add_apply,
      Pi.sub_apply]
    ring
  have ha : ∀ n, tsupport (a n) ⊆ O := fun n z hz =>
    hχO ⟨tsupport_mul_subset_left hz,
      (Φ - lapTest W (g n)).tsupport_subset (tsupport_mul_subset_right hz)⟩
  set F : ℕ → Ω → ℝ := fun n ω => h ω (a n)
  have hF : ∀ n, Measurable[fieldSigmaOn h O] (F n) := fun n =>
    measurable_fieldSigmaOn_apply h (ha n)
  set e : ℕ → Ω → ℝ := fun n ω => G (h ω) Φ - h ω (lapTest W (g n))
  set c : ℕ → Ω → ℝ := fun n ω => h ω (b n)
  have he : ∀ n ω, markovCompl G (h ω) Φ - F n ω = -e n ω + c n ω := fun n ω => by
    have := congrArg (h ω) (hab n)
    simp only [map_add] at this
    simp only [markovCompl, F, e, c, sub_apply]
    linarith
  have hem : ∀ n, MemLp (e n) 2 P := fun n => memLp_markov_sub_lapTest hWle hd Φ (g n)
  have hcm : ∀ n, MemLp (c n) 2 P := fun n =>
    (hh.process.gaussian.hasGaussianLaw_eval (b n)).memLp_two
  have hc2 : ∀ n, ∫ ω, c n ω ^ 2 ∂P = zeroGFFTestCov QuantumZipper.H (b n) (b n) := fun n => by
    have hm : AEMeasurable (fun ω => h ω (b n)) P :=
      ((measurable_distOn_apply (b n)).comp hhm).aemeasurable
    rw [← variance_of_integral_eq_zero hm (hh.process.centered (b n)), ← covariance_self hm,
      hh.process.covariance_eq (b n) (b n)]
    rfl
  set K := 2 + 4 * L ^ 2 * R * (|(0 : ℂ).im| + R)
  have hcb : ∀ n, ∫ ω, c n ω ^ 2 ∂P ≤ K * ‖covVec W Φ - gradFeat W (g n).1‖ ^ 2 := fun n => by
    rw [hc2]
    exact cut_le hW hne hχ hχ1 hL hR hχK hχW Φ (g n)
  refine exists_measurable_ae_eq_of_tendsto_integral_sq hF (fieldSigmaOn_le hhm O) ?_ ?_ ?_
  · exact ((measurable_distOn_apply Φ).comp (measurable_markovCompl_comp hhm
      hd.isZBGFFExtOn.measurable)).aestronglyMeasurable
  · intro n
    exact (((hem n).neg.add (hcm n)).integrable_sq).congr
      (Eventually.of_forall fun ω => by simp only [he n ω, Pi.add_apply, Pi.neg_apply])
  · have hbd : ∀ n, ∫ ω, (markovCompl G (h ω) Φ - F n ω) ^ 2 ∂P ≤
        2 * (∫ ω, e n ω ^ 2 ∂P) + 2 * (K * ‖covVec W Φ - gradFeat W (g n).1‖ ^ 2) := by
      intro n
      have i1 := integral_add (μ := P) (f := fun ω => e n ω ^ 2) (g := fun ω => c n ω ^ 2)
        (hem n).integrable_sq (hcm n).integrable_sq
      have i3 := integral_const_mul (μ := P) (2 : ℝ) fun ω => e n ω ^ 2 + c n ω ^ 2
      calc ∫ ω, (markovCompl G (h ω) Φ - F n ω) ^ 2 ∂P
          ≤ ∫ ω, 2 * (e n ω ^ 2 + c n ω ^ 2) ∂P := by
            refine integral_mono ?_ ?_ fun ω => ?_
            · exact (((hem n).neg.add (hcm n)).integrable_sq).congr
                (Eventually.of_forall fun ω => by simp only [he n ω, Pi.add_apply, Pi.neg_apply])
            · exact (((hem n).integrable_sq).add ((hcm n).integrable_sq)).const_mul 2
            · simp only [he n ω]
              nlinarith [sq_nonneg (e n ω + c n ω)]
        _ = 2 * (∫ ω, e n ω ^ 2 ∂P) + 2 * (∫ ω, c n ω ^ 2 ∂P) := by rw [i3, i1]; ring
        _ ≤ _ := by gcongr; exact hcb n
    refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) hbd ?_
    have t1 : Tendsto (fun n => ‖covVec (W : Set ℂ) Φ - gradFeat W (g n).1‖) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero).1 hg1
      simpa [norm_sub_rev] using this
    have : Tendsto (fun n => 2 * (∫ ω, e n ω ^ 2 ∂P) +
        2 * (K * ‖covVec W Φ - gradFeat W (g n).1‖ ^ 2)) atTop (𝓝 (2 * 0 + 2 * (K * 0 ^ 2))) :=
      (tendsto_const_nhds.mul hg2).add (tendsto_const_nhds.mul (tendsto_const_nhds.mul (t1.pow 2)))
    simpa using this

/-- A smooth cut-off: `0` on `A`, `1` outside `B`. -/
theorem exists_cut {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) (hAB : closure A ⊆ B)
    (hBc : IsCompact (closure B)) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      Disjoint (tsupport χ) A ∧ tsupport (fun z => 1 - χ z) ⊆ closure B ∧
      ∃ R : ℝ, 0 < R ∧ ∀ z, z ∉ ball (0 : ℂ) R → fderiv ℝ χ z = 0 := by
  obtain ⟨f, f0, f1, f01⟩ := exists_contMDiffMap_zero_one_of_isClosed (modelWithCornersSelf ℝ ℂ) (n
      := (⊤ : ℕ∞))
    (isClosed_closure (s := A)) hB.isClosed_compl (disjoint_compl_right_iff_subset.2 hAB)
  refine ⟨f, f.contMDiff.contDiff, f01, ?_, ?_, ?_⟩
  · have hs : tsupport f ⊆ Aᶜ := closure_minimal (fun z hz hzA => hz (f0 (subset_closure hzA)))
      hA.isClosed_compl
    exact disjoint_left.2 fun z hz hzA => hs hz hzA
  · refine closure_mono fun z hz => ?_
    by_contra hzB
    exact hz (by show 1 - f z = 0; rw [show f z = 1 from f1 hzB, sub_self])
  · obtain ⟨R, hR, hsub⟩ := hBc.isBounded.subset_ball_lt 0 (0 : ℂ)
    refine ⟨R, hR, fun z hz => ?_⟩
    have h1 : (f : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h' => hz (hsub h')] with y hy
      exact f1 fun h' => hy (subset_closure h')
    rw [h1.fderiv_eq]
    exact fderiv_const_apply 1

/-! ### Two abstract facts -/

/-- If `A` is measurable for `m₁ ⊔ m₂`, with `m₂` independent of `m₁`, and `A ∩ B` is independent
of `m₂` for every `B` of `m₁`, then `A` is almost surely an event of `m₁`. -/
theorem ae_of_indep {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h1 : m₁ ≤ m0) (h2 : m₂ ≤ m0) (hi : Indep m₂ m₁ μ) {A : Set Ω}
    (hA : MeasurableSet[m₁ ⊔ m₂] A) (p₁ p₂ : Set (Set Ω)) (hp₁ : IsPiSystem p₁) (hp₂ : IsPiSystem
        p₂)
    (g1 : m₁ = MeasurableSpace.generateFrom p₁) (g2 : m₂ = MeasurableSpace.generateFrom p₂)
    (u1 : univ ∈ p₁) (u2 : univ ∈ p₂) (key : ∀ B ∈ p₁, ∀ C ∈ p₂, μ (A ∩ B ∩ C) = μ (A ∩ B) * μ C) :
    ∃ B : Set Ω, MeasurableSet[m₁] B ∧ A =ᵐ[μ] B := by
  have hsup : m₁ ⊔ m₂ ≤ m0 := sup_le h1 h2
  have hA0 : MeasurableSet A := hsup _ hA
  set I : Ω → ℝ := A.indicator fun _ => 1 with hI
  have hIi : Integrable I μ := (integrable_const 1).indicator hA0
  set q : Ω → ℝ := μ[I|m₁] with hq
  have hqm : StronglyMeasurable[m₁] q := stronglyMeasurable_condExp
  have hqi : Integrable q μ := integrable_condExp
  have hIB : ∀ D : Set Ω, MeasurableSet D → ∫ x in D, I x ∂μ = μ.real (A ∩ D) := fun D hD => by
    rw [hI, setIntegral_indicator hA0, setIntegral_const, smul_eq_mul, mul_one, inter_comm]
  set f : Ω → ℝ := fun x => I x - q x with hf
  have hfi : Integrable f μ := hIi.sub hqi
  have hf0 : ∫ x, f x ∂μ = 0 := by
    rw [hf, integral_sub hIi hqi, hq, integral_condExp h1, sub_self]
  set π : Set (Set Ω) := image2 (· ∩ ·) p₁ p₂ with hπ
  have hgen : m₁ ⊔ m₂ = MeasurableSpace.generateFrom π := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rw [g1]
      exact MeasurableSpace.generateFrom_le fun B hB =>
        MeasurableSpace.measurableSet_generateFrom ⟨B, hB, univ, u2, inter_univ _⟩
    · rw [g2]
      exact MeasurableSpace.generateFrom_le fun C hC =>
        MeasurableSpace.measurableSet_generateFrom ⟨univ, u1, C, hC, univ_inter _⟩
    · rintro D ⟨B, hB, C, hC, rfl⟩
      refine MeasurableSet.inter ((le_sup_left : m₁ ≤ m₁ ⊔ m₂) _ ?_) ((le_sup_right : m₂ ≤ m₁ ⊔ m₂)
          _ ?_)
      · rw [g1]; exact MeasurableSpace.measurableSet_generateFrom hB
      · rw [g2]; exact MeasurableSpace.measurableSet_generateFrom hC
  have hpi : IsPiSystem π := by
    rintro _ ⟨B, hB, C, hC, rfl⟩ _ ⟨B', hB', C', hC', rfl⟩ hne
    have e : (B ∩ C) ∩ (B' ∩ C') = (B ∩ B') ∩ (C ∩ C') := inter_inter_inter_comm _ _ _ _
    rw [e] at hne ⊢
    exact ⟨_, hp₁ B hB B' hB' (hne.mono inter_subset_left), _,
      hp₂ C hC C' hC' (hne.mono inter_subset_right), rfl⟩
  have hbasic : ∀ B ∈ p₁, ∀ C ∈ p₂, ∫ x in B ∩ C, f x ∂μ = 0 := fun B hB C hC => by
    have hB1 : MeasurableSet[m₁] B := by
      rw [g1]; exact MeasurableSpace.measurableSet_generateFrom hB
    have hC2 : MeasurableSet[m₂] C := by
      rw [g2]; exact MeasurableSpace.measurableSet_generateFrom hC
    have hB0 : MeasurableSet B := h1 _ hB1
    have hC0 : MeasurableSet C := h2 _ hC2
    have hu : StronglyMeasurable[m₁] (B.indicator q) := hqm.indicator hB1
    have hv : StronglyMeasurable[m₂] (C.indicator fun _ : Ω => (1 : ℝ)) :=
        stronglyMeasurable_const.indicator hC2
    have hind : IndepFun (C.indicator fun _ : Ω => (1 : ℝ)) (B.indicator q) μ :=
      (IndepFun_iff_Indep _ _ _).2
        (indep_of_indep_of_le_right (indep_of_indep_of_le_left hi hv.measurable.comap_le)
            hu.measurable.comap_le)
    have e1 : ∫ x in B ∩ C, q x ∂μ = μ.real C * μ.real (A ∩ B) := by
      have e2 : ∫ x in B ∩ C, q x ∂μ = ∫ x, (C.indicator fun _ : Ω => (1 : ℝ)) x * (B.indicator q) x
          ∂μ := by
        rw [← integral_indicator (hB0.inter hC0)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hxB : x ∈ B <;> by_cases hxC : x ∈ C <;> simp [hxB, hxC]
      rw [e2, hind.integral_fun_mul_eq_mul_integral (hv.mono h2).aestronglyMeasurable
        (hu.mono h1).aestronglyMeasurable, integral_indicator hC0, setIntegral_const, smul_eq_mul,
            mul_one,
        integral_indicator hB0, hq, setIntegral_condExp h1 hIi hB1, hIB B hB0]
    rw [hf, integral_sub hIi.integrableOn hqi.integrableOn, hIB _ (hB0.inter hC0), e1, ←
        inter_assoc]
    simp only [measureReal_def, key B hB C hC, ENNReal.toReal_mul]
    ring
  have hall : ∀ D : Set Ω, MeasurableSet[m₁ ⊔ m₂] D → ∫ x in D, f x ∂μ = 0 := by
    intro D hD
    refine MeasurableSpace.induction_on_inter (m := m₁ ⊔ m₂) (C := fun D _ => ∫ x in D, f x ∂μ = 0)
      hgen hpi (by simp) ?_ ?_ ?_ D hD
    · rintro _ ⟨B, hB, C, hC, rfl⟩
      exact hbasic B hB C hC
    · intro D hD h0
      have := integral_add_compl (hsup _ hD) hfi
      rw [h0, hf0, zero_add] at this
      exact this
    · intro s hs hsm h0
      rw [integral_iUnion (fun i => hsup _ (hsm i)) hs hfi.integrableOn]
      simp [h0]
  have hq0 : 0 ≤ᵐ[μ] q := condExp_nonneg (Eventually.of_forall fun x => indicator_nonneg (fun _ _ =>
      zero_le_one) x)
  have hq1 : q ≤ᵐ[μ] fun _ => 1 := by
    have := condExp_mono (m := m₁) hIi (integrable_const (1 : ℝ))
      (Eventually.of_forall fun x => indicator_le_self' (fun _ _ => zero_le_one) x)
    rwa [condExp_const h1] at this
  have on1 : ∀ᵐ x ∂μ, x ∈ A → q x = 1 := by
    have h0 := hall A hA
    have hnn : 0 ≤ᵐ[μ.restrict A] f := by
      refine (ae_restrict_iff' hA0).2 (hq1.mono fun x hx hxA => ?_)
      show 0 ≤ I x - q x
      rw [hI, indicator_of_mem hxA]; exact sub_nonneg.2 hx
    have := (ae_restrict_iff' hA0).1 ((setIntegral_eq_zero_iff_of_nonneg_ae hnn hfi.integrableOn).1
        h0)
    filter_upwards [this] with x hx hxA
    have h3 : I x - q x = 0 := hx hxA
    rw [hI, indicator_of_mem hxA] at h3
    linarith
  have on0 : ∀ᵐ x ∂μ, x ∉ A → q x = 0 := by
    have h0 := hall Aᶜ hA.compl
    have e : ∫ x in Aᶜ, q x ∂μ = 0 := by
      have : ∫ x in Aᶜ, f x ∂μ = ∫ x in Aᶜ, -q x ∂μ := setIntegral_congr_fun hA0.compl fun x hx =>
          by
        show I x - q x = -q x
        rw [hI, indicator_of_notMem hx, zero_sub]
      rw [this, integral_neg, neg_eq_zero] at h0
      exact h0
    have := (ae_restrict_iff' hA0.compl).1
      ((setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hq0) hqi.integrableOn).1 e)
    exact this.mono fun x hx hxA => hx hxA
  refine ⟨{x | 1 / 2 < q x}, hqm.measurable measurableSet_Ioi, eventuallyEqSet_iff.2 ?_⟩
  filter_upwards [on1, on0] with x a b
  constructor
  · intro hx
    show 1 / 2 < q x
    rw [a hx]; norm_num
  · intro hx
    by_contra h
    have : (1 : ℝ) / 2 < q x := hx
    rw [b h] at this
    norm_num at this

/-- Independence of an event from a family of variables, from the characteristic functions of
their finite linear combinations. -/
theorem inter_cyl_of_char {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Set Ω} (X : Ω → ι → ℝ) (hX : ∀ i, Measurable fun ω => X ω i)
    (h : ∀ (s : Finset ι) (t : s → ℝ), ∫ ω in S, IGBlueprint.cis (∑ i, t i * X ω i.1) ∂μ =
      (μ S).toReal * ∫ ω, IGBlueprint.cis (∑ i, t i * X ω i.1) ∂μ) :
    ∀ C ∈ measurableCylinders (fun _ : ι => ℝ), μ (S ∩ X ⁻¹' C) = μ S * μ (X ⁻¹' C) := by
  intro C hC
  obtain ⟨s, T, hT, rfl⟩ := (mem_measurableCylinders _).1 hC
  set V : Ω → EuclideanSpace ℝ s := fun ω => WithLp.toLp 2 fun i => X ω i.1 with hV
  have hVm : Measurable V :=
    (PiLp.continuous_toLp 2 fun _ : s => ℝ).measurable.comp (Measurable.of_eval fun i => hX i.1)
  have hfin : μ S ≠ ⊤ := measure_ne_top _ _
  have : IsFiniteMeasure (μ S • μ.map V) := Measure.smul_finite _ hfin
  have hlaw : (μ.restrict S).map V = μ S • μ.map V := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    have e : ∀ ω, Complex.exp ((inner ℝ (V ω) t : ℝ) * Complex.I) =
        IGBlueprint.cis (∑ i, t i * X ω i.1) := fun ω => by
      have : (inner ℝ (V ω) t : ℝ) = ∑ i, t i * X ω i.1 := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ => by simp [hV]
      rw [this]; rfl
    have hc : ∀ ν : Measure Ω, charFun (ν.map V) t = ∫ ω, IGBlueprint.cis (∑ i, t i * X ω i.1) ∂ν :=
        fun ν => by
      rw [charFun_apply, integral_map hVm.aemeasurable (by fun_prop)]
      exact integral_congr_ae (Eventually.of_forall e)
    have hs : charFun (μ S • μ.map V) t = (μ S).toReal * charFun (μ.map V) t := by
      rw [charFun_apply, charFun_apply, integral_smul_measure, Complex.real_smul]
    rw [hs, hc, hc]
    exact h s t
  have hU : MeasurableSet ((WithLp.ofLp : EuclideanSpace ℝ s → s → ℝ) ⁻¹' T) :=
    (PiLp.continuous_ofLp 2 fun _ : s => ℝ).measurable hT
  have := congrArg (fun ν : Measure (EuclideanSpace ℝ s) => ν (WithLp.ofLp ⁻¹' T)) hlaw
  simp only [Measure.map_apply hVm hU, Measure.smul_apply, smul_eq_mul] at this
  rw [Measure.restrict_apply (hVm hU)] at this
  have e : V ⁻¹' (WithLp.ofLp ⁻¹' T) = X ⁻¹' cylinder s T := rfl
  rw [e, inter_comm] at this
  exact this

/-- A family of measurable functions, for any σ-algebra on the source. -/
theorem meas_pi {Z ι : Type*} (m : MeasurableSpace Z) {f : Z → ι → ℝ}
    (h : ∀ i, Measurable[m] fun z => f z i) : Measurable[m] f :=
  Measurable.of_eval h

/-! ### Shift-invariant events -/

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.ExtMillerWu IGBlueprint.Lib.N27_1Fin
open SupercriticalConformalCovariance.GM24 (smoothDist)

/-- **An event invariant under the shifts supported off `K` is an event of the field near `K`.** -/
theorem ae_local {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {K V' : Set ℂ} (hK : IsCompact
    K)
    (hV' : IsOpen V') (hKV : K ⊆ V') {A : Set HField} (hA : MeasurableSet A)
    (hinv : ∀ θ : HZ, Disjoint (tsupport θ.1) K → ∀ᵐ g ∂b.law, (g ∈ A ↔ g + tl θ ∈ A)) :
    ∃ D : Set (Fld (win (V' ∩ points hWin))), MeasurableSet D ∧
      A =ᵐ[b.law] (restrictField (win (V' ∩ points hWin))) ⁻¹' D := by
  have : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  have hs := N25_6Fin.mean_spec hb
  have hu : ContinuousOn b.mean (points hWin) := fun z hz => (hs.1 z
      hz).1.continuousAt.continuousWithinAt
  set c : HField := smoothDist hWin b.mean with hcdef
  have hc : ∀ φ : TestOn upperHalfPlaneOpens, c φ = ∫ z, b.mean z * φ z := fun φ => by
    rw [hcdef, SupercriticalConformalCovariance.GM24.smoothDist_apply (B := hWin) hu]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  set h0 : HField → DistOn upperHalfPlaneOpens := fun g => g - c with h0def
  have h0m : Measurable h0 := by
    simpa only [h0def, sub_eq_add_neg] using N25_2.measurable_add_fld (-c)
  have h0app : ∀ (g : HField) (φ : TestOn upperHalfPlaneOpens), h0 g φ = g φ - c φ := fun _ _ => rfl
  have hh0 : IsZeroBoundaryGFF upperHalfPlaneOpens h0 b.law := by
    refine ⟨h0m, ?_⟩
    have := (N27_4Fin.gff_law hb).2 b.mean hs
    convert this using 1
    funext φ g
    rw [h0app, hc]; rfl
  set W : Opens ℂ := ⟨QuantumZipper.H \ K, QuantumZipper.isOpen_H.sdiff hK.isClosed⟩ with hWdef
  have hWH : (W : Set ℂ) ⊆ QuantumZipper.H := diff_subset
  have hWle : W ≤ upperHalfPlaneOpens := hWH
  have hne : (W : Set ℂ).Nonempty := by
    obtain ⟨R, hR, hsub⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℂ)
    refine ⟨((R + 1 : ℝ) : ℂ) * Complex.I, ?_, fun h' => ?_⟩
    · show 0 < (((R + 1 : ℝ) : ℂ) * Complex.I).im
      simp; linarith
    · have := hsub h'
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)] at this
      linarith
  obtain ⟨G, hGm, hG⟩ := exists_markovMap W hWH
  have hd := hG hh0
  set X : HField → DistOn upperHalfPlaneOpens := fun g => G (h0 g) with hXdef
  set Y : HField → DistOn upperHalfPlaneOpens := fun g => h0 g - G (h0 g) with hYdef
  set X' : HField → TestOn upperHalfPlaneOpens → ℝ := fun g φ => X g φ with hX'
  set Y' : HField → TestOn upperHalfPlaneOpens → ℝ := fun g φ => Y g φ with hY'
  have hXm : ∀ φ, Measurable fun g => X' g φ := fun φ => (measurable_distOn_apply φ).comp (hGm.comp
      h0m)
  have hYm : ∀ φ, Measurable fun g => Y' g φ := fun φ =>
    ((measurable_distOn_apply φ).comp h0m).sub ((measurable_distOn_apply φ).comp (hGm.comp h0m))
  have hX'm : Measurable X' := Measurable.of_eval hXm
  have hY'm : Measurable Y' := Measurable.of_eval hYm
  -- the shifts
  let emb : zsSub (W : Set ℂ) → HZ := fun θ => ⟨θ.1, θ.2.1, θ.2.2.1, θ.2.2.2.trans hWH⟩
  have htl : ∀ (θ : zsSub (W : Set ℂ)) (φ : TestOn upperHalfPlaneOpens), tl (emb θ) φ = ∫ z, φ z *
      θ.1 z :=
    fun θ φ => SupercriticalConformalCovariance.GM24.smoothDist_apply (B := hWin)
        θ.2.1.continuous.continuousOn φ
  have hinvW : ∀ θ : zsSub (W : Set ℂ), ∀ᵐ g ∂b.law, (g ∈ A ↔ g + tl (emb θ) ∈ A) := fun θ =>
    hinv (emb θ) (disjoint_left.2 fun z hz hzK => (θ.2.2.2 hz).2 hzK)
  have hmapθ : ∀ θ : zsSub (W : Set ℂ), b.law.map (fun g => g + tl (emb θ)) ≪ b.law := fun θ => by
    have h1 := (tilt_ac hk hb (emb θ)).2.map (meas_tl (emb θ))
    rwa [tilt_map hk hb (emb θ)] at h1
  -- the approximation of the projection
  have happ : ∀ Φ : TestOn upperHalfPlaneOpens, ∃ f : ℕ → zsSub (W : Set ℂ),
      Tendsto (fun n => gradFeat (W : Set ℂ) (f n).1) atTop (𝓝 (covVec W Φ)) ∧
      ∀ᵐ g ∂b.law, Tendsto (fun n => h0 g (lapTest W (f n))) atTop (𝓝 (X g Φ)) := by
    intro Φ
    obtain ⟨f, hf1, hf2⟩ := exists_tendsto_integral_sq_of_isMarkovDecomposition hWle hd Φ
    set d : ℕ → HField → ℝ := fun n g => X g Φ - h0 g (lapTest W (f n)) with hddef
    have hm : ∀ n, MemLp (d n) 2 b.law := fun n => memLp_markov_sub_lapTest hWle hd Φ (f n)
    have hL : Tendsto (fun n => eLpNorm ((fun g => h0 g (lapTest W (f n))) - fun g => X g Φ) 2
        b.law)
        atTop (𝓝 0) := by
      have e : ∀ n, eLpNorm ((fun g => h0 g (lapTest W (f n))) - fun g => X g Φ) 2 b.law =
          ENNReal.ofReal ((∫ g, d n g ^ 2 ∂b.law) ^ (2 : ℝ)⁻¹) := fun n => by
        rw [eLpNorm_sub_comm]
        change eLpNorm (d n) 2 b.law = _
        rw [(hm n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      simp only [e]
      have h2 : Tendsto (fun n => (∫ g, d n g ^ 2 ∂b.law) ^ (2 : ℝ)⁻¹) atTop (𝓝 0) := by
        have := hf2.rpow_const (p := (2 : ℝ)⁻¹) (Or.inr (by norm_num))
        rwa [Real.zero_rpow (by norm_num)] at this
      simpa using ENNReal.tendsto_ofReal h2
    have hmeas : ∀ n, AEStronglyMeasurable (fun g => h0 g (lapTest W (f n))) b.law := fun n =>
      ((measurable_distOn_apply _).comp h0m).aestronglyMeasurable
    have hXa : AEStronglyMeasurable (fun g => X g Φ) b.law := (hXm Φ).aestronglyMeasurable
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hmeas hXa
        hL).exists_seq_tendsto_ae
    exact ⟨fun n => f (ns n), hf1.comp hns.tendsto_atTop, hae⟩
  have hYinv : ∀ (θ : zsSub (W : Set ℂ)) (Φ : TestOn upperHalfPlaneOpens),
      ∀ᵐ g ∂b.law, Y' (g + tl (emb θ)) Φ = Y' g Φ := by
    intro θ Φ
    obtain ⟨f, hf1, hae⟩ := happ Φ
    have eI : ∀ ψ : TestOn upperHalfPlaneOpens,
        ∫ z, ψ z * θ.1 z = ⟪gradFeat (W : Set ℂ) θ.1, covVec (W : Set ℂ) ψ⟫ := fun ψ => by
      rw [← InteractingSLE.LocalExt.zeroGFFTestCov_lapTest_eq W.isOpen hWH θ ψ,
        zeroGFFTestCov_eq_inner_covVec W.isOpen hWH]
      exact congrArg (fun v => ⟪v, covVec (W : Set ℂ) ψ⟫) (covVec_lapTest hWle W.isOpen hWH
          subset_rfl θ)
    have hlim : Tendsto (fun n => ∫ z, lapTest W (f n) z * θ.1 z) atTop (𝓝 (∫ z, Φ z * θ.1 z)) := by
      have e : ∀ n, ∫ z, lapTest W (f n) z * θ.1 z = ⟪gradFeat (W : Set ℂ) θ.1, gradFeat (W : Set ℂ)
          (f n).1⟫ :=
        fun n => by
          rw [eI]
          exact congrArg (fun v => ⟪gradFeat (W : Set ℂ) θ.1, v⟫) (covVec_lapTest hWle W.isOpen hWH
              subset_rfl (f n))
      simp only [e, eI Φ]
      exact (tendsto_const_nhds (x := gradFeat (W : Set ℂ) θ.1)).inner (𝕜 := ℝ) hf1
    have hae' := ae_of_ae_map (meas_tl (emb θ)).aemeasurable ((hmapθ θ).ae_le hae)
    filter_upwards [hae, hae'] with g h1 h2
    have h3 : Tendsto (fun n => h0 (g + tl (emb θ)) (lapTest W (f n))) atTop (𝓝 (X g Φ + ∫ z, Φ z *
        θ.1 z)) := by
      have e : ∀ n, h0 (g + tl (emb θ)) (lapTest W (f n)) =
          h0 g (lapTest W (f n)) + ∫ z, lapTest W (f n) z * θ.1 z := fun n => by
        rw [← htl]
        show g (lapTest W (f n)) + tl (emb θ) (lapTest W (f n)) - c (lapTest W (f n)) = _
        rw [h0app]; ring
      simp only [e]
      exact h1.add hlim
    have h4 : X (g + tl (emb θ)) Φ = X g Φ + ∫ z, Φ z * θ.1 z := tendsto_nhds_unique h2 h3
    show h0 (g + tl (emb θ)) Φ - X (g + tl (emb θ)) Φ = h0 g Φ - X g Φ
    have h5 : h0 (g + tl (emb θ)) Φ = h0 g Φ + ∫ z, Φ z * θ.1 z := by
      rw [← htl]
      show g Φ + tl (emb θ) Φ - c Φ = _
      rw [h0app]; ring
    rw [h4, h5]; ring
  -- invariant events are independent of the projection
  have hind : ∀ S : Set HField, MeasurableSet S →
      (∀ θ : zsSub (W : Set ℂ), ∀ᵐ g ∂b.law, (g ∈ S ↔ g + tl (emb θ) ∈ S)) →
      ∀ C ∈ measurableCylinders (fun _ : TestOn upperHalfPlaneOpens => ℝ),
        b.law (S ∩ X' ⁻¹' C) = b.law S * b.law (X' ⁻¹' C) := by
    intro S hS hSinv
    have hlapU : ∀ θ : zsSub (W : Set ℂ), lapU (emb θ) = lapTest W θ := fun θ =>
      DFunLike.ext _ _ fun z => by rw [coe_lapTest hWle]; rfl
    have key : ∀ θ : zsSub (W : Set ℂ), ∫ g in S, Real.exp (-g (lapTest W θ)) ∂b.law =
        (b.law S).toReal * ∫ g, Real.exp (-g (lapTest W θ)) ∂b.law := fun θ => by
      rw [← hlapU]
      obtain ⟨hint, hE, hp⟩ := tilt_spec hk hb (emb θ)
      have h1 : b.law S = tilt b (emb θ) S := by
        conv_lhs => rw [← tilt_map hk hb (emb θ)]
        rw [Measure.map_apply (meas_tl (emb θ)) hS]
        have h5 : ∀ᵐ g ∂tilt b (emb θ), (g ∈ S ↔ g + tl (emb θ) ∈ S) := (tilt_ac hk hb (emb
            θ)).1.ae_le (hSinv θ)
        exact measure_congr (eventuallyEqSet_iff.2 (h5.mono fun g hg => hg.symm))
      have h3 : tilt b (emb θ) S = ENNReal.ofReal ((∫ g, Real.exp (-g (lapU (emb θ))) ∂b.law)⁻¹ *
          ∫ g in S, Real.exp (-g (lapU (emb θ))) ∂b.law) := by
        rw [tilt, withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul
            _).restrict
          (ae_of_all _ fun x => (mul_pos (inv_pos.2 hE) (Real.exp_pos _)).le), integral_const_mul]
      have h4 : 0 ≤ ∫ g in S, Real.exp (-g (lapU (emb θ))) ∂b.law := integral_nonneg fun _ =>
          (Real.exp_pos _).le
      rw [h1, h3, ENNReal.toReal_ofReal (mul_nonneg (inv_pos.2 hE).le h4)]
      field_simp
    have hcis : ∀ θ : zsSub (W : Set ℂ), ∫ g in S, IGBlueprint.cis (h0 g (lapTest W θ)) ∂b.law =
        (b.law S).toReal * ∫ g, IGBlueprint.cis (h0 g (lapTest W θ)) ∂b.law := fun θ => by
      have hlin : ∀ (t : ℝ) (g : HField), -g (lapTest W ((-t) • θ)) = t * g (lapTest W θ) := fun t g
          => by
        rw [← hlapU, ← hlapU]
        have : lapU (emb ((-t) • θ)) = (-t) • lapU (emb θ) :=
          DFunLike.ext _ _ fun z => DFunLike.congr_fun (N22_1Fin.lapT_smul (-t) (emb θ)) z
        rw [this, map_smul, smul_eq_mul]; ring
      have hint : ∀ t : ℝ, Integrable (fun g : HField => Real.exp (t * g (lapTest W θ))) b.law :=
          fun t => by
        have := (tilt_spec hk hb (emb ((-t) • θ))).1
        rw [hlapU] at this
        simpa only [hlin] using this
      have hch := char_of_exp (μ := b.law) (S := S) (Λ := fun g => g (lapTest W θ))
        (measurable_distOn_apply _) hint (fun t => by simpa only [hlin] using key ((-t) • θ))
      have e : ∀ g : HField, IGBlueprint.cis (h0 g (lapTest W θ)) =
          IGBlueprint.cis (-c (lapTest W θ)) * IGBlueprint.cis (g (lapTest W θ)) := fun g => by
        rw [h0app]
        unfold IGBlueprint.cis
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      simp only [e]
      rw [integral_const_mul, integral_const_mul, hch]
      ring
    have hX : ∀ Φ : TestOn upperHalfPlaneOpens, ∫ g in S, IGBlueprint.cis (X g Φ) ∂b.law =
        (b.law S).toReal * ∫ g, IGBlueprint.cis (X g Φ) ∂b.law := fun Φ => by
      obtain ⟨f, -, hae⟩ := happ Φ
      have hcont : Continuous IGBlueprint.cis := by unfold IGBlueprint.cis; fun_prop
      have hlim : ∀ ν : Measure HField, ν ≤ b.law →
          Tendsto (fun n => ∫ g, IGBlueprint.cis (h0 g (lapTest W (f n))) ∂ν) atTop
            (𝓝 (∫ g, IGBlueprint.cis (X g Φ) ∂ν)) := fun ν hν => by
        have : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hν
        refine tendsto_integral_of_dominated_convergence (fun _ => 1)
          (fun n => (hcont.measurable.comp ((measurable_distOn_apply _).comp
              h0m)).aestronglyMeasurable)
          (integrable_const _) (fun n => Eventually.of_forall fun g => ?_) ?_
        · unfold IGBlueprint.cis; rw [Complex.norm_exp_ofReal_mul_I]
        · exact (hae.filter_mono (ae_mono hν)).mono fun g hg => (hcont.tendsto _).comp hg
      refine tendsto_nhds_unique (hlim _ Measure.restrict_le_self) ?_
      simp only [hcis]
      exact (hlim _ le_rfl).const_mul _
    refine inter_cyl_of_char X' hXm fun s t => ?_
    have e : ∀ g, ∑ i, t i * X' g i.1 = X g (∑ i, t i • i.1) := fun g => by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    simp only [e]
    exact hX _
  -- conditioning on the harmonic part
  have h1 : (MeasurableSpace.comap Y' MeasurableSpace.pi) ≤ (inferInstance : MeasurableSpace
      HField) := hY'm.comap_le
  have h2 : (MeasurableSpace.comap X' MeasurableSpace.pi) ≤ (inferInstance : MeasurableSpace
      HField) := hX'm.comap_le
  have hi : Indep (MeasurableSpace.comap X' MeasurableSpace.pi) (MeasurableSpace.comap Y'
      MeasurableSpace.pi) b.law := by
    have hev : Measurable fun T : DistOn upperHalfPlaneOpens => fun φ : TestOn upperHalfPlaneOpens
        => T φ :=
      Measurable.of_eval fun φ => measurable_distOn_apply φ
    exact (IndepFun_iff_Indep _ _ _).1 (hd.indepFun.comp hev hev)
  have hAm : MeasurableSet[(MeasurableSpace.comap Y' MeasurableSpace.pi) ⊔ (MeasurableSpace.comap
      X' MeasurableSpace.pi)] A := by
    have hid : @Measurable HField HField ((MeasurableSpace.comap Y' MeasurableSpace.pi) ⊔
        (MeasurableSpace.comap X' MeasurableSpace.pi)) _ id := by
      refine measurable_comap_iff.2 (meas_pi ((MeasurableSpace.comap Y' MeasurableSpace.pi) ⊔
          (MeasurableSpace.comap X' MeasurableSpace.pi)) fun φ => ?_)
      have a : Measurable[(MeasurableSpace.comap Y' MeasurableSpace.pi)] fun g => Y' g φ :=
          (measurable_pi_apply φ).comp (comap_measurable Y')
      have a' : Measurable[(MeasurableSpace.comap X' MeasurableSpace.pi)] fun g => X' g φ :=
          (measurable_pi_apply φ).comp (comap_measurable X')
      have e : (fun g : HField => g φ) = fun g => Y' g φ + X' g φ + c φ := funext fun g => by
        show g φ = (h0 g φ - X g φ) + X g φ + c φ
        rw [h0app]; ring
      show Measurable[(MeasurableSpace.comap Y' MeasurableSpace.pi) ⊔ (MeasurableSpace.comap X'
          MeasurableSpace.pi)] fun g : HField => g φ
      rw [e]
      exact (((a.mono le_sup_left le_rfl).add (a'.mono le_sup_right le_rfl)).add_const _)
    exact hid hA
  have gcomap : ∀ Z : HField → TestOn upperHalfPlaneOpens → ℝ,
      MeasurableSpace.comap Z MeasurableSpace.pi = MeasurableSpace.generateFrom
        (preimage Z '' measurableCylinders fun _ : TestOn upperHalfPlaneOpens => ℝ) := fun Z => by
    rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
  have gpi : ∀ Z : HField → TestOn upperHalfPlaneOpens → ℝ,
      IsPiSystem (preimage Z '' measurableCylinders fun _ : TestOn upperHalfPlaneOpens => ℝ) := fun
          Z => by
    rintro _ ⟨s, hs', rfl⟩ _ ⟨t, ht, rfl⟩ hne'
    exact ⟨s ∩ t, isPiSystem_measurableCylinders s hs' t ht (by
      obtain ⟨g, hg⟩ := hne'; exact ⟨Z g, hg⟩), rfl⟩
  have guniv : ∀ Z : HField → TestOn upperHalfPlaneOpens → ℝ,
      univ ∈ preimage Z '' measurableCylinders fun _ : TestOn upperHalfPlaneOpens => ℝ := fun Z =>
    ⟨univ, univ_mem_measurableCylinders _, preimage_univ⟩
  have key : ∀ B ∈ preimage Y' '' measurableCylinders (fun _ : TestOn upperHalfPlaneOpens => ℝ),
      ∀ C ∈ preimage X' '' measurableCylinders (fun _ : TestOn upperHalfPlaneOpens => ℝ),
        b.law (A ∩ B ∩ C) = b.law (A ∩ B) * b.law C := by
    rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩
    obtain ⟨s, T, hT, rfl⟩ := (mem_measurableCylinders _).1 hB
    have hBm : MeasurableSet (Y' ⁻¹' cylinder s T) := hY'm (hT.cylinder s)
    refine hind _ (hA.inter hBm) (fun θ => ?_) C hC
    have hY : ∀ᵐ g ∂b.law, ∀ i ∈ s, Y' (g + tl (emb θ)) i = Y' g i :=
      (s.eventually_all).2 fun i _ => hYinv θ i
    filter_upwards [hinvW θ, hY] with g a a'
    have e : s.restrict (Y' (g + tl (emb θ))) = s.restrict (Y' g) := funext fun i => a' i.1 i.2
    have : g + tl (emb θ) ∈ Y' ⁻¹' cylinder s T ↔ g ∈ Y' ⁻¹' cylinder s T := by
      show s.restrict (Y' (g + tl (emb θ))) ∈ T ↔ s.restrict (Y' g) ∈ T
      rw [e]
    rw [mem_inter_iff, mem_inter_iff, a, this]
  obtain ⟨B, hB, hAB⟩ := ae_of_indep (MeasurableSpace.comap Y' MeasurableSpace.pi)
      (MeasurableSpace.comap X' MeasurableSpace.pi) (μ := b.law) h1 h2 hi hAm _ _ (gpi Y') (gpi X')
          (gcomap
      Y') (gcomap X')
    (guniv Y') (guniv X') key
  -- the germ lemma
  obtain ⟨A1, hA1, hKA1, hA1V, hA1c⟩ := exists_open_between_and_isCompact_closure hK hV' hKV
  obtain ⟨B1, hB1, hAB1, hB1V, hB1c⟩ := exists_open_between_and_isCompact_closure hA1c hV' hA1V
  obtain ⟨χ, hχ, hχ01, hχA, hχB, R, hR, hχR⟩ := exists_cut hA1 hB1 hAB1 hB1c
  set O : Set ℂ := V' ∩ points hWin with hO
  have hOo : IsOpen O := hV'.inter QuantumZipper.isOpen_H
  have hY_ev : (MeasurableSpace.comap Y' MeasurableSpace.pi) ≤ eventuallyMeasurableSpace
      (fieldSigmaOn h0 O) (ae b.law) := by
    have : @Measurable HField _ (eventuallyMeasurableSpace (fieldSigmaOn h0 O) (ae b.law))
        MeasurableSpace.pi Y' :=
        by
      refine meas_pi (eventuallyMeasurableSpace (fieldSigmaOn h0 O) (ae b.law)) fun Φ => ?_
      obtain ⟨Z, hZ, hae⟩ := germ hh0 hWH hne hd (O := O) hχ hχ01 hR hχR
        (fun z hz => ⟨hz.2, fun h' => disjoint_left.1 hχA hz.1 (hKA1 h')⟩)
        (fun z hz => ⟨hB1V (hχB hz.1), hz.2⟩) Φ
      exact Measurable.eventuallyMeasurable_of_eventuallyEq (m := (fieldSigmaOn h0 O)) hZ hae
    exact this.comap_le
  obtain ⟨D, hD, hBD⟩ := hY_ev _ hB
  set Rf : HField → Fld (win O) := restrictField (win O) with hRf
  have hint : points (win O) = O := hOo.interior_eq
  have hOR : (fieldSigmaOn h0 O) ≤ MeasurableSpace.comap Rf inferInstance := by
    refine iSup₂_le fun ψ hψ => ?_
    set ψ' : Test (win O) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ.trans hint.symm.subset⟩ with
        hψ'
    have hle : win O ≤ hWin := fun z hz => by
      have : z ∈ O := hint ▸ hz
      exact this.2
    have has : asTest hWin ψ' = ψ := by
      have hex : ∃ φ : TestOn upperHalfPlaneOpens, ∀ z, φ z = ψ' z := ⟨ψ, fun _ => rfl⟩
      exact DFunLike.ext _ _ fun z => Classical.epsilon_spec hex z
    have e : (fun g => h0 g ψ) = (fun r : Fld (win O) => r ψ' - c ψ) ∘ Rf := funext fun g => by
      show g ψ - c ψ = Rf g ψ' - c ψ
      rw [hRf, N2_3R.restrictField_apply hle, has]
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono ((measurable_distOn_apply ψ').sub_const _).comap_le
  obtain ⟨D', hD', hDD⟩ := hOR _ hD
  exact ⟨D', hD', hAB.trans (by rw [hDD]; exact hBD)⟩

end IGBlueprint.Lib.HalfGerm
