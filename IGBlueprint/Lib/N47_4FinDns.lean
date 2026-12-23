import IGBlueprint.Lib.N47_4FinRev
import InteractingSLE.Spec.Sobolev.ThinRange

/-!
# Node 47.4: countably many tests are enough

`exists_dense`: a test with support in an open set is the limit of members of a countable family with supports in one compact subset. `gauC_of_fam`: the
characters at the family give the characters at all tests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal Distributions ContDiff

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open LQGMetric (exhaustK exhaustK_subset exists_exhaustK_superset denseSeqK denseRange_denseSeqK)
open InteractingSLE.Sobolev (TestIdx testFam ratUnion ratBall exists_ratBall_subset tsupport_testFam_subset)
open IGBlueprint.Lib.N42_1Fin (gc)

/-- **A countable dense family of tests with control of the supports.** -/
theorem exists_dense (φ : HTest) {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H) (hφ : tsupport (φ : ℂ → ℝ) ⊆ O) :
    ∃ (i : ℕ → TestIdx hWin) (M : Set ℂ), IsCompact M ∧ M ⊆ O ∧ tsupport (φ : ℂ → ℝ) ⊆ M ∧ (∀ j, tsupport (testFam (i j) : ℂ → ℝ) ⊆ M) ∧
      ∀ T : HField, Tendsto (fun j => T (testFam (i j))) atTop (𝓝 (T φ)) := by
  classical
  have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport
  choose p hxp hpW using fun x : O => exists_ratBall_subset hO x.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : O => ratBall (p x)) (fun _ => Metric.isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hφ hx⟩, hxp _⟩
  set S : Finset (ℚ × ℚ × ℚ) := t.image p
  have hSW : (ratUnion S : Set ℂ) ⊆ O := by
    intro y hy
    simp only [ratUnion, Opens.coe_mk, mem_iUnion, S, Finset.mem_image] at hy
    obtain ⟨q, ⟨x, -, rfl⟩, hyq⟩ := hy
    exact hpW x hyq
  have hSU : (ratUnion S : Set ℂ) ⊆ hWin := hSW.trans hOH
  have hKS : tsupport (φ : ℂ → ℝ) ⊆ ratUnion S := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
    simp only [ratUnion, Opens.coe_mk, mem_iUnion, S, Finset.mem_image]
    exact ⟨p x, ⟨x, hx, rfl⟩, hyx⟩
  obtain ⟨n, hn⟩ := exists_exhaustK_superset (ratUnion S) hK hKS
  set V := ratUnion S
  have hKU : (exhaustK V n : Set ℂ) ⊆ hWin := (exhaustK_subset V n).trans hSU
  let f : 𝓓_{exhaustK V n}(ℂ, ℝ) := ContDiffMapSupportedIn.of_support_subset φ.contDiff (subset_tsupport _ |>.trans hn)
  have hfφ : TestFunction.ofSupportedIn hKU f = φ := TestFunction.ext fun _ => rfl
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 ((denseRange_denseSeqK V n) f)
  choose k hk using hs
  refine ⟨fun j => ⟨⟨S, hSU⟩, n, k j⟩, exhaustK V n, (exhaustK V n).isCompact, (exhaustK_subset V n).trans hSW, hn, fun j => ?_, fun T => ?_⟩
  · exact (denseSeqK V n (k j)).tsupport_subset
  · have hcont : Continuous (fun g : 𝓓_{exhaustK V n}(ℂ, ℝ) => T (TestFunction.ofSupportedIn hKU g)) :=
      T.continuous.comp (TestFunction.continuous_ofSupportedIn hKU)
    have h1 := (hcont.tendsto f).comp hlim
    rw [hfφ] at h1
    refine h1.congr fun j => ?_
    simp only [Function.comp_apply, ← hk j]
    rfl

/-- The Green energy is continuous along the dense family. -/
theorem green_dense {φ : HTest} {ψ : ℕ → HTest} (hψ : ∀ T : HField, Tendsto (fun j => T (ψ j)) atTop (𝓝 (T φ))) {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H) :
    Tendsto (fun j => gc O (ψ j) (ψ j)) atTop (𝓝 (gc O φ φ)) := by
  refine (N42_1Fin.cov_tendsto hO hOH ?_ φ).1
  have hli : LocallyIntegrableOn (fun _ : ℂ => (0 : ℝ)) (points hWin) := continuousOn_const.locallyIntegrableOn hWin.isOpen.measurableSet
  have hG : GFF (gffLaw hWin fun _ => (0 : ℝ)) id fun _ => 0 := N25_2.gff_gffLaw N37_3.hWin_adm hli
  have : IsProbabilityMeasure (gffLaw hWin fun _ => (0 : ℝ)) := hG.1
  have h1 : ∀ j, ∫ T : HField, cis (T (φ - ψ j)) ∂(gffLaw hWin fun _ => (0 : ℝ)) = (Real.exp (-gc H (φ - ψ j) (φ - ψ j) / 2) : ℂ) := fun j => by
    have h2 := N26_1Fin.gff_char N37_3.hWin_adm hG (φ - ψ j)
    simp only [zero_mul, integral_zero, charGaussian] at h2
    refine h2.trans ?_
    rw [Complex.ofReal_exp]
    congr 1
    push_cast; ring_nf; rfl
  have h3 : Tendsto (fun j => ∫ T : HField, cis (T (φ - ψ j)) ∂(gffLaw hWin fun _ => (0 : ℝ))) atTop (𝓝 (∫ _ : HField, (1 : ℂ) ∂(gffLaw hWin fun _ => (0 : ℝ)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun j => ?_) (integrable_const _) (fun j => ae_of_all _ fun T => (norm_cis _).le)
      (ae_of_all _ fun T => ?_)
    · exact (measurable_cis.comp (LQGMetric.measurable_distOn_apply _)).aestronglyMeasurable
    · have h4 : Tendsto (fun j => T (φ - ψ j)) atTop (𝓝 0) := by
        have h5 := (hψ T).const_sub (T φ)
        rw [sub_self] at h5
        exact h5.congr fun j => (map_sub T φ (ψ j)).symm
      have hc : Continuous cis := by unfold cis; fun_prop
      have h6 := (hc.tendsto 0).comp h4
      rwa [cis_zero] at h6
  simp only [h1, integral_const, probReal_univ, one_smul] at h3
  have h7 : Tendsto (fun j => Real.exp (-gc H (φ - ψ j) (φ - ψ j) / 2)) atTop (𝓝 1) := by
    have h8 := (Complex.continuous_re.tendsto _).comp h3
    simpa only [Function.comp_def, Complex.ofReal_re, Complex.one_re] using h8
  have h9 : Tendsto (fun j => gc H (φ - ψ j) (φ - ψ j)) atTop (𝓝 0) := by
    have h10 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h7).const_mul (-2)
    rw [Real.log_one, mul_zero] at h10
    refine h10.congr fun j => ?_
    simp only [Function.comp_apply, Real.log_exp]; ring
  exact squeeze_zero (fun j => N42_1Fin.cov_nonneg hO hOH _) (fun j => N42_1Fin.cov_mono hO QuantumZipper.isOpen_H hOH subset_rfl _) h9

/-- **The characters at the family give the characters at all tests.** -/
theorem gauC_of_fam {K : ℝ} {w : Word} {u : ℂ} {Z : BankPair} {X : Curve} {t : Sph} {ν : Measure HField} [IsProbabilityMeasure ν] (h : Rnd K u Z X t)
    (hg : ∀ C ∈ Z.disks, ∃ R : RoundCell, R.valid K w u Z C) {mf : ℂ → ℝ} (hm : MeanOf K w u Z mf)
    (hf : ∀ i : TestIdx hWin, tsupport (testFam i : ℂ → ℝ) ⊆ Ot u Z →
      ∫ g, cis (centeredOut (dual K) g (testFam i)) ∂ν = charGaussian (∫ z, mf z * testFam i z) (gc (Ot u Z) (testFam i) (testFam i))) : GauC K u Z mf ν := by
  intro φ hφ
  obtain ⟨i, M, hMc, hMO, hφM, hiM, hT⟩ := exists_dense φ (Ot_open h) (Ot_H h) hφ
  have hmc : ContinuousOn mf (Ot u Z) := fun ζ hζ => by
    obtain ⟨C, hC, h1⟩ := mem_Ot.1 hζ
    obtain ⟨R, h2⟩ := hg C hC
    exact (hm.harm h hC h2 ζ h1).1.continuousAt.continuousWithinAt
  have hli : LocallyIntegrableOn (M.indicator mf) (points hWin) := by
    refine IntegrableOn.locallyIntegrableOn (Integrable.integrableOn ?_)
    exact (integrable_indicator_iff hMc.measurableSet).2 ((hmc.mono hMO).integrableOn_compact hMc)
  have hreg : ∀ ψ : HTest, tsupport (ψ : ℂ → ℝ) ⊆ M → regular hWin (M.indicator mf) ψ = ∫ z, mf z * ψ z := fun ψ hψ => by
    rw [N25_2.regular_apply hli]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show M.indicator mf z * ψ z = mf z * ψ z
    by_cases hz : z ∈ M
    · rw [indicator_of_mem hz]
    · rw [image_eq_zero_of_notMem_tsupport fun hh => hz (hψ hh), mul_zero, mul_zero]
  have hc : Continuous cis := by unfold cis; fun_prop
  have L1 : Tendsto (fun j => ∫ g, cis (centeredOut (dual K) g (testFam (i j))) ∂ν) atTop (𝓝 (∫ g, cis (centeredOut (dual K) g φ) ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun j => (measurable_cis.comp ((LQGMetric.measurable_distOn_apply _).comp (N56_9Fin.meas_out (dual K)))).aestronglyMeasurable)
      (integrable_const _) (fun j => ae_of_all _ fun g => (norm_cis _).le) (ae_of_all _ fun g => (hc.tendsto _).comp (hT _))
  have L2 : Tendsto (fun j => ∫ z, mf z * testFam (i j) z) atTop (𝓝 (∫ z, mf z * φ z)) := by
    rw [← hreg φ hφM]
    exact (hT _).congr fun j => hreg _ (hiM j)
  have L3 := green_dense hT (Ot_open h) (Ot_H h)
  have L4 : Tendsto (fun j => charGaussian (∫ z, mf z * testFam (i j) z) (gc (Ot u Z) (testFam (i j)) (testFam (i j)))) atTop
      (𝓝 (charGaussian (∫ z, mf z * φ z) (gc (Ot u Z) φ φ))) := by
    have hcc : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
    exact (hcc.tendsto _).comp (L2.prodMk_nhds L3)
  exact tendsto_nhds_unique (L1.congr fun j => hf (i j) ((hiM j).trans hMO)) L4

end IGBlueprint.Lib.N47_4Fin
