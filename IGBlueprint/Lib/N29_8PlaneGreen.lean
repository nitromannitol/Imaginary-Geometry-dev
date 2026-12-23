import IGBlueprint.Lib.N21_2FinCE
import IGBlueprint.Lib.N27_3K1Fib
import IGBlueprint.Lib.N21_3Lim
import IGBlueprint.Lib.N29_7FinDense

/-!
# Node 29.8, from the plane to the fibres: a Green law in the fibres

`green_fibre`: a conditional Green law with mean zero, given a point `a` and a record `R` of the second coordinate,
is for almost every `a` a conditional Green law given `R` under the law of the second coordinate over `a`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Plane
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N29_7Fin LQGMetric.MarkovGermVer LQGMetric

/-- The complement of `A` is closed, connected, and contains the origin and another point. -/
structure Hol (A : Set ℂ) : Prop where
  closed : IsClosed Aᶜ
  conn : IsConnected Aᶜ
  zero : (0 : ℂ) ∈ Aᶜ
  pt : ∃ z ∈ Aᶜ, z ≠ 0

theorem Hol.pit {A : Set ℂ} (h : Hol A) (hA : A.Nonempty) : Pit A := ⟨h.closed, h.conn, h.zero, h.pt, hA⟩

theorem greenCov_empty (φ ψ : ℂ → ℝ) : greenCov ∅ φ ψ = 0 := by
  have h0 : ∀ (V : Set (ℂ → ℝ)) (ν : Measure ℂ), QuantumZipper.dualNormSq ∅ V ν = 0 := fun V ν => by
    refine le_antisymm (iSup₂_le fun f hf => ?_) bot_le
    have h := hf.2
    simp only [QuantumZipper.dirichletEnergyOn, Measure.restrict_empty, integral_zero_measure, mul_zero,
      lt_self_iff_false] at h
  show QuantumZipper.zeroGFFTestCov ∅ φ ψ = 0
  simp only [QuantumZipper.zeroGFFTestCov, QuantumZipper.dualCov, h0, ENNReal.toReal_zero,
    sub_zero, zero_div, add_zero]

theorem Hol.cov_nonneg {A : Set ℂ} (h : Hol A) (φ : TestC) : 0 ≤ greenCov A φ φ := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [greenCov_empty]
  · have := (h.pit hA).anch
    have h1 : greenCov A φ φ = ‖rz (h.pit hA).op φ‖ ^ 2 := by rw [← gc_self this]; rfl
    rw [h1]; positivity

theorem Hol.tendsto {A : Set ℂ} (hA : Hol A) {χ : ℕ → TestC} {φ : TestC} {b : ℕ → ℝ} {R : ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (hdv : ∀ i z, |χ i z - φ z| ≤ b i)
    (hoff : ∀ i, ∀ z ∉ Metric.closedBall (0 : ℂ) R, χ i z = 0) (hφ : ∀ z ∉ Metric.closedBall (0 : ℂ) R, φ z = 0) :
    Tendsto (fun i => greenCov A (χ i) (χ i)) atTop (𝓝 (greenCov A φ φ)) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp only [greenCov_empty]; exact tendsto_const_nhds
  · exact green_of_unif (hA.pit hne) hb hdv hoff hφ

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z]

/-- **A Green law with mean zero in the fibres.** -/
theorem green_fibre {ν : Measure X} [IsProbabilityMeasure ν] {κ : Kernel X Y} [IsMarkovKernel κ] {R : Y → Z}
    (hR : Measurable R) {D : Y → PlaneField} (hD : Measurable D) {A : X → Y → Set ℂ}
    (hA : ∀ᵐ x ∂ν, ∀ᵐ y ∂κ x, Hol (A x y))
    (hG : GreenGiven (ν ⊗ₘ κ) (readSigma (ν ⊗ₘ κ) fun z : X × Y => (z.1, R z.2)) (fun z => D z.2) (fun _ => 0)
      fun z => A z.1 z.2) :
    ∀ᵐ x ∂ν, GreenGiven (κ x) (readSigma (κ x) R) D (fun _ => 0) (A x) := by
  have hf : ∀ φ : TestC, Measurable fun y => cis (D y φ) := fun φ =>
    N27_1Fin.cis_cont.measurable.comp ((measurable_distOn_apply φ).comp hD)
  have hH : Measurable fun z : X × Y => (z.1, R z.2) := measurable_fst.prodMk (hR.comp measurable_snd)
  have key : ∀ φ : TestC, ∀ᵐ x ∂ν, condExp (readSigma (κ x) R) (κ x) (fun y => cis (D y φ)) =ᵐ[κ x]
      fun y => charGaussian 0 (greenCov (A x y) φ φ) := by
    intro φ
    have hf2 : Measurable fun z : X × Y => cis (D z.2 φ) := (hf φ).comp measurable_snd
    have hi : Integrable (fun z : X × Y => cis (D z.2 φ)) (ν ⊗ₘ κ) :=
      Integrable.of_bound hf2.aestronglyMeasurable 1 (ae_of_all _ fun x => (N27_1Fin.norm_cis_one _).le)
    obtain ⟨g, hg, hgb, hce⟩ := N21_2Fin.exists_CE (P := ν ⊗ₘ κ) hH.aemeasurable hf2.aemeasurable
      (ae_of_all _ fun x => (N27_1Fin.norm_cis_one _).le)
    have hgi : Integrable (fun z : X × Y => g (z.1, R z.2)) (ν ⊗ₘ κ) :=
      Integrable.of_bound (hg.comp hH).aestronglyMeasurable 1 (ae_of_all _ fun x => hgb _)
    have h1 := N21_2Fin.CE.condExp hH.aemeasurable hi hg hgi hce
    have h2 : ∀ᵐ z ∂ν ⊗ₘ κ, g (z.1, R z.2) = charGaussian 0 (greenCov (A z.1 z.2) φ φ) :=
      h1.symm.trans (hG.2.2 φ)
    have h3 := N21_2Fin.CE.fiber (hR.comp measurable_snd) hf2 (fun x => (N27_1Fin.norm_cis_one _).le) hg hgb hce
    filter_upwards [h3, Measure.ae_ae_of_ae_compProd h2] with x h4 h5
    have h6 := N21_2Fin.CE.condExp (P := κ x) hR.aemeasurable
      (Integrable.of_bound (hf φ).aestronglyMeasurable 1 (ae_of_all _ fun x => (N27_1Fin.norm_cis_one _).le))
      (hg.comp measurable_prodMk_left)
      (Integrable.of_bound ((hg.comp measurable_prodMk_left).comp hR).aestronglyMeasurable 1
        (ae_of_all _ fun x => hgb _)) h4
    exact h6.trans h5
  have key2 : ∀ᵐ x ∂ν, ∀ j : ℕ × ℕ, condExp (readSigma (κ x) R) (κ x) (fun y => cis (D y (gen ⊤ j))) =ᵐ[κ x]
      fun y => charGaussian 0 (greenCov (A x y) (gen ⊤ j) (gen ⊤ j)) := ae_all_iff.2 fun j => key _
  filter_upwards [key2, hA] with x h1 h2
  refine ⟨aemeasurable_const, fun B hB => ?_, fun φ => ?_⟩
  · by_cases h0 : (0 : PlaneField) ∈ B
    · rw [show (fun _ : Y => (0 : PlaneField)) ⁻¹' B = univ from eq_univ_of_forall fun _ => h0]
      exact ⟨univ, MeasurableSet.univ, ae_of_all _ fun _ => Iff.rfl⟩
    · rw [show (fun _ : Y => (0 : PlaneField)) ⁻¹' B = ∅ from eq_empty_of_forall_notMem fun _ => h0]
      exact ⟨∅, @MeasurableSet.empty _ (readSigma (κ x) R), ae_of_all _ fun _ => Iff.rfl⟩
  · obtain ⟨n, k, b, hb, hφ, hoff, hdv, hlim⟩ := exists_gen_in ⊤ φ (fun _ _ => trivial)
    obtain ⟨r, hr⟩ := (exhaustK (⊤ : Opens ℂ) n).isCompact.isBounded.subset_closedBall 0
    have hc : Continuous fun v : ℝ => charGaussian 0 v := by unfold charGaussian; fun_prop
    refine N21_3.condExp_eq_of_tendsto (N42_1Fin.readSigma_le R) (f := fun i y => cis (D y (gen ⊤ (n, k i))))
      (c := fun i y => charGaussian 0 (greenCov (A x y) (gen ⊤ (n, k i)) (gen ⊤ (n, k i)))) ?_
      (fun i y => (N27_1Fin.norm_cis_one _).le) (ae_of_all _ fun y => (N27_1Fin.cis_cont.tendsto _).comp (hlim (D y)))
      (fun i => h1 _) ?_ ?_
    · exact fun i => Integrable.of_bound (hf _).aestronglyMeasurable 1 (ae_of_all _ fun x => (N27_1Fin.norm_cis_one _).le)
    · exact fun i => h2.mono fun y hy => N21_3.norm_charGaussian_le (hy.cov_nonneg _)
    · filter_upwards [h2] with y hy
      exact (hc.tendsto _).comp (hy.tendsto hb hdv (fun i z hz => hoff i z fun h => hz (hr h))
        fun z hz => hφ z fun h => hz (hr h))

end IGBlueprint.Lib.N29_8Plane
