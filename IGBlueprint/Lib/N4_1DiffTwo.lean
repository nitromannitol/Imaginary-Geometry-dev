import IGBlueprint.Lib.N4_1DiffOne
import IGBlueprint.Lib.N4_1PartsDefs

/-! # Node 4.1, fact 5: the mean of one side is the limit of the active means of the pieces

`tendsto_sum_cmT`: see `N4_1DiffOne`. `ev_of_good`: a good evolution of the split is an evolution in the
sense of `Ev`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N4_1Diff

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  IGBlueprint.Lib.N2_2Integrand QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito
  IGBlueprint.Lib.N4_1Parts

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ}

/-- The tested mean at a stop is the mean minus the integral. -/
theorem hasMean_eq (hC : Ev q w P F X B) {σ : Ω → ℝ≥0} (hσ : IsStoppingTime (filt F P) (stopE σ))
    {φ : HTest} {m : Ω → ℝ} (hm : HasMean q w P X B σ φ m) :
    ∀ᵐ ω ∂P, m ω = meanD w q φ - ilimF hC hσ φ ω := by
  have h1 : TendstoInMeasure P (predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) φ) B
      (stopE σ)) atTop (ilimF hC hσ φ) := by
    refine (ilimF_spec hC hσ φ).2.2.congr_left fun n => ?_
    obtain ⟨-, hG0, -⟩ := goodSet_spec hC
    obtain ⟨-, hB0, -⟩ := contSet_spec hC
    filter_upwards [ae_iff.2 hG0, ae_iff.2 hB0] with ω hω hω'
    rw [predictableSum_eq_predSum _ B (contSet P B) (stopE σ) n hω']
    simp only [predSum, elemSum, coef, noiseC]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine avgB_congr fun u hu _ => ?_
    simp only [integrand, against_chordPoisson_eq X (goodSet P X) hω
      ((N2_2Avg.grid_nonneg n (i - 1)).trans hu.le)]
  filter_upwards [tendstoInMeasure_ae_unique hm h1] with ω hω
  rw [meanD_apply]
  simp only [against] at hω
  linarith

theorem ev_of_good (h : Good q w P F X B) : Ev q w P F X B := by
  refine ⟨h.evol.1, ⟨h.evol.2, trivial⟩, ?_⟩
  filter_upwards [h.reg] with ω hω
  exact hω.2.1

/-- **One side.** -/
theorem tendsto_sum_cmT (hC : Ev q w P F X B) (hq : 0 < q) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (filt F P) (stopE σ)) {φ : HTest} {m : Ω → ℝ} (hm : HasMean q w P X B σ φ m)
    {ι : ℕ → Type} [∀ k, Fintype (ι k)] {ψ : ∀ k, ι k → HTest} {T : ∀ k, ι k → Ω → ℝ≥0}
    (hsum : ∀ k z, ∑ i, ψ k i z = φ z) (habs : ∀ k z, ∑ i, |ψ k i z| ≤ |φ z|)
    (hp : ∀ k i, ∃ G δ R N, IsProt P F q w X B (ψ k i) (T k i) G δ R N)
    (hTσ : ∀ k i, ∀ᵐ ω ∂P, T k i ω ≤ σ ω)
    (hex : ∀ᵐ ω ∂P, ∀ u : ℝ, 0 < u → u < σ ω → ∀ z, φ z ≠ 0 →
      pkW (drvW X) (drvζ X) (goodSet P X) u (z, ω) ≠ 0 →
      ∀ᶠ k in atTop, ∀ i, ψ k i z ≠ 0 → u < T k i ω) :
    TendstoInMeasure P (fun k ω => ∑ i, cmT q w X (T k i) (ψ k i) ω) atTop m := by
  have : IsProbabilityMeasure P := hC.1
  have hY := isSqMart_noiseC hC hσ
  have hT : ∀ k i, IsStoppingTime (filt F P) (stopE (T k i)) := fun k i => by
    obtain ⟨G, δ, R, N, h⟩ := hp k i; exact h.stopE_stop
  have hE := tendsto_energy hC hσ.measurable' hsum habs hT hex
  set J := ilimF hC hσ φ with hJ
  set I : ∀ k, ι k → Ω → ℝ := fun k i => ilimF hC (hT k i) (ψ k i) with hI
  have sJ : SI (filt F P) P (stoppedProcess (noiseC P B) (stopE σ)) (integrand P X φ) J := by
    obtain ⟨h1, h2, -⟩ := ilimF_spec hC hσ φ
    exact ⟨⟨_, isIntegrand_coupling hC φ⟩, h1, h2⟩
  have sI : ∀ k, SI (filt F P) P (stoppedProcess (noiseC P B) (stopE σ))
      (fun ω u => ∑ i, cutG (integrand P X (ψ k i)) (T k i) ω u) (∑ i, I k i) := fun k =>
    SI.sum hY Finset.univ fun i => by
      obtain ⟨G, δ, R, N, h⟩ := hp k i; exact si_cut hC hσ h (hTσ k i)
  have sD := fun k => sJ.add hY (sI k).neg
  have hL2 : Tendsto (fun k => ∫ ω, (J + -∑ i, I k i) ω ^ 2 ∂P) atTop (𝓝 0) :=
    hE.congr fun k => ((sD k).integral_sq hY hσ.measurable').symm
  -- the sum of the active means
  have hsumD : ∀ k, ∑ i, meanD w q (ψ k i) = meanD w q φ := fun k => by
    rw [← map_sum]
    congr 1
    refine DFunLike.ext _ _ fun z => ?_
    rw [← hsum k z]
    simp
  have hcm : ∀ k, ∀ᵐ ω ∂P, (∑ i, cmT q w X (T k i) (ψ k i) ω) - m ω = (J + -∑ i, I k i) ω := fun k => by
    have h1 : ∀ᵐ ω ∂P, ∀ i, cmT q w X (T k i) (ψ k i) ω = meanD w q (ψ k i) - I k i ω :=
      ae_all_iff.2 fun i => by
        obtain ⟨G, δ, R, N, h⟩ := hp k i; exact prot_cmT_eq h hC hq
    filter_upwards [h1, hasMean_eq hC hσ hm] with ω e1 e2
    rw [e2]
    simp only [e1, Finset.sum_sub_distrib, hsumD, Pi.add_apply, Pi.neg_apply, Finset.sum_apply]
    ring
  have hmeas : ∀ k, MemLp (J + -∑ i, I k i) 2 P := fun k => (sD k).mem
  have hin : TendstoInMeasure P (fun k => J + -∑ i, I k i) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun k => (hmeas k).aestronglyMeasurable)
      aestronglyMeasurable_const ?_
    have e : ∀ k, eLpNorm (J + -∑ i, I k i - 0) 2 P =
        ENNReal.ofReal ((∫ ω, (J + -∑ i, I k i) ω ^ 2 ∂P) ^ (1 / 2 : ℝ)) := fun k => by
      rw [sub_zero, (hmeas k).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      simp
    simp only [e]
    have := (hL2.rpow_const (p := (1 / 2 : ℝ)) (Or.inr (by norm_num)))
    rw [Real.zero_rpow (by norm_num)] at this
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp this
    rw [ENNReal.ofReal_zero] at h2
    exact h2
  intro ε hε
  refine (hin ε hε).congr fun k => measure_congr ?_
  filter_upwards [hcm k] with ω hω
  apply propext
  show ε ≤ edist ((J + -∑ i, I k i) ω) 0 ↔ ε ≤ edist (∑ i, cmT q w X (T k i) (ψ k i) ω) (m ω)
  rw [← hω, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, sub_zero]

end IGBlueprint.Lib.N4_1Diff
