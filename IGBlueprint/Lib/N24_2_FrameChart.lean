import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N24_2_RestLaw
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N25_5BankDenseMoment
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N77_5Cond
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N24_2_FieldLaw
import IGBlueprint.Lib.N21_1DiskHarmonicAE
import IGBlueprint.Lib.N21_2SupportRead
import IGBlueprint.Lib.N25_6ProjectionMeasure
import IGBlueprint.Lib.N24_2_Frame

/-! An orthonormal frame in the continuation disk is carried by the conformal chart to an
orthonormal frame in the ambient disk; the harmonic shift only adds a constant to the
remainder. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.RadSew
open LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

private theorem energy_ext (A : Set ℂ) (f : ℂ → ℝ) (hf : tsupport f ⊆ A) :
    energy A f = energy univ f := by
  have h (B : Set ℂ) (hB : tsupport f ⊆ B) :
      (∫ z in B, ‖fderiv ℝ f z‖ ^ 2) = ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h' => hz (hB h')), norm_zero]
    simp
  show (2 * Real.pi)⁻¹ * (∫ z in A, ‖fderiv ℝ f z‖ ^ 2) =
    (2 * Real.pi)⁻¹ * ∫ z in univ, ‖fderiv ℝ f z‖ ^ 2
  rw [h A hf, h univ (subset_univ _)]

private theorem dirPair_ext {A B : Set ℂ} (f g : ℂ → ℝ) (hfA : tsupport f ⊆ A)
    (hgA : tsupport g ⊆ A) (hfB : tsupport f ⊆ B) (hgB : tsupport g ⊆ B) :
    dirPair A f g = dirPair B f g := by
  have hadd (E : Set ℂ) (hf : tsupport f ⊆ E) (hg : tsupport g ⊆ E) :
      tsupport (f + g) ⊆ E :=
    (tsupport_add f g).trans (union_subset hf hg)
  unfold dirPair
  rw [energy_ext A _ (hadd A hfA hgA), energy_ext A f hfA, energy_ext A g hgA,
    energy_ext B _ (hadd B hfB hgB), energy_ext B f hfB, energy_ext B g hgB]

theorem frame_chart {r : Radial} (hc : Continuous r.W) (a : CircleWord) (q b : ℝ)
    (s t : ℝ≥0) {n : ℕ} (v : Fin n → DiskTest) (hv : OrthonormalTests v)
    (hs : ∀ i, tsupport (⇑(v i)) ⊆ (r.rest s).dom t) :
    ∃ w : Fin n → DiskTest, OrthonormalTests w ∧
      (∀ i, tsupport (⇑(w i)) ⊆ r.dom (s+t)) ∧
      (∀ h : DiskField, ∀ i,
        r.rechart (a.strength q) (chi q) b s h (dirTest (v i)) = h (dirTest (w i))) ∧
      ∀ φ : DiskTest, ∃ (ψ : DiskTest) (d : ℝ), ∀ h : DiskField,
        remEval v φ (r.rechart (a.strength q) (chi q) b s h) = remEval w ψ h + d := by
  have hW := contW hc s
  let U : Window := ⟨r.dom s, RadGen.isOpen_radialDomain hW⟩
  have hdW : (dWin : Set ℂ) = D := points_diskWin
  have hU : U ≤ dWin := by
    change r.dom s ⊆ (dWin : Set ℂ)
    rw [hdW]
    exact fun _ hz => radialDomain_subset_D hz
  have hf : IsConformalBijection (r.inv s) dWin U := by
    constructor
    · rw [hdW]
      exact radialInv_differentiableOn hW
    · rw [hdW]
      exact RadGen.bijOn_radialInv hW
  have hg : IsConformalBijection (r.g s) U dWin := by
    constructor
    · exact fun z hz => (radialMap_deriv_inverse hW hz).differentiableAt.differentiableWithinAt
    · rw [hdW]
      exact (RadGen.bijOn_radialInv hW).symm (RadGen.invOn_radial hW).symm
  have hgf : ∀ x ∈ D, r.g s (r.inv s x) = x := fun x hx => (RadGen.invOn_radial hW).1 hx
  have hfmem : ∀ x ∈ D, r.inv s x ∈ (U : Set ℂ) := fun x hx =>
    (RadGen.bijOn_radialInv hW).mapsTo hx
  have hinv : ∀ z ∈ (U : Set ℂ), Function.invFunOn (r.inv s) (dWin : Set ℂ) z = r.g s z := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hf.2.surjOn hz
    rw [hf.2.injOn.leftInvOn_invFunOn hx, hgf x (hdW ▸ hx)]
  let wU : Fin n → Test U := fun i => N24_1.confCompTest hg (v i)
  let w : Fin n → DiskTest := fun i => IGBlueprint.asTest dWin (wU i)
  have hwc : ∀ i, (w i : ℂ → ℝ) = wU i := fun i =>
    funext (IGBlueprint.Lib.N4_7.asTest_apply hU (wU i))
  have hwS : ∀ i, tsupport (⇑(wU i)) ⊆ (U : Set ℂ) ∩ r.g s ⁻¹' (r.rest s).dom t :=
    fun i => N24_1.confCompTest_tsupport hg (v i) (hs i)
  -- the pointwise formula for the pushed test
  have hpush : ∀ (χ ψ : DiskTest),
      (∀ z : ℂ, ψ z = if z ∈ r.dom s then ‖deriv (r.g s) z‖^2*χ (r.g s z) else 0) →
      (ψ : ℂ → ℝ) = confPushTest hf χ := by
    intro χ ψ hψ
    funext z
    change ψ z = (U : Set ℂ).indicator (fun y =>
      ‖deriv (Function.invFunOn (r.inv s) (dWin : Set ℂ)) y‖^2 *
        χ (Function.invFunOn (r.inv s) (dWin : Set ℂ) y)) z
    by_cases hz : z ∈ r.dom s
    · have hzU : z ∈ (U : Set ℂ) := hz
      have hev : Function.invFunOn (r.inv s) (dWin : Set ℂ) =ᶠ[𝓝 z] r.g s :=
        Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds hzU) hinv
      rw [indicator_of_mem hzU, hψ z, if_pos hz, hev.deriv_eq, hinv z hzU]
    · rw [indicator_of_notMem (show z ∉ (U : Set ℂ) from hz), hψ z, if_neg hz]
  have hcomp : ∀ i, N24_1.confCompTest hf (wU i) = v i := by
    intro i
    ext x
    by_cases hx : x ∈ D
    · rw [N24_1.confCompTest_apply_of_mem hf (wU i) (hdW.symm ▸ hx),
        N24_1.confCompTest_apply_of_mem hg (v i) (hfmem x hx), hgf x hx]
    · have h1 : (N24_1.confCompTest hf (wU i)) x = 0 :=
        (N24_1.confCompTest hf (wU i)).zero_on_compl (fun h => hx (hdW ▸ h))
      have h2 : v i x = 0 := (v i).zero_on_compl (fun h => hx (hdW ▸ h))
      rw [h1, h2]
  have hco : ∀ (h : DiskField) (i : Fin n),
      r.rechart (a.strength q) (chi q) b s h (dirTest (v i)) = h (dirTest (w i)) := by
    intro h i
    obtain ⟨ψ, _, hread, _, _, _, hpt⟩ :=
      exists_diskRechartTest_read hc a q b 0 s (dirTest (v i))
    have hshift : against (diskRechartShift r a q b s) (dirTest (v i)) = 0 := by
      have hharm : InnerProductSpace.HarmonicOnNhd (diskRechartShift r a q b s) D := by
        have h1 := IGBlueprint.Lib.N21_1.harmonic_harmonic (r.atCut a s) q 0
        have h2 := LQGMetric.harmonicOnNhd_comp_holo (RadGen.isOpen_radialDomain hW)
          RadGen.isOpen_D (survivorMean_harmonic r hc a q b 0 s)
          (radialInv_differentiableOn hW) (fun _ hz => hfmem _ hz)
        have h3 := h1.sub h2
        intro z hz
        refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 (h3 z hz)
        filter_upwards [RadGen.isOpen_D.mem_nhds hz] with y hy
        have := radial_rechart_mean hc a q b 0 s hy
        change (r.atCut a s).harmonic q 0 y - r.survivorMean a q b 0 s (r.inv s y) =
          diskRechartShift r a q b s y
        unfold diskRechartShift
        linarith
      have hφ : (v i : ℂ → ℝ) ∈ QuantumZipper.zeroSpace D := ⟨(v i).contDiff, (v i).hasCompactSupport, by
        have hh : tsupport (v i) ⊆ points dWin := (v i).tsupport_subset
        rwa [points_diskWin] at hh⟩
      have h := HarmLoc.integral_mul_cmTest_of_harmonic RadGen.isOpen_D hharm
        (LQGMetric.MarkovZB.zsTest hφ) hφ.2.2
      unfold against
      simp_rw [(disk_dirTest_spec (v i)).1,
        IGBlueprint.Lib.N2_2Integrand.negLap_eq ((v i).contDiff.of_le (by simp))]
      exact h
    have hψ : ψ = dirTest (w i) := by
      have h1 := hpush _ ψ hpt
      have h2 := N24_1.confPushTest_dirTest hf (wU i)
      rw [hcomp i] at h2
      apply TestFunction.ext
      intro z
      rw [congrFun h1 z, h2, N24_1.dirTest_apply, N24_1.dirTest_apply, hwc i]
    rw [hread h, hshift, hψ, add_zero]
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [← hv i j]
    have hsub : ∀ k, tsupport (⇑(wU k)) ⊆ points U := fun k => (wU k).tsupport_subset
    have hsubd : ∀ k, tsupport (⇑(wU k)) ⊆ points dWin := fun k => (hsub k).trans hU
    rw [hwc i, hwc j, dirPair_ext (B := points U) _ _ (hsubd i) (hsubd j) (hsub i) (hsub j)]
    exact N24_1.dirPair_confCompTest hg (v i) (v j)
  · intro i z hz
    rw [hwc i] at hz
    exact (mem_radialDomain_add_iff (W := r.W)).2 (hwS i hz)
  · exact hco
  · intro φ
    obtain ⟨ψ, _, hread, _, _, _, hpt⟩ := exists_diskRechartTest_read hc a q b 0 s φ
    have hreg : ∀ i, regular dWin (w i) ψ = regular dWin (v i) φ := by
      intro i
      have hli (χ : DiskTest) : LocallyIntegrableOn (χ : ℂ → ℝ) (points dWin) :=
        χ.contDiff.continuous.locallyIntegrable.locallyIntegrableOn _
      rw [IGBlueprint.Lib.N25_2.regular_apply (hli (w i)),
        IGBlueprint.Lib.N25_2.regular_apply (hli (v i)), hpush φ ψ hpt,
        integral_mul_confPushTest hf]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change w i (r.inv s x) * φ x = v i x * φ x
      by_cases hx : x ∈ D
      · rw [hwc i, N24_1.confCompTest_apply_of_mem hg (v i) (hfmem x hx), hgf x hx]
      · have h0 : φ x = 0 := φ.zero_on_compl (fun h => hx (hdW ▸ h))
        simp [h0]
    refine ⟨ψ, against (diskRechartShift r a q b s) φ, fun h => ?_⟩
    unfold remEval
    rw [hread h]
    have hsum : (∑ i, r.rechart (a.strength q) (chi q) b s h (dirTest (v i)) *
          regular dWin (v i) φ) =
        ∑ i, h (dirTest (w i)) * regular dWin (w i) ψ :=
      Finset.sum_congr rfl fun i _ => by rw [hco h i, hreg i]
    rw [hsum]
    ring

end IGBlueprint.Lib.N24_2
