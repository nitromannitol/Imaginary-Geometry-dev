import IGBlueprint.Lib.N43_3FinRslChr
import IGBlueprint.Lib.N43_3FinMeaA
import IGBlueprint.Lib.N43_2FinCopy
import IGBlueprint.Lib.N27_1FinRdF
import IGBlueprint.Lib.N29_8FinCnd
import IGBlueprint.Lib.N21_1PairRecordCode

/-!
# Node 43.3, the field in the slit chart: from the arcs to the conditional law

`all_tests`: for almost every value of the ray, the characters of the field given the ray are Gaussian for all tests at once.
`lawStep_of`: with the measurability `MeaStep` of the field in the slit chart, this gives `LawStep`. The kernel of the word
is measurable for the law of the ray because it is almost surely the conditional law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin.Rst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (fib gc integral_fib integrable_cis given_of_fibers condExp_readSigma readSigma_mono_of
  measurable_cis continuous_cis exists_seq_gen tendsto_cov_gen cov_tendsto)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)

/-- **Measurability of the field in the slit chart.** -/
def MeaStep : Prop :=
  ∀ (K : ℝ) (w : Word) (z : ℂ), 8 ≤ K → w.twoEnded K → z ∈ H →
    (∀ᵐ h ∂(w.unsigned K).law, Wrong (inp K w z h) → Arc (inp K w z h) ∧ (slitOf z (ray K w z h)).valid (inp K w z h)) →
    AEMeasurable (fun h => (slitOf z (ray K w z h)).actual (inp K w z h))
      ((w.unsigned K).law.restrict {h | Wrong (inp K w z h)})

/-! ### All tests at once -/

section Tests

variable {P : Measure HField} [IsProbabilityMeasure P] {C : Type} [MeasurableSpace C] {d : HField → C}

/-- **All tests at once.** -/
theorem all_tests (hd : Measurable d) {M : HField → HField} {A : HField → Set ℂ}
    (hA : ∀ᵐ h ∂P, IsOpen (A h) ∧ A h ⊆ H)
    (hG : ∀ φ : HTest, P[fun h : HField => cis (h φ) | observed d] =ᵐ[P] fun h => charGaussian (M h φ) (greenCov (A h) φ φ)) :
    ∀ᵐ h₀ ∂P, ∀ φ : HTest, ∫ h : HField, cis (h φ) ∂fib P d h₀ = charGaussian (M h₀ φ) (greenCov (A h₀) φ φ) := by
  have h1 : ∀ᵐ h₀ ∂P, ∀ j : ℕ × ℕ, ∫ h : HField, cis (h (LQGMetric.distGen hWin j)) ∂fib P d h₀ =
      charGaussian (M h₀ (LQGMetric.distGen hWin j))
        (greenCov (A h₀) (LQGMetric.distGen hWin j) (LQGMetric.distGen hWin j)) := by
    rw [ae_all_iff]; intro j
    filter_upwards [hG (LQGMetric.distGen hWin j), integral_fib hd (integrable_cis (P := P)
      (LQGMetric.measurable_distOn_apply (LQGMetric.distGen hWin j)).aestronglyMeasurable)] with h₀ b1 b2
    rw [← b2]; exact b1
  filter_upwards [h1, hA] with h₀ a1 a2 φ
  obtain ⟨j, hj⟩ := exists_seq_gen φ
  have hm : ∀ φ : HTest, Measurable fun h : HField => cis (h φ) := fun φ =>
    measurable_cis.comp (LQGMetric.measurable_distOn_apply φ)
  have t1 : Tendsto (fun n => ∫ h : HField, cis (h (LQGMetric.distGen hWin (j n))) ∂fib P d h₀) atTop
      (𝓝 (∫ h : HField, cis (h φ) ∂fib P d h₀)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (hm _).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun h => ?_) (ae_of_all _ fun h => ?_)
    · unfold cis; rw [Complex.norm_exp_ofReal_mul_I]
    · exact (continuous_cis.tendsto _).comp ((h.continuous.tendsto φ).comp hj)
  have hcc : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
  have t2 := (hcc.tendsto _).comp ((((M h₀).continuous.tendsto φ).comp hj).prodMk_nhds
    (cov_tendsto a2.1 a2.2 (tendsto_cov_gen hj a2.1 a2.2) φ).1)
  refine tendsto_nhds_unique (t1.congr fun n => ?_) t2
  rw [a1]; rfl

end Tests

/-! ### The assembly -/

theorem isOpen_off (c : Curve) : IsOpen (H \ c.finiteTrace) :=
  QuantumZipper.isOpen_H.sdiff (N14_1.isClosed_finiteTrace c)

/-- The event of a wrong landing. -/
theorem null_wrong {K : ℝ} {w : Word} {z : ℂ} (hK : 8 ≤ K) (hz : z ∈ H) :
    NullMeasurableSet {h | Wrong (inp K w z h)} (w.unsigned K).law := by
  have h1 : AEMeasurable (fun h => (inp K w z h).land .left) (w.unsigned K).law := aem_land hK hz .left
  have h2 : MeasurableSet {x : ℝ | 0 < x ∧ w.cum .right |x| < 0} :=
    (measurableSet_lt measurable_const measurable_id).inter (measurableSet_lt (mea_cum w .right) measurable_const)
  refine (h1.nullMeasurableSet_preimage h2).congr (ae_of_all _ fun h => propext ?_)
  show (0 < (inp K w z h).x ∧ w.cum .right |(inp K w z h).x| < 0) ↔ (0 < (inp K w z h).x ∧ w.cum .right (inp K w z h).x < 0)
  exact and_congr_right fun h0 => by rw [abs_of_pos h0]

theorem lawStep_of (hMea : MeaStep) : LawStep := by
  intro K w z M hK hw hz P R c hG hH hRun hWr
  have hk := (dual_flowing hK).1
  have hb := steps_valid K w
  have hP : IsProbabilityMeasure P := N43_2Fin.isProb_law hk hb
  have hR : Measurable R := mea_incoming (w := w) hK hz .left
  have hgood : ∀ᵐ h ∂P, ∀ n, R h n ∈ N22_1Fin.Good :=
    (N43_2Fin.ae_rg_half (θ := Side.θ .left) hk hb hz).mono fun h hh n => (hh.adm n).good
  let d : HField → RayStd := fun h => encR (R h)
  have hd : Measurable d := measurable_encR.comp hR
  have hdR : ∀ᵐ h ∂P, R h = decR (d h) := hgood.mono fun h hh => (decR_encR hh).symm
  have hsig : readSigma P R = readSigma P d :=
    le_antisymm (readSigma_mono_of measurable_decR hdR) (readSigma_mono_of measurable_encR (ae_of_all _ fun _ => rfl))
  have hW : ∀ᵐ h ∂P, Wrong (inp K w z h) → Arc (inp K w z h) ∧ (slitOf z (R h)).valid (inp K w z h) :=
    hWr.mono fun h hh h' => ⟨(hh h').1, (hh h').2.1⟩
  have hm := hMea K w z hK hw hz hW
  set E : Set HField := {h | Wrong (inp K w z h)} with hE
  let y : Ray → ℝ := fun γ => (value (Ray.limitPath hWin z γ).finish).re
  let W' : Set Ray := {γ | 0 < y γ ∧ w.cum .right (y γ) < 0}
  have hER : ∀ h, h ∈ E ↔ R h ∈ W' := fun h => Iff.rfl
  have hEm : NullMeasurableSet E P := null_wrong hK hz
  -- a version of the field on the whole space
  let G₀ : HField → HField := fun h => (slitOf z (R h)).actual (inp K w z h)
  obtain ⟨G, hGm, hGe⟩ : ∃ G : HField → HField, Measurable G ∧ ∀ᵐ h ∂P, h ∈ E → G₀ h = G h :=
    ⟨hm.mk _, hm.measurable_mk, (ae_restrict_iff'₀ hEm).1 hm.ae_eq_mk⟩
  -- the fibers
  have hchar : ∀ φ : HTest, P[fun h : HField => cis (h φ) | observed d] =ᵐ[P]
      fun h => charGaussian (M h φ) (greenCov (H \ (c h).finiteTrace) φ φ) := fun φ => by
    have h1 := hG.2.2 φ
    rw [hsig] at h1
    exact (condExp_readSigma hd (integrable_cis (P := P)
      (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable)).symm.trans h1
  have hall := all_tests hd (A := fun h => H \ (c h).finiteTrace) (ae_of_all _ fun h => ⟨isOpen_off _, sdiff_subset⟩) hchar
  have hconst : ∀ᵐ h₀ ∂P, ∀ᵐ h ∂fib P d h₀, R h = R h₀ := by
    filter_upwards [InteractingSLE.Exist.Staged.ae_ae_eq_of_comap (P := P) hd,
      CondKernelAe.ae_ae_condExpKernel (m := observed d) hdR, hdR] with h₀ a1 a2 a3
    filter_upwards [a1, a2] with h e1 e2
    rw [e2, e1, ← a3]
  have hfib : ∀ᵐ h₀ ∂P, h₀ ∈ E → (fib P d h₀).map G = (wordOf K w z (R h₀)).field (dual K) := by
    filter_upwards [hall, hconst, hWr, hH, CondKernelAe.ae_ae_condExpKernel (m := observed d) hGe,
      CondKernelAe.ae_ae_condExpKernel (m := observed d) hW] with h₀ a1 a2 a3 a4 a5 a6 hE0
    obtain ⟨b1, b2, b3, b4⟩ := a3 hE0
    have b2' : (slitOf z (R h₀)).valid (inp K w z h₀) := b2
    have h1 := fiber_law (κ := fib P d h₀) (a := inp K w z h₀) hk.1 b1 b2' b3 a1 a4 b4
    refine Eq.trans (Measure.map_congr ?_) h1
    filter_upwards [a2, a5, a6] with h e1 e2 e3
    have hEh : h ∈ E := by rw [hER, e1, ← hER]; exact hE0
    obtain ⟨c1, c2⟩ := e3 hEh
    rw [← e2 hEh]
    show (slitOf z (R h)).actual (inp K w z h) = _
    rw [actual_eq c1 c2, e1]
    rfl
  -- the kernel of the word
  have hKm : AEMeasurable (fun γ => (wordOf K w z γ).field (dual K)) ((P.restrict E).map R) := by
    let κ : Kernel RayStd HField := (condDistrib (id : HField → HField) d P).map G
    have h1 : ∀ᵐ h ∂P, κ (d h) = (fib P d h).map G := by
      filter_upwards [N21_1Pair.condDistrib_id_eq_condExpKernel (P := P) hd] with h e
      exact (Kernel.map_apply _ hGm _).trans (congrArg (Measure.map G) e)
    have h3 : ∀ᵐ h ∂P.restrict E, (fun γ => κ (encR γ) = (wordOf K w z γ).field (dual K)) (R h) := by
      refine (ae_restrict_iff'₀ hEm).2 ?_
      filter_upwards [h1, hfib] with h e1 e2 hh
      exact e1.trans (e2 hh)
    have hs : N22_1Fin.StdAe ((P.restrict E).map R) := N27_1Fin.stdAe_nice
      ((ae_map_iff hR.aemeasurable N29_8Fin.meas_goodSeq).2 (ae_restrict_of_ae hgood))
    exact ⟨fun γ => κ (encR γ), κ.measurable.comp measurable_encR,
      (N22_1Fin.ae_map_of_ae' (p := fun γ => κ (encR γ) = (wordOf K w z γ).field (dual K)) hR (N26_1Fin.stdAe_std _) hs
        h3).mono fun _ h => h.symm⟩
  -- the conditional law
  have key : Given (P.restrict E) R G fun γ => (wordOf K w z γ).field (dual K) := by
    refine given_of_fibers (d := d) hEm hR.aemeasurable hGm.aemeasurable hKm (fun γ => N7_1F.isProb_word _ _) ?_
    filter_upwards [hconst, hfib] with h₀ a1 a2
    exact ⟨a1.mono fun h e => ⟨by rw [hER, hER, e], e⟩, a2⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := key
  have hae : ∀ᵐ h ∂P.restrict E, G h = G₀ h := (ae_restrict_iff'₀ hEm).2 (hGe.mono fun h e hh => (e hh).symm)
  refine ⟨k1, k2.congr hae, k3, k4, fun A B hA hB => (measure_congr ?_).trans (k5 A B hA hB)⟩
  filter_upwards [hae] with h e
  refine propext ?_
  show _ ∧ G₀ h ∈ B ↔ _ ∧ G h ∈ B
  rw [e]

end IGBlueprint.Lib.N43_3Fin.Rst
