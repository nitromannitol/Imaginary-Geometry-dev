import IGBlueprint.Lib.N14_1FinTrcCorDefs
import IGBlueprint.Lib.N12_2FinViwBal
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The two test functions of the gate lemma: `cutFn`, `angFn`
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N14_1FinTrcCor
open IGBlueprint IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTst

attribute [-instance] curveTopology

/-- A smooth function with compact support which is `1` on `K` and `0` off `V`. -/
theorem smooth_cut {K V : Set ℂ} (hK : IsCompact K) (hV : IsOpen V) (h : K ⊆ V) : ∃ (u : ℂ → ℝ) (E : ℝ), N14_1FinTrcFwd.Tfn u E ∧
    (∀ z ∈ K, u z = 1) ∧ (∀ z, z ∉ V → u z = 0) ∧ ∀ z, u z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) (hV.inter (Metric.isOpen_ball (x := (0 : ℂ)) (ε := R)))
    hK.isClosed (subset_inter h hR)
  refine ⟨χ, _, ⟨h1, ?_, le_rfl⟩, fun z hz => (h4 z).1 hz, fun z hz => ?_, fun z => h2 ⟨z, rfl⟩⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun z hz => ?_
    by_contra hn
    have : z ∈ Function.support χ := hn
    rw [h3] at this
    exact hz (Metric.ball_subset_closedBall this.2)
  · by_contra hn
    have : z ∈ Function.support χ := hn
    rw [h3] at this
    exact hz this.1

theorem cutFn : CutFn := fun K σ hK hσ => by
  let V : Set ℂ := {z | ∃ w ∈ K, sdist (pt z) (pt w) < σ}
  have hV : IsOpen V := by
    have e : V = ⋃ w ∈ K, {z : ℂ | sdist (pt w) (pt z) < σ} := by
      ext z; simp only [V, mem_ofPred_eq, mem_iUnion, exists_prop, CurveBorel.sdist_comm (pt z)]
    rw [e]
    exact isOpen_biUnion fun w _ => isOpen_lt ((N12_2Fin.sdist_cont (pt w)).comp OnePoint.continuous_coe) continuous_const
  obtain ⟨u, E, h1, h2, h3, h4⟩ := smooth_cut hK hV fun z hz => ⟨z, hz, by rw [CurveBorel.sdist_self]; exact hσ⟩
  refine ⟨u, E, h1, h2, fun q hq => ?_, fun q => ?_⟩
  · induction q using OnePoint.rec with
    | infty => rfl
    | coe z => exact h3 z fun ⟨w, hw, h⟩ => (hq w hw).not_gt h
  · induction q using OnePoint.rec with
    | infty => exact ⟨le_rfl, zero_le_one⟩
    | coe z => exact h4 z

theorem exp_inj {z w : ℂ} (h0 : 0 ≤ z.im) (h1 : z.im ≤ Real.pi) (h2 : 0 ≤ w.im) (h3 : w.im ≤ Real.pi)
    (e : Complex.exp z = Complex.exp w) : z = w := by
  have := Real.pi_pos
  rw [← Complex.log_exp (x := z) (by linarith) h1, e, Complex.log_exp (by linarith) h3]

theorem angFn : AngFn := fun b α α' _ hα hαα hα' => by
  let S : ℝ → ℝ → Set ℂ := fun c d => Icc (-b) b ×ℂ Icc c d
  have hS : ∀ c d, IsCompact (Complex.exp '' S c d) := fun c d => (isCompact_Icc.reProdIm isCompact_Icc).image Complex.continuous_exp
  obtain ⟨v, E, h1, h2, h3, -⟩ := smooth_cut (hS α' Real.pi) (hS 0 α).isClosed.isOpen_compl (by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    have := exp_inj hw.2.1 (hw.2.2.trans (hαα.le.trans hα')) (hα.trans (hαα.le.trans hz.2.1)) hz.2.2 e
    subst this
    linarith [hw.2.2, hz.2.1])
  obtain ⟨B, hB⟩ := (h1.supp.fderiv ℝ).exists_bound_of_continuous (h1.smooth.continuous_fderiv (by simp))
  obtain ⟨ρ, hρ⟩ := h1.supp.isCompact.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨v, E, B, ρ, h1, hB, fun z hz => mem_closedBall_zero_iff.1 (hρ hz), fun ζ hb i0 i1 => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact h3 _ fun hn => hn ⟨ζ, ⟨abs_le.1 hb, i0, h⟩, rfl⟩
  · exact h2 _ ⟨ζ, ⟨abs_le.1 hb, h, i1⟩, rfl⟩

end IGBlueprint.Lib.N14_1FinTrcCor
