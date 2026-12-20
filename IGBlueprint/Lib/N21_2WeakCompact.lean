import IGBlueprint.Lib.N21_1DiskWeakMean
import Mathlib.Analysis.LocallyConvex.Barrelled

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric
open scoped NNReal ENNReal Real Classical Distributions
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair

/-- A weakly continuous field path on a compact interval satisfies
one local test seminorm bound throughout the interval. -/
theorem weak_mean_compact_bound (M : ℝ≥0→DiskField)
    (hM : ∀ φ : DiskTest,Continuous (fun t=>M t φ)) (N n : ℕ) :
    ∃ k : ℕ,∀ t≤(N:ℝ≥0),∀ c : CoordJ,tsupport (comb dWin c : ℂ→ℝ)⊆exhaustK dWin n →
      |M t (comb dWin c)|≤(k:ℝ)*diskCoordNorm n k c := by
  let E := 𝓓^{⊤}_{exhaustK dWin n}(ℂ,ℝ)
  let L (t : Icc (0:ℝ≥0) N) : E→L[ℝ] ℝ := (M t.1).comp (iotaK dWin n)
  let q (t : Icc (0:ℝ≥0) N) : Seminorm ℝ E := (normSeminorm ℝ ℝ).comp (L t).toLinearMap
  have hq (t : Icc (0:ℝ≥0) N) : Continuous (q t) := continuous_norm.comp (L t).continuous
  have hb : BddAbove (range q) := by
    rw [Seminorm.bddAbove_range_iff]
    intro x
    have hc : ContinuousOn (fun t : ℝ≥0=>|M t (iotaK dWin n x)|) (Icc 0 N) := (hM _).abs.continuousOn
    have h := (isCompact_Icc.image_of_continuousOn hc).bddAbove
    apply h.mono
    rintro _ ⟨t,rfl⟩
    exact ⟨t.1,t.2,by rfl⟩
  have hqc : Continuous ⇑(⨆ t,q t) := by rw [Seminorm.coe_iSup_eq hb]; exact Seminorm.continuous_iSup _ hq hb
  obtain ⟨s,C,_,hC⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms' ℝ ℂ ℝ ⊤ (exhaustK dWin n)) (⨆ t,q t) hqc
  let k := max ⌈(C:ℝ)⌉₊ (s.sup id)
  refine ⟨k,fun t ht c hc=>?_⟩
  let x := mkT dWin (comb dWin c) hc
  have h1 : |M t (comb dWin c)| = q ⟨t,zero_le,ht⟩ x := by
    have he : iotaK dWin n x=comb dWin c := by ext; rfl
    simp only [q,L,Seminorm.comp_apply,coe_normSeminorm,Real.norm_eq_abs]
    change _=|M t (iotaK dWin n x)|
    rw [he]
  have h2 : q ⟨t,zero_le,ht⟩ x ≤ (⨆ t,q t) x := (le_ciSup hb _) x
  have h3 : (s.sup (ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK dWin n))) x ≤
      ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK dWin n) k x :=
    (Finset.sup_le fun i hi=>supSeminorm_mono _ ((Finset.le_sup (f:=id) hi).trans (le_max_right _ _))) x
  have h4 : (C:ℝ)≤k := (Nat.le_ceil _).trans (by exact_mod_cast le_max_left ⌈(C:ℝ)⌉₊ (s.sup id))
  rw [h1,diskCoordNorm,dif_pos hc]
  exact h2.trans ((hC x).trans ((mul_le_mul_of_nonneg_left h3 C.2).trans (mul_le_mul_of_nonneg_right h4 (apply_nonneg _ _))))

end IGBlueprint.Lib.N21_2
