import IGBlueprint.Lib.N3_2ZhanTraceExhaustion
import InteractingSLE.Foundations.Loewner.CapacityEstimates
import InteractingSLE.Foundations.Loewner.HullFilling

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE QuantumZipper

/-- An infinite-capacity generating trace necessarily has points of
arbitrarily large modulus. The filled hull is used, so the conclusion
also holds without an injectivity premise. -/
theorem global_generating_trace_unbounded {w : ℝ≥0→ℝ} {η : ℝ≥0→ℂ}
    (hw : Continuous w) (hw0 : w 0=0) (hη : IsGeneratingTrace w ⊤ η) :
    ∀ R : ℝ,∃ t : ℝ≥0,R<‖η t‖ := by
  intro R
  by_contra! hb
  have hWc : Continuous (fun t : ℝ=>w t.toNNReal) := hw.comp continuous_real_toNNReal
  have hW0 : w (0:ℝ).toNNReal=0 := by simpa using hw0
  let t : ℝ≥0 := (R^2+1).toNNReal
  have ht : (t:ℝ)=R^2+1 := Real.coe_toNNReal _ (by positivity)
  have hηc : Continuous η := continuousOn_univ.1 (hη.2.1.mono fun u _=>le_top)
  have hK : IsCompact (η '' Icc 0 t) := isCompact_Icc.image hηc
  have hsub : η '' Icc 0 t⊆closedBall 0 R := by
    rintro _ ⟨u,_,rfl⟩
    exact mem_closedBall_zero_iff.2 (hb u)
  have hKsub : fwdHull (fun u : ℝ=>w u.toNNReal) t⊆closedBall 0 R := by
    have he := (fillH_eq_iff_isFilling_of_isClosed hK.isBounded hK.isClosed
      (fwdHull_mono.2 (t:ℝ))).1 (hη.2.2 t ENNReal.coe_lt_top)
    rw [he]
    exact fillH_subset_closedBall_zero (closure_minimal hsub isClosed_closedBall)
  have hcap := HPHull.hcap_le_rad_sq ⟨_,isHPHull_fwdHull hWc t.coe_nonneg⟩ (x:=0) hKsub
  rw [hcap_fwdHull hWc hW0 t.coe_nonneg,ht] at hcap
  nlinarith [sq_nonneg R]

/-- A continuous infinite-capacity trace has an actual sequence of
times tending to infinity whose physical values tend to infinity on
the sphere. -/
theorem global_trace_infinity_subsequence {w : ℝ≥0→ℝ} {η : ℝ≥0→ℂ}
    (hw : Continuous w) (hw0 : w 0=0) (hη : IsGeneratingTrace w ⊤ η) :
    ∃ t : ℕ→ℝ≥0,Tendsto t atTop atTop ∧ Tendsto (fun n=>‖η (t n)‖) atTop atTop := by
  have hηc : Continuous η := continuousOn_univ.1 (hη.2.1.mono fun u _=>le_top)
  have hex (n : ℕ) : ∃ t : ℝ≥0,(n:ℝ≥0)≤t ∧ (n:ℝ)≤‖η t‖ := by
    obtain ⟨M,hM⟩ := (isCompact_Icc (a:=0) (b:=(n:ℝ≥0))).exists_bound_of_continuousOn hηc.continuousOn
    obtain ⟨t,ht⟩ := global_generating_trace_unbounded hw hw0 hη (max M n)
    refine ⟨t,?_ ,(le_max_right _ _).trans ht.le⟩
    by_contra! h
    exact (not_lt_of_ge (hM t ⟨zero_le _,h.le⟩)) ((le_max_left _ _).trans_lt ht)
  choose t ht hηt using hex
  exact ⟨t,tendsto_atTop_mono ht tendsto_natCast_atTop_atTop,
    tendsto_atTop_mono hηt tendsto_natCast_atTop_atTop⟩

end IGBlueprint.Lib.N3_2
