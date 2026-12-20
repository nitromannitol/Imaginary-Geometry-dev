import IGBlueprint.Lib.N4_6TestCode
import IGBlueprint.Lib.N21_1DiskTestCont

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Distributions NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open LQGMetric

local instance (K : TopologicalSpace.Compacts ℂ) : MeasurableSpace 𝓓^{⊤}_{K}(ℂ,ℝ) := borel _
local instance (K : TopologicalSpace.Compacts ℂ) : BorelSpace 𝓓^{⊤}_{K}(ℂ,ℝ) := ⟨rfl⟩

/-- A pointwise Borel candidate for a smooth compactly supported test can
be approximated by Borel indices in the existing countable dense family.
On every fiber where it is a genuine test, convergence holds in the
actual smooth test topology. -/
theorem exists_diskTest_approx {Ω : Type} [MeasurableSpace Ω]
    {F : Ω → ℂ → ℝ} (hm : ∀ z,Measurable fun ω => F ω z) :
    ∃ A : ℕ → Ω → ℕ×ℕ,(∀ k,Measurable (A k)) ∧
      ∀ ω (φ : DiskTest),(∀ z,F ω z=φ z) → Tendsto (fun k => distGen dWin (A k ω)) atTop (𝓝 φ) := by
  choose T hTm hT using fun n => IGBlueprint.Lib.N4_6TestCode.exists_supported_test_code (exhaustK dWin n) hm
  let q := TopologicalSpace.denseSeq ℂ
  let Good (ω : Ω) (n : ℕ) := ∀ k : ℕ,F ω (q k)=T n ω (q k)
  have hGood (n : ℕ) : MeasurableSet {ω | Good ω n} := by
    unfold Good
    exact measurableSet_setOfPred.2 (Measurable.forall fun k => measurableSet_setOfPred.1 (measurableSet_eq_fun (hm (q k)) ((continuous_eval_const (q k)).measurable.comp (hTm n))))
  let P (ω : Ω) (n : ℕ) := Good ω n ∨ (¬∃ k,Good ω k) ∧ n=0
  have hP (ω : Ω) : ∃ n,P ω n := by
    by_cases h : ∃ n,Good ω n
    · obtain ⟨n,hn⟩ := h; exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr ⟨h,rfl⟩⟩
  let N (ω : Ω) := Nat.find (hP ω)
  have hNm : Measurable N := measurable_find hP fun n => by
    change MeasurableSet ({ω | Good ω n} ∪ ({ω | ∃ k,Good ω k}ᶜ ∩ {ω | n=0}))
    have he : {ω | ∃ k,Good ω k}=⋃ k,{ω | Good ω k} := by ext ω; simp
    rw [he]
    exact (hGood n).union ((MeasurableSet.iUnion hGood).compl.inter (MeasurableSet.const _))
  have happrox (n : ℕ) : ∃ A : ℕ → Ω → ℕ,(∀ k,Measurable (A k)) ∧
      ∀ ω,Tendsto (fun k => denseSeqK dWin n (A k ω)) atTop (𝓝 (T n ω)) := by
    let X := 𝓓^{⊤}_{exhaustK dWin n}(ℂ,ℝ)
    letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    let p (k : ℕ) (ω : Ω) (j : ℕ) := dist (denseSeqK dWin n j) (T n ω)<((k:ℝ)+1)⁻¹
    have hp (k : ℕ) (ω : Ω) : ∃ j,p k ω j := by
      obtain ⟨j,hj⟩ := (denseRange_denseSeqK dWin n).exists_dist_lt (T n ω) (show 0<((k:ℝ)+1)⁻¹ by positivity)
      exact ⟨j,by simpa [p,dist_comm] using hj⟩
    let A (k : ℕ) (ω : Ω) := Nat.find (hp k ω)
    refine ⟨A,fun k => measurable_find (hp k) (fun j => ?_),fun ω => ?_⟩
    · exact measurableSet_lt (measurable_const.dist (hTm n)) measurable_const
    · rw [tendsto_iff_dist_tendsto_zero]
      have hlim : Tendsto (fun k : ℕ => ((k:ℝ)+1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Nat.find_spec (hp k ω)).le) hlim
  choose A hAm hAl using happrox
  refine ⟨fun k ω => (N ω,A (N ω) k ω),fun k => hNm.prodMk ?_,?_⟩
  · have h : Measurable fun p : ℕ×Ω => A p.1 k p.2 := measurable_from_prod_countable_right fun n => hAm n k
    exact h.comp (hNm.prodMk measurable_id)
  intro ω φ hφ
  obtain ⟨m,hm⟩ := exists_exhaustK_superset dWin φ.hasCompactSupport.isCompact φ.tsupport_subset
  let f : 𝓓^{⊤}_{exhaustK dWin m}(ℂ,ℝ) := mkT dWin φ hm
  have hf : ∀ z,F ω z=f z := hφ
  have hG : Good ω m := by
    intro k
    rw [hT m ω f hf]
    exact hf _
  have hGN : Good ω (N ω) := (Nat.find_spec (hP ω)).resolve_right fun h => h.1 ⟨m,hG⟩
  have hEq : ∀ z,T (N ω) ω z=φ z := by
    have hcl : closure (range q)⊆{z | T (N ω) ω z=φ z} := closure_minimal (by
      rintro _ ⟨k,rfl⟩; exact (hGN k).symm.trans (hφ _))
      (isClosed_eq (T (N ω) ω).continuous φ.continuous)
    intro z
    exact hcl (TopologicalSpace.denseRange_denseSeq ℂ z)
  have hφT : iotaK dWin (N ω) (T (N ω) ω)=φ := by ext z; exact hEq z
  rw [← hφT]
  exact ((iotaK dWin (N ω)).continuous.tendsto _).comp (hAl (N ω) ω)

end IGBlueprint.Lib.N21_1Pair
