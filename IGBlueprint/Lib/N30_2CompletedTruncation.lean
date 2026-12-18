import IGBlueprint.Lib.N30_2SmoothTruncation
import IGBlueprint.Lib.N30_2WeakTruncBound
import IGBlueprint.Lib.N30_2TruncMonotone

/-! Smooth scalar truncations fixing zero preserve the closed supported
Dirichlet energy space. A bounded sequence of smooth truncated tests
has a weak limit, identified on every anchored local square by the
strong Lipschitz L² convergence. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2CompletedTruncation

open N30_2CompletedMultiplier N30_2LocalEnergySpace N30_2PlanarSquare N30_2SmoothTruncation N30_2WeakEnergy N30_2WeakTruncBound N30_2TruncMonotone

/-- Every vector in the supported completion is the strong limit of
smooth tests in the intersection of the original domain and support. -/
theorem exists_supported_approximation {U : TopologicalSpace.Opens ℂ} {B : Set ℂ}
    (v : supportedEnergy U B) : ∃ f : ℕ → zsSub U,
    (∀ n, tsupport (f n).1 ⊆ B) ∧ Tendsto (fun n => gradLin U (f n)) atTop (𝓝 v.1) := by
  have hv := v.2
  unfold supportedEnergy at hv
  rw [← SetLike.mem_coe,Submodule.topologicalClosure_coe] at hv
  obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.1 hv
  have hrep (n : ℕ) : ∃ f : zsSub U, f.1 ∈ zeroSpace ((U : Set ℂ) ∩ B) ∧ gradLin U f = u n := by
    obtain ⟨f,hf,he⟩ := hu n
    exact ⟨f,hf,he⟩
  choose f hf he using hrep
  exact ⟨f,fun n z hz => ((hf n).2.2 hz).2,by simpa only [he] using hlim⟩

/-- Every smooth test supported in the indicated neighborhood is in
that closed energy subspace. -/
theorem gradLin_mem_supported {U : TopologicalSpace.Opens ℂ} {B : Set ℂ}
    (f : zsSub U) (hf : tsupport f.1 ⊆ B) : gradLin U f ∈ supportedEnergy U B := by
  apply Submodule.le_topologicalClosure
  exact ⟨f,⟨f.2.1,f.2.2.1,subset_inter f.2.2.2 hf⟩,rfl⟩

/-- A subsequence of the smooth truncated approximations has a weak
limit in the supported energy subspace, and the monotone energy
pairing inequality passes to this limit. -/
theorem exists_trunc_weak_approx {U : TopologicalSpace.Opens ℂ} {B : Set ℂ}
    (v : supportedEnergy U B) {η : ℝ → ℝ} {L : ℝ≥0}
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hη0 : η 0 = 0) (hL : LipschitzWith L η)
    (hd : ∀ t, 0 ≤ deriv η t ∧ deriv η t ≤ 1) :
    ∃ f : ℕ → zsSub U, ∃ w : supportedEnergy U B,
      Tendsto (fun n => gradLin U (f n)) atTop (𝓝 v.1) ∧
      (∀ q : gradClosure U (zeroSpace U), Tendsto (fun n => ⟪gradLin U (truncTest (f n) hη hη0),q⟫)
        atTop (𝓝 ⟪w.1,q⟫)) ∧ ‖w‖^2 ≤ ⟪v,w⟫ := by
  let S := supportedEnergy U B
  have hS : IsClosed (S : Set (gradClosure U (zeroSpace U))) := by
    dsimp only [S,supportedEnergy]
    exact Submodule.isClosed_topologicalClosure _
  obtain ⟨f,hf,hlim⟩ := exists_supported_approximation v
  let u (n : ℕ) := gradLin U (truncTest (f n) hη hη0)
  have hu (n : ℕ) : u n ∈ S := gradLin_mem_supported _ ((tsupport_comp_subset hη0 _).trans (hf n))
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).exists_norm_le
  have hbound (n : ℕ) : ‖u n‖ ≤ (L : ℝ)*C :=
    (norm_gradLin_truncTest (f n) hη hη0 hL).trans (mul_le_mul_of_nonneg_left (hC _ (mem_range_self n)) L.coe_nonneg)
  obtain ⟨w,k,hk,hw⟩ := exists_weak_subseq u hbound
  have hwS : w ∈ S := by
    rw [← hS.submodule_topologicalClosure_eq,← S.orthogonal_orthogonal_eq_closure]
    refine (Sᗮ.mem_orthogonal w).2 (fun q hq => ?_)
    have hzero (n : ℕ) : ⟪u (k n),q⟫ = 0 := (S.mem_orthogonal q).1 hq _ (hu (k n))
    have hlim0 : Tendsto (fun n => ⟪u (k n),q⟫) atTop (𝓝 0) := by simp only [hzero]; exact tendsto_const_nhds
    have hzeroW : ⟪w,q⟫ = 0 := tendsto_nhds_unique (hw q) hlim0
    calc
      ⟪q,w⟫ = ⟪w,q⟫ := (real_inner_comm q w).symm
      _ = 0 := hzeroW
  have hlim' : Tendsto (fun n => gradLin U (f (k n))) atTop (𝓝 v.1) := hlim.comp hk.tendsto_atTop
  have hb : ‖w‖^2 ≤ ⟪v.1,w⟫ := norm_weak_sq_le_pair hlim' (fun n => hbound (k n)) hw
    (fun n => trunc_energy_pair_le (f (k n)) hη hη0 hd)
  exact ⟨f ∘ k,⟨w,hwS⟩,hlim',hw,hb⟩

/-- The actual smooth scalar truncation admits a completed Dirichlet
energy representative, identified on every anchored local square. -/
theorem exists_completed_truncation {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {B : Set ℂ} (v : supportedEnergy U B) {η : ℝ → ℝ} {L : ℝ≥0}
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hη0 : η 0 = 0) (hL : LipschitzWith L η)
    (hd : ∀ t, 0 ≤ deriv η t ∧ deriv η t ≤ 1) :
    ∃ w : supportedEnergy U B, ‖w‖^2 ≤ ⟪v,w⟫ ∧ ∀ {a c l : ℝ} (hl : 0 < l) (φ : TestOn U)
      (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l) (hφone : ∫ z, φ z = 1),
      localSquareL2 U a c l w.1 = hL.compLp hη0 (localSquareL2 U a c l v.1) := by
  obtain ⟨f,w,hlim,hw,hb⟩ := exists_trunc_weak_approx v hη hη0 hL hd
  refine ⟨w,hb,fun {a c l} hl φ hφK hφone => ?_⟩
  let A := localSquareL2 U a c l
  have hlim' : Tendsto (fun n => A (gradLin U (f n))) atTop (𝓝 (A v.1)) :=
    A.continuous.continuousAt.tendsto.comp hlim
  have hcomp := (hL.continuous_compLp hη0).continuousAt.tendsto.comp hlim'
  have heq (n : ℕ) : A (gradLin U (truncTest (f n) hη hη0)) = hL.compLp hη0 (A (gradLin U (f n))) := by
    dsimp only [A]
    rw [localSquareL2_gradLin hU hl φ hφK hφone,localSquareL2_gradLin hU hl φ hφK hφone,
      testSquareLin_truncTest _ hη hη0 hL]
  have ht : Tendsto (fun n => A (gradLin U (truncTest (f n) hη hη0))) atTop (𝓝 (hL.compLp hη0 (A v.1))) :=
    hcomp.congr (fun n => (heq n).symm)
  exact map_weak_eq_of_strong A hw ht

end IGBlueprint.Lib.N30_2CompletedTruncation
