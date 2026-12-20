import IGBlueprint.Lib.N22_1GroundedMean
import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Distributions
open ContDiffMapSupportedIn ContinuousLinearMap Finset
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A fixed compact cutoff maps any compact test space continuously
into its own actual support space. This is Mathlib's bilinear
multiplication bound with the cutoff support as target compact. -/
def cutoff_compactCLM (K J : Compacts ℂ) {g : ℂ→ℝ} (hg : smooth g)
    (hgs : (K:Set ℂ)∩tsupport g⊆(J:Set ℂ)) :
    𝓓_{K}(ℂ,ℝ) →L[ℝ] 𝓓_{J}(ℂ,ℝ) := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  refine ContDiffMapSupportedIn.mkCLM ℝ (fun φ x=>B (φ x) (g x)) ?_ ?_ ?_ ?_ ?_
  · intro φ ψ x
    simp [B]
  · intro c φ x
    simp [B,mul_assoc]
  · intro φ
    exact (B.bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff.comp (φ.contDiff.prodMk hg)
  · intro φ x hx
    by_cases hxK : x∈(K:Set ℂ)
    · have hx' : x∉tsupport g := fun h=>hx (hgs ⟨hxK,h⟩)
      simp [B,image_eq_zero_of_notMem_tsupport hx']
    · simp [B,φ.zero_on_compl hxK]
  · intro k hk
    have hcont : Continuous fun x ↦ (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
        (fun i ↦ ‖iteratedFDeriv ℝ i g x‖) :=
      Continuous.finset_sup'_apply Finset.nonempty_range_add_one fun i hi ↦
        (hg.continuous_iteratedFDeriv (WithTop.coe_le_coe.2
          (le_trans (WithTop.coe_le_coe.2 (mem_range_succ_iff.mp hi)) hk))).norm
    obtain ⟨C₀, hC₀⟩ := J.isCompact.exists_bound_of_continuousOn hcont.continuousOn
    have hgC₀ : ∀ i ≤ k, ∀ x ∈ J, ‖iteratedFDeriv ℝ i g x‖ ≤ ‖C₀‖ := fun i hi x hx ↦
      (Finset.le_sup' _ (Finset.mem_range_succ_iff.2 hi)).trans
        ((Real.le_norm_self _).trans ((hC₀ x hx).trans (Real.le_norm_self C₀)))
    refine ⟨Finset.Iic k, ‖B‖ * 2 ^ k * ‖C₀‖, by positivity, fun φ x hx ↦ ?_⟩
    calc
      ‖iteratedFDeriv ℝ k (fun y ↦ B (φ y) (g y)) x‖
        ≤ ‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ x‖ *
            ‖iteratedFDeriv ℝ (k - i) g x‖ := by
          simpa using (B.bilinearRestrictScalars ℝ).norm_iteratedFDeriv_le_of_bilinear
            φ.contDiff hg x (mod_cast hk)
      _ ≤ ‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ((Finset.Iic k).sup fun m ↦ N[ℝ]_{K, (⊤ : ℕ∞), m}) φ * ‖C₀‖ := by
          gcongr with i hi
          · exact (norm_iteratedFDeriv_apply_le_seminorm ℝ
              ((WithTop.coe_le_coe.2 (mem_range_succ_iff.mp hi)).trans hk)).trans
              (Seminorm.le_finset_sup_apply (Finset.mem_Iic.2 (mem_range_succ_iff.mp hi)))
          · exact hgC₀ (k - i) (Nat.sub_le k i) x hx
      _ = ‖B‖ * 2 ^ k * ‖C₀‖ * ((Finset.Iic k).sup fun m ↦ N[ℝ]_{K, (⊤ : ℕ∞), m}) φ := by
          simp_rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
          push_cast
          ring

/-- Multiply a test by a smooth cutoff whose surviving support lies
in the target window, preserving the actual test topology. -/
def cutoff_test_to_window {U A : Window} {g : ℂ→ℝ} (hg : smooth g)
    (hgs : points U∩tsupport g⊆points A) : Test U→L[ℝ] Test A := by
  let F (φ : Test U) : Test A := ⟨fun z=>φ z*g z,φ.contDiff.mul hg,
      φ.hasCompactSupport.mul_right,
      (Set.subset_inter tsupport_mul_subset_left tsupport_mul_subset_right).trans
        ((inter_subset_inter_left _ φ.tsupport_subset).trans hgs)⟩
  let J (K : Compacts ℂ) : Compacts ℂ := ⟨(K:Set ℂ)∩tsupport g,
    K.isCompact.inter_right (isClosed_tsupport _)⟩
  have hJ (K : Compacts ℂ) (hK : (K:Set ℂ)⊆points U) : (J K:Set ℂ)⊆points A :=
    (inter_subset_inter_left _ hK).trans hgs
  exact TestFunction.limitCLM ℝ F
    (fun K hK=> (TestFunction.ofSupportedInCLM ℝ (K:=J K) (hJ K hK)).comp
      (cutoff_compactCLM K (J K) hg subset_rfl))
    (fun K hK φ=>by ext z;rfl)

/-- The earlier compact plane cutoff is the specialization to an
actual target-supported test. -/
def cutoff_plane_to_window {U : Window} (g : Test U) : PlaneTest→L[ℝ] Test U :=
  cutoff_test_to_window g.contDiff (inter_subset_right.trans g.tsupport_subset)

end IGBlueprint.Lib.N22_1
