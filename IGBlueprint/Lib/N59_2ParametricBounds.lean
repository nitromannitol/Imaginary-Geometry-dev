import IGBlueprint.Lib.N28_3SmoothProfiles
import Mathlib.Analysis.Calculus.ContDiff.Bounds

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function Metric
open scoped ContDiff
namespace IGBlueprint.Lib.N59_2

/-- A smooth chart on an open neighborhood of a compact parameter-spatial
set has uniformly bounded derivatives in the spatial variable. -/
theorem compact_parameter_derivatives {F : (ℝ × ℂ) → ℂ} {O S : Set (ℝ × ℂ)}
    (hO : IsOpen O) (hS : IsCompact S) (hSO : S⊆O) (hF : ContDiffOn ℝ ∞ F O)
    (n : ℕ) :
    ∃ D : ℝ, 0≤D ∧ ∀ (t : ℝ) (z : ℂ), (t,z)∈S → ‖iteratedFDeriv ℝ n (fun w => F (t,w)) z‖≤D := by
  obtain ⟨δ,hδ,hδO⟩ := hS.exists_cthickening_subset_open hO hSO
  -- Choose the cutoff equal to one on a neighborhood, not only on S.
  obtain ⟨δ',hδ',hδ'S⟩ := hS.exists_cthickening_subset_open
    (Metric.isOpen_thickening (δ:=δ) (E:=S)) (Metric.self_subset_thickening hδ S)
  let K := Metric.cthickening δ' S
  have hK : IsCompact K := hS.cthickening
  obtain ⟨η,hη,-,hηsupp,hη1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n:=(⊤:ℕ∞)) (Metric.isOpen_thickening (δ:=δ) (E:=S)) hK.isClosed hδ'S
  have hηO : tsupport η⊆O := by
    rw [tsupport,hηsupp]
    exact (Metric.closure_thickening_subset_cthickening δ S).trans hδO
  let G (p : ℝ × ℂ) := (η p:ℂ)*F p
  have hG : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p∈O
    · exact ((Complex.ofRealCLM.contDiff.comp hη).contDiffOn.mul hF).contDiffAt (hO.mem_nhds hp)
    · have hzero : G =ᶠ[𝓝 p] 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (fun hp' => hp (hηO hp'))] with q hq
        simp [G,image_eq_zero_of_notMem_tsupport hq]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  obtain ⟨D,hD⟩ := (hS.image (hG.continuous_iteratedFDeriv (by exact_mod_cast le_top))).isBounded.exists_norm_le
  refine ⟨max D 0,le_max_right _ _,fun t z hz => ?_⟩
  have hloc : (fun w => F (t,w)) =ᶠ[𝓝 z] fun w => G (t,w) := by
    have hS' : (t,z)∈Metric.thickening δ' S := Metric.self_subset_thickening hδ' S hz
    have hmem : ∀ᶠ w in 𝓝 z,(t,w)∈Metric.thickening δ' S :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually_mem
        (Metric.isOpen_thickening.mem_nhds hS')
    filter_upwards [hmem] with w hw
    have he := (hη1 (t,w)).1 (Metric.thickening_subset_cthickening _ _ hw)
    simp [G,he]
  rw [(hloc.iteratedFDeriv ℝ n).eq_of_nhds]
  let J := ContinuousLinearMap.inr ℝ ℝ ℂ
  have hshift : ContDiff ℝ ∞ (fun p : ℝ × ℂ => G (p+(t,0))) := hG.comp (contDiff_id.add contDiff_const)
  have he : (fun w => G (t,w))=(fun p : ℝ × ℂ => G (p+(t,0)))∘J := by
    funext w
    simp [J]
  rw [he,J.iteratedFDeriv_comp_right hshift z (by exact_mod_cast le_top),iteratedFDeriv_comp_add_right]
  simp only [J,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero]
  have hJ : ‖J‖≤1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℂ
  have hprod : (∏ _ : Fin n,‖J‖)≤1 := by
    rw [Finset.prod_const,Finset.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hJ
  calc
    _ ≤ ‖iteratedFDeriv ℝ n G (t,z)‖*(∏ _ : Fin n,‖J‖) :=
      (iteratedFDeriv ℝ n G (t,z)).norm_compContinuousLinearMap_le _
    _ ≤ max D 0*1 := mul_le_mul ((hD _ (mem_image_of_mem _ hz)).trans (le_max_left _ _)) hprod (by positivity) (le_max_right _ _)
    _ = _ := mul_one _

end IGBlueprint.Lib.N59_2
