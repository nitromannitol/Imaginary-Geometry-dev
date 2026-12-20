import IGBlueprint.Lib.N30_2EnergyTesting
import Mathlib.Topology.Connected.LocallyConnected

/-! Restricting a smooth energy test to one component of an open set
preserves smoothness when its compact support lies in the open set,
and contracts the Dirichlet energy. This is needed when the near-trace
bound is uniform on each surviving component separately. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2ComponentTest

open N30_2LocalEnergySpace

/-- The complement of a component within an open planar set is open. -/
theorem isOpen_diff_connectedComponentIn {W : Set ℂ} (hW : IsOpen W) (x : ℂ) :
    IsOpen (W \ connectedComponentIn W x) := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  have hCy : IsOpen (connectedComponentIn W y) := hW.connectedComponentIn
  refine Filter.mem_of_superset (hCy.mem_nhds (mem_connectedComponentIn hy.1)) fun z hz => ?_
  refine ⟨connectedComponentIn_subset W y hz,fun hx => hy.2 ?_⟩
  have he : connectedComponentIn W x = connectedComponentIn W y :=
    (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hz).symm
  rw [he]
  exact mem_connectedComponentIn hy.1

/-- The support of an indicator of a function is contained in the
original support closure. -/
theorem tsupport_indicator_subset (C : Set ℂ) (f : ℂ → ℝ) : tsupport (C.indicator f) ⊆ tsupport f := by
  rw [tsupport,tsupport]
  rw [Set.support_indicator]
  exact closure_mono inter_subset_right

/-- Smooth compact tests can be cut to a single component when they
are supported away from the separating wall. -/
theorem smooth_indicator_component {W : Set ℂ} (hW : IsOpen W) (x : ℂ) {f : ℂ → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hsupp : tsupport f ⊆ W) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ((connectedComponentIn W x).indicator f) := by
  let C := connectedComponentIn W x
  have hC : IsOpen C := hW.connectedComponentIn
  have hCc : IsOpen (W \ C) := isOpen_diff_connectedComponentIn hW x
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ W
  · by_cases hc : z ∈ C
    · exact hf.contDiffAt.congr_of_eventuallyEq ((show ∀ᶠ w in 𝓝 z, w ∈ C from hC.mem_nhds hc).mono fun w hw => indicator_of_mem hw f)
    · exact contDiffAt_const.congr_of_eventuallyEq ((show ∀ᶠ w in 𝓝 z, w ∈ W \ C from hCc.mem_nhds ⟨hz,hc⟩).mono fun w hw => indicator_of_notMem hw.2 f)
  · have he : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun hs => hz (hsupp hs))
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [he] with w hw
    change C.indicator f w = 0
    by_cases hc : w ∈ C <;> simp [hc,hw]

/-- Cutting a smooth compact test to a component contracts its
pointwise gradient norm, with no wall regularity assumption. -/
theorem norm_fderiv_indicator_component_le {W : Set ℂ} (hW : IsOpen W) (x : ℂ) {f : ℂ → ℝ}
    (hsupp : tsupport f ⊆ W) (z : ℂ) :
    ‖fderiv ℝ ((connectedComponentIn W x).indicator f) z‖ ≤ ‖fderiv ℝ f z‖ := by
  let C := connectedComponentIn W x
  have hC : IsOpen C := hW.connectedComponentIn
  have hCc : IsOpen (W \ C) := isOpen_diff_connectedComponentIn hW x
  by_cases hz : z ∈ W
  · by_cases hc : z ∈ C
    · have he : C.indicator f =ᶠ[𝓝 z] f := (show ∀ᶠ w in 𝓝 z, w ∈ C from hC.mem_nhds hc).mono fun w hw => indicator_of_mem hw f
      rw [he.fderiv_eq]
    · have he : C.indicator f =ᶠ[𝓝 z] (fun _ => 0) := (show ∀ᶠ w in 𝓝 z, w ∈ W \ C from hCc.mem_nhds ⟨hz,hc⟩).mono fun w hw => indicator_of_notMem hw.2 f
      rw [he.fderiv_eq,fderiv_const_apply,norm_zero]
      exact norm_nonneg _
  · have he : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun hs => hz (hsupp hs))
    have he' : C.indicator f =ᶠ[𝓝 z] (fun _ => 0) := he.mono fun w hw => by
      change C.indicator f w = 0
      by_cases hc : w ∈ C <;> simp [hc,hw]
    rw [he'.fderiv_eq,fderiv_const_apply,norm_zero]
    exact norm_nonneg _

/-- The component restriction of a genuine smooth energy test. -/
def componentTest {U : TopologicalSpace.Opens ℂ} {W : Set ℂ} (hW : IsOpen W) (x : ℂ)
    (f : zsSub U) (hsupp : tsupport f.1 ⊆ W) : zsSub U :=
  ⟨(connectedComponentIn W x).indicator f.1,⟨smooth_indicator_component hW x f.2.1 hsupp,
    f.2.2.1.mono (by rw [Set.support_indicator]; exact inter_subset_right),(tsupport_indicator_subset _ _).trans f.2.2.2⟩⟩

/-- The component restriction contracts the normalized completed
Dirichlet norm on all smooth test approximants. -/
theorem norm_gradLin_componentTest_le {U : TopologicalSpace.Opens ℂ} {W : Set ℂ} (hW : IsOpen W)
    (x : ℂ) (f : zsSub U) (hsupp : tsupport f.1 ⊆ W) :
    ‖gradLin U (componentTest hW x f hsupp)‖ ≤ ‖gradLin U f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [norm_gradLin_sq,norm_gradLin_sq,energy_eq_of_tsupport_subset (componentTest hW x f hsupp).2.2.2,
    energy_eq_of_tsupport_subset f.2.2.2]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (2*Real.pi)⁻¹)
  have hInt (g : zsSub U) : Integrable fun z => ‖fderiv ℝ g.1 z‖^2 := by
    have hg1 : ContDiff ℝ 1 (g.1 : ℂ → ℝ) := g.2.1.of_le (by simp)
    have hK : HasCompactSupport (fun z => ‖fderiv ℝ g.1 z‖^2) :=
      (g.2.2.1.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun x : ℝ => x^2) (by norm_num)
    exact ((hg1.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport hK
  let g := componentTest hW x f hsupp
  change (∫ z, ‖fderiv ℝ g.1 z‖^2) ≤ ∫ z, ‖fderiv ℝ f.1 z‖^2
  exact integral_mono (hInt g) (hInt f) (fun z => pow_le_pow_left₀ (norm_nonneg _)
    (norm_fderiv_indicator_component_le hW x hsupp z) 2)

end IGBlueprint.Lib.N30_2ComponentTest
