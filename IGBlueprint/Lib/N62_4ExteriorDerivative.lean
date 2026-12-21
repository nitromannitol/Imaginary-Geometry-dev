import IGBlueprint.Lib.N62_4LocalDiskInverse
import QuantumZipper.Proofs.Complex.KernelBasic
import Mathlib.Analysis.Complex.RemovableSingularity

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped ComplexOrder
namespace IGBlueprint.Lib.N62_4

/-- Conjugating a positive-derivative germ by exchange gives an exterior
map whose derivative lies in the open right half-plane sufficiently far
out, uniformly in direction. -/
theorem exterior_derivative_positive {T : ℂ → ℂ} {r : ℝ} (hr : 0<r)
    (hTd : DifferentiableOn ℂ T (ball 0 r)) (hT0 : T 0=0) (hp : 0<deriv T 0) :
    ∃ δ>0, δ<r ∧ ∀ z:ℂ,z≠0 → -z⁻¹∈ball 0 δ →
      DifferentiableAt ℂ (fun z=>-(T (-z⁻¹))⁻¹) z ∧
        0<(deriv (fun z=>-(T (-z⁻¹))⁻¹) z).re := by
  let J := dslope T 0
  have hJd : DifferentiableOn ℂ J (ball 0 r) :=
    (differentiableOn_dslope (ball_mem_nhds _ hr)).mpr hTd
  have hJ0 : J 0=deriv T 0 := dslope_same _ _
  have hn0 : J 0≠0 := hJ0.symm ▸ ne_of_gt hp
  have hJnz : ∀ᶠ u in 𝓝 (0:ℂ),J u≠0 :=
    (hJd.continuousOn.continuousAt (ball_mem_nhds _ hr)).eventually
      (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hn0)
  obtain ⟨ρ,hρ,hρJ⟩ := Metric.eventually_nhds_iff.mp hJnz
  let σ := min r ρ/2
  have hσ : 0<σ := div_pos (lt_min hr hρ) (by norm_num)
  have hσr : σ<r := by dsimp [σ]; linarith [min_le_left r ρ]
  have hσρ : σ≤ρ := by dsimp [σ]; linarith [min_le_right r ρ]
  let C (u : ℂ) := (J u)⁻¹
  have hCd : DifferentiableOn ℂ C (ball 0 σ) := (hJd.mono (ball_subset_ball hσr.le)).inv
    (fun u hu=>hρJ (ball_subset_ball hσρ hu))
  let D (u : ℂ) := C u-u*deriv C u
  have hDc : ContinuousAt D 0 := by
    have hc := hCd.continuousOn.continuousAt (ball_mem_nhds _ hσ)
    have hc' := (hCd.analyticOnNhd isOpen_ball).deriv.continuousOn.continuousAt (ball_mem_nhds _ hσ)
    exact hc.sub (continuousAt_id.mul hc')
  obtain ⟨d,hd0,hd⟩ := QuantumZipper.CA.Kernel.exists_ofReal_of_pos hp
  have hD0 : 0<(D 0).re := by
    change 0<((J 0)⁻¹-0*deriv C 0).re
    rw [hJ0,hd,zero_mul,sub_zero,←ofReal_inv,ofReal_re]
    exact inv_pos.mpr hd0
  obtain ⟨ε,hε,hεD⟩ := Metric.eventually_nhds_iff.mp
    ((continuous_re.continuousAt.comp hDc).eventually (Ioi_mem_nhds hD0))
  let δ := min σ ε/2
  have hδ : 0<δ := div_pos (lt_min hσ hε) (by norm_num)
  have hδσ : δ<σ := by dsimp [δ]; linarith [min_le_left σ ε]
  have hδε : δ≤ε := by dsimp [δ]; linarith [min_le_right σ ε]
  refine ⟨δ,hδ,hδσ.trans hσr,?_⟩
  intro z hz hzB
  let u := -z⁻¹
  have hu : u∈ball (0:ℂ) σ := ball_subset_ball hδσ.le hzB
  have hid : HasDerivAt (fun z : ℂ=>-z⁻¹) (z⁻¹^2) z := by
    have h := (hasDerivAt_inv hz).neg
    change HasDerivAt (fun v:ℂ=> -v⁻¹) (-(-(z^2)⁻¹)) z at h
    simpa [inv_pow] using h
  have hCder := (hCd.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
  have hEder := (hasDerivAt_id z).mul (hCder.comp z hid)
  have hvalue (v : ℂ) (hv : v≠0) : T v=v*J v := by
    unfold J
    rw [dslope_of_ne T hv,slope_def_field,sub_zero,hT0,sub_zero]
    field_simp
  have heq : (fun v : ℂ=>v*C (-v⁻¹)) =ᶠ[𝓝 z] (fun v=>-(T (-v⁻¹))⁻¹) := by
    filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds hz] with v hv
    change v*(J (-v⁻¹))⁻¹=-(T (-v⁻¹))⁻¹
    change v≠0 at hv
    rw [hvalue (-v⁻¹) (neg_ne_zero.mpr (inv_ne_zero hv)),mul_inv_rev,neg_inv,inv_inv]
    ring
  have h := hEder.congr_of_eventuallyEq heq.symm
  refine ⟨h.differentiableAt,?_⟩
  rw [h.deriv]
  have hEq : 1*C u+z*(deriv C u*(z⁻¹^2))=D u := by
    change 1*C (-z⁻¹)+z*(deriv C (-z⁻¹)*(z⁻¹^2))=C (-z⁻¹)-(-z⁻¹)*deriv C (-z⁻¹)
    field_simp
    ring
  change 0<(1*C u+z*(deriv C u*(z⁻¹^2))).re
  rw [hEq]
  exact hεD (ball_subset_ball hδε hzB)

end IGBlueprint.Lib.N62_4
