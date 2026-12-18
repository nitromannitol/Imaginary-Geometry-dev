import IGBlueprint.Lib.N30_2GridEnergy

/-! Apply the actual cutoff identity twice to a zero-average mesh on
both compact gradient supports. This proves the n⁻² energy norm bound
of 30.2 for smooth functions under the genuine weak harmonicity test. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open QuantumZipper QuantumZipper.K3

namespace IGBlueprint.Lib.N30_2TwiceCutoff

open N30_2GridEnergy N30_2MeshGrid N30_2PlanarSquare N30_2CutoffIdentity

/-- A smooth multiplier of a genuine zero-boundary test is again a
zero-boundary test, also when the multiplier itself is not compactly
supported. -/
theorem mul_zeroSpace {U : Set ℂ} {f ψ : ℂ → ℝ}
    (hf : f ∈ zeroSpace U) (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) :
    (fun z => ψ z*f z) ∈ zeroSpace U :=
  ⟨hψ.mul hf.1,hf.2.1.mul_left,tsupport_mul_subset_right.trans hf.2.2⟩

/-- One cutoff with a mesh-small set of zero averages obeys the
localized energy bound, using an auxiliary cutoff equal to one on the
cells meeting the first gradient. -/
theorem cutoff_energy_le_mesh {U B : Set ℂ} {f ψ θ : ℂ → ℝ}
    (hf : f ∈ zeroSpace U) (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ) (hψB : tsupport ψ ⊆ B)
    (horth : ∀ φ ∈ zeroSpace (U ∩ B), ∫ z in U, gradInner f φ z = 0)
    {a c l : ℝ} {N : ℕ} (hl : 0 < l) (S : Finset (Fin N × Fin N))
    (hzero : ∀ i ∈ S, ∫ z in cell a c l i, f z = 0)
    {L : ℝ} (hL : 0 ≤ L) (hbound : ∀ z, ‖fderiv ℝ ψ z‖ ≤ L)
    (hsupp : ∀ z ∉ ⋃ i ∈ S, cell a c l i, fderiv ℝ ψ z = 0)
    (hθone : ∀ z ∈ ⋃ i ∈ S, cell a c l i, θ =ᶠ[𝓝 z] fun _ => 1) :
    dirichletEnergyOn U (fun z => ψ z*f z) ≤
      (2*L^2*l^2)*dirichletEnergyOn U (fun z => θ z*f z) := by
  let K := ⋃ i ∈ S, cell a c l i
  have hKm : MeasurableSet K := Finset.measurableSet_biUnion S (fun i _ => measurableSet_meshSquare _ _ _)
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hθf : (fun z => θ z*f z) ∈ zeroSpace U := mul_zeroSpace hf hθ
  have hθf1 : ContDiff ℝ 1 (fun z => θ z*f z) := hθf.1.of_le (by simp)
  have hDK : HasCompactSupport (fun z => ‖fderiv ℝ (fun z => θ z*f z) z‖^2) :=
    (hθf.2.1.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun x : ℝ => x^2) (by norm_num)
  have hDint : Integrable (fun z => ‖fderiv ℝ (fun z => θ z*f z) z‖^2) :=
    ((hθf1.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport hDK
  have hDeq : ∫ z in K, ‖fderiv ℝ f z‖^2 = ∫ z in K, ‖fderiv ℝ (fun z => θ z*f z) z‖^2 := by
    apply setIntegral_congr_fun hKm
    intro z hz
    have he : (fun w => θ w*f w) =ᶠ[𝓝 z] f := by
      filter_upwards [hθone z hz] with w hw
      rw [hw,one_mul]
    change ‖fderiv ℝ f z‖^2 = ‖fderiv ℝ (fun z => θ z*f z) z‖^2
    rw [he.fderiv_eq (𝕜 := ℝ)]
  have hD : ∫ z in K, ‖fderiv ℝ f z‖^2 ≤ ∫ z in U, ‖fderiv ℝ (fun z => θ z*f z) z‖^2 := by
    rw [hDeq,← derivative_sq_integral_eq hθf]
    exact setIntegral_le_integral hDint (ae_of_all _ fun _ => sq_nonneg _)
  rw [energy_cutoff_identity hψ hψB hf horth,dirichletEnergyOn]
  have hP := grid_poincare hf1 hf.2.1 hl S hzero
  have hw := weighted_sq_le hf1 hf.2.1 hψ1 (U := U) hKm hL hbound hsupp
  have hest : ∫ z in U, f z^2*‖fderiv ℝ ψ z‖^2 ≤
      2*L^2*l^2*(∫ z in U, ‖fderiv ℝ (fun z => θ z*f z) z‖^2) := by
    calc
      ∫ z in U, f z^2*‖fderiv ℝ ψ z‖^2 ≤ L^2*(∫ z in K, f z^2) := hw
      _ ≤ L^2*(2*l^2*(∫ z in K, ‖fderiv ℝ f z‖^2)) := mul_le_mul_of_nonneg_left hP (sq_nonneg _)
      _ ≤ L^2*(2*l^2*(∫ z in U, ‖fderiv ℝ (fun z => θ z*f z) z‖^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left hest (by positivity : 0 ≤ (2*Real.pi)⁻¹)).trans_eq (by ring)

/-- The two mesh estimates give the squared mesh bound for the energy
norm of the first multiplier, with cutoff gradient bounds fixed. -/
theorem cutoff_energy_le_mesh_four {U B : Set ℂ} {f ψ θ : ℂ → ℝ}
    (hf : f ∈ zeroSpace U) (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ) (hψB : tsupport ψ ⊆ B) (hθB : tsupport θ ⊆ B)
    (horth : ∀ φ ∈ zeroSpace (U ∩ B), ∫ z in U, gradInner f φ z = 0)
    {a c l : ℝ} {N : ℕ} (hl : 0 < l) (S T : Finset (Fin N × Fin N))
    (hzero : ∀ i ∈ S ∪ T, ∫ z in cell a c l i, f z = 0)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hboundψ : ∀ z, ‖fderiv ℝ ψ z‖ ≤ L) (hboundθ : ∀ z, ‖fderiv ℝ θ z‖ ≤ M)
    (hsuppψ : ∀ z ∉ ⋃ i ∈ S, cell a c l i, fderiv ℝ ψ z = 0)
    (hsuppθ : ∀ z ∉ ⋃ i ∈ T, cell a c l i, fderiv ℝ θ z = 0)
    (hθone : ∀ z ∈ ⋃ i ∈ S, cell a c l i, θ =ᶠ[𝓝 z] fun _ => 1) :
    dirichletEnergyOn U (fun z => ψ z*f z) ≤
      4*L^2*M^2*l^4*dirichletEnergyOn U f := by
  have h1 := cutoff_energy_le_mesh hf hψ hθ hψB horth hl S
    (fun i hi => hzero i (Finset.mem_union_left _ hi)) hL hboundψ hsuppψ hθone
  have h2 := cutoff_energy_le_mesh (θ := fun _ => 1) hf hθ contDiff_const hθB horth hl T
    (fun i hi => hzero i (Finset.mem_union_right _ hi)) hM hboundθ hsuppθ (fun _ _ => EventuallyEq.rfl)
  have h2' : dirichletEnergyOn U (fun z => θ z*f z) ≤ 2*M^2*l^2*dirichletEnergyOn U f := by
    simpa only [one_mul] using h2
  exact (h1.trans (mul_le_mul_of_nonneg_left h2' (by positivity))).trans_eq (by ring)

end IGBlueprint.Lib.N30_2TwiceCutoff
