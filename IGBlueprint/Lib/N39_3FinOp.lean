import IGBlueprint.Lib.N39_3FinIso
import IGBlueprint.Lib.N26_1FinRecover

/-!
# Node 39.3: cutting a vector, and tests near the obstacle

`exists_cut`: the product with a cutoff `χ`, as a bounded operator between the energy spaces. `exists_inc`: the energy space of a
smaller window is a subspace, and the projection of `rz φ` is the vector of `φ` in the smaller window. `near`: a vector orthogonal to
the tests off `E` is a limit of vectors of tests near `E`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB LQGMetric.MarkovExt QuantumZipper QuantumZipper.K3

variable {D U : Window}

theorem exists_cut (hD : Bornology.IsBounded (points D)) {χ : ℂ → ℝ} (hχ : smooth χ) (hχc : HasCompactSupport χ)
    (h : ∀ u ∈ zeroSpace (D : Set ℂ), (fun z => χ z * u z) ∈ zeroSpace (U : Set ℂ)) :
    ∃ T : EH D →L[ℝ] EH U, ∀ u : zsSub (D : Set ℂ), T (gradLin D u) = gradLin U ⟨_, h u.1 u.2⟩ := by
  obtain ⟨C, hC, hCu⟩ := cut_bd hD hχ hχc
  let m : zsSub (D : Set ℂ) →ₗ[ℝ] zsSub (U : Set ℂ) :=
    { toFun := fun u => ⟨_, h u.1 u.2⟩
      map_add' := fun u v => Subtype.ext (funext fun z => mul_add _ _ _)
      map_smul' := fun c u => Subtype.ext (funext fun z => mul_left_comm (χ z) c (u.1 z)) }
  have h1 : ∀ u, ‖(gradLin U).comp m u‖ ≤ √C * ‖gradLin D u‖ := by
    intro u
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hC.le, lin_norm]
    refine (le_of_eq (lin_norm (m u))).trans ?_
    calc _ ≤ (2 * π)⁻¹ * (C * ∫ z, ‖fderiv ℝ u.1 z‖ ^ 2) := mul_le_mul_of_nonneg_left (hCu _ u.2) (by positivity)
      _ = _ := by ring
  exact ⟨((gradLin U).comp m).extendOfNorm (gradLin D), fun u => LinearMap.extendOfNorm_eq (denseRange_gradLin D) ⟨_, h1⟩ u⟩

/-- Pairings with a cut vector. -/
theorem cut_pair (hD : ZBAdmissible D) (hU : ZBAdmissible U) (hnD : (points D).Nonempty) (hnU : (points U).Nonempty) {χ : ℂ → ℝ}
    {h : ∀ u ∈ zeroSpace (D : Set ℂ), (fun z => χ z * u z) ∈ zeroSpace (U : Set ℂ)} {T : EH D →L[ℝ] EH U}
    (hT : ∀ u : zsSub (D : Set ℂ), T (gradLin D u) = gradLin U ⟨_, h u.1 u.2⟩) {φ : Test U} {ψ : Test D}
    (hψ : ∀ z, ψ z = χ z * φ z) (v : EH D) : ⟪rz φ, T v⟫ = ⟪rz ψ, v⟫ := by
  refine (denseRange_gradLin D).induction_on (p := fun v => ⟪rz φ, T v⟫ = ⟪rz ψ, v⟫) v
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  rw [hT, rz_inner hU hnU, rz_inner hD hnD]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change χ z * u.1 z * φ z = u.1 z * ψ z
  rw [hψ]; ring

theorem exists_inc (hU : U ≤ D) (hD : ZBAdmissible D) (hnU : (points U).Nonempty) :
    ∃ j : EH U →ₗᵢ[ℝ] EH D, (∀ v, j v ∈ sub hU) ∧
      ∀ (φ : Test U) (ψ : Test D), (∀ z, ψ z = φ z) → j (rz φ) = (sub hU).starProjection (rz ψ) := by
  let m : zsSub (U : Set ℂ) →ₗ[ℝ] EH D := (gradLin D).comp
    (⟨⟨inc hU, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : zsSub (U : Set ℂ) →ₗ[ℝ] zsSub (D : Set ℂ))
  have h1 : ∀ u, ‖m u‖ = ‖gradLin U u‖ := fun u => by
    have h2 : ‖m u‖ ^ 2 = ‖gradLin U u‖ ^ 2 := by
      rw [lin_norm]; exact lin_norm (inc hU u)
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  let j := m.extendOfIsometry (denseRange_gradLin U) h1
  have hj : ∀ u, j (gradLin U u) = gradLin D (inc hU u) := fun u => LinearMap.extendOfIsometry_eq _ _ _ u
  have hjs : ∀ v, j v ∈ sub hU := fun v =>
    (denseRange_gradLin U).induction_on (p := fun v => j v ∈ sub hU) v
      ((Submodule.isClosed_topologicalClosure _).preimage j.continuous) fun u => by
        change j (gradLin U u) ∈ _
        rw [hj]; exact inc_mem hU u
  refine ⟨j, hjs, fun φ ψ hφ => ?_⟩
  have hnD : (points D).Nonempty := hnU.mono hU
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hjs _) fun w hw => ?_).symm
  refine sub_ind hU (S := {w | ⟪rz ψ - j (rz φ), w⟫ = 0}) (isClosed_eq (by fun_prop) continuous_const) (fun f => ?_) hw
  change ⟪rz ψ - j (rz φ), gradLin D (inc hU f)⟫ = 0
  rw [inner_sub_left, ← hj, j.inner_map_map, hj, rz_inner hD hnD, rz_inner (InteractingSLE.GFF.zbAdmissible_mono hU hD) hnU, sub_eq_zero]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change f.1 z * ψ z = f.1 z * φ z
  rw [hφ]

/-- **Tests near the obstacle.** -/
theorem near (hD : Bornology.IsBounded (points D)) (hnD : (points D).Nonempty) (hU : U ≤ D) {E N : Set ℂ} (hE : IsCompact E)
    (hN : IsOpen N) (hEN : E ⊆ N) (hUE : points U = points D \ E) {e : EH D} (he : e ∈ (sub hU)ᗮ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Test D, tsupport ψ ⊆ N ∧ ‖rz ψ - e‖ < ε := by
  have hA := adm_bdd hD
  let P : Submodule ℝ (Test D) :=
    { carrier := {ψ | tsupport ψ ⊆ N}
      add_mem' := fun {a b} ha hb => (tsupport_add (f := a) (g := b)).trans (union_subset ha hb)
      zero_mem' := by
        change tsupport (0 : ℂ → ℝ) ⊆ N
        rw [tsupport_eq_empty_iff.2 rfl]; exact empty_subset _
      smul_mem' := fun c a ha => (tsupport_smul_subset_right (fun _ => c) a).trans ha }
  let M : Submodule ℝ (EH D) := (P.map (rzL hA hnD)).topologicalClosure
  have : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  -- a cutoff
  obtain ⟨χ, hχ, hχc, hχN, V, hV, hEV, hχV⟩ : ∃ χ : ℂ → ℝ, smooth χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ N ∧
      ∃ V : Set ℂ, IsOpen V ∧ E ⊆ V ∧ EqOn χ (fun _ => 1) V := by
    obtain ⟨χ, h1, h2, h3, V, h4, h5, h6⟩ := N26_1Fin.exists_plateau (U := ⟨N, hN⟩) hE hEN
    exact ⟨χ, h1, h2, h3, V, h4, h5, h6⟩
  have hcD : ∀ u ∈ zeroSpace (D : Set ℂ), (fun z => χ z * u z) ∈ zeroSpace (D : Set ℂ) := fun u hu => mul_zs hχ hu
  obtain ⟨T, hT⟩ := exists_cut hD hχ hχc hcD
  have hsub : ∀ v, v - T v ∈ sub hU := fun v => by
    refine (denseRange_gradLin D).induction_on (p := fun v => v - T v ∈ sub hU) v
      ((Submodule.isClosed_topologicalClosure _).preimage (by fun_prop)) fun u => ?_
    change gradLin D u - T (gradLin D u) ∈ _
    have hχ' : smooth fun z => 1 - χ z := contDiff_const.sub hχ
    have hJ : Disjoint (tsupport fun z => 1 - χ z) E := by
      refine disjoint_left.2 fun x hx hxE => ?_
      have h1 : tsupport (fun z => 1 - χ z) ⊆ Vᶜ := closure_minimal (fun y hy hyV => hy (by
        change 1 - χ y = 0; rw [hχV hyV, sub_self])) hV.isClosed_compl
      exact h1 hx (hEV hxE)
    have h1 := inc_mem hU ⟨_, mul_zs' hχ' u.2 hJ hUE⟩
    rw [hT, ← map_sub]
    convert h1 using 2
    refine Subtype.ext (funext fun z => ?_)
    change u.1 z - χ z * u.1 z = (1 - χ z) * u.1 z
    ring
  have hM : Mᗮ ≤ sub hU := fun v hv => by
    have h1 : T v = 0 := by
      refine (dense_rz hA hnD).eq_zero_of_inner_left ℝ ?_
      intro φ
      let ψ : Test D := ⟨fun z => χ z * φ z, hχ.mul φ.contDiff, φ.hasCompactSupport.mul_left,
        (tsupport_mul_subset_right (f := χ) (g := φ)).trans φ.tsupport_subset⟩
      have h2 := cut_pair hA hA hnD hnD hT (φ := φ) (ψ := ψ) (fun z => rfl) v
      change ⟪T v, rz φ⟫ = 0
      rw [real_inner_comm, h2]
      refine (Submodule.mem_orthogonal _ _).1 hv _ (Submodule.le_topologicalClosure _ ⟨ψ, ?_, rfl⟩)
      exact (tsupport_mul_subset_left (f := χ) (g := φ)).trans hχN
    have h2 := hsub v
    rwa [h1, sub_zero] at h2
  have heM : e ∈ M := by
    rw [← Submodule.orthogonal_orthogonal M]
    exact Submodule.orthogonal_le hM he
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, h1⟩ := Metric.mem_closure_iff.1 (show e ∈ closure ((P.map (rzL hA hnD) : Submodule ℝ (EH D)) : Set (EH D)) from by
    rw [← Submodule.topologicalClosure_coe]; exact heM) ε hε
  refine ⟨ψ, hψ, ?_⟩
  rw [dist_comm, dist_eq_norm] at h1
  exact h1

end IGBlueprint.Lib.N39_3Fin
