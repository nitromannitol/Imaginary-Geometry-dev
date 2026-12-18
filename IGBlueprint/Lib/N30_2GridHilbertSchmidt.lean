import IGBlueprint.Lib.N30_2CompletedTwiceCutoff
import IGBlueprint.Lib.N30_2GridSelection
import IGBlueprint.Lib.N30_2FiniteTests

/-! The actual completed cutoff multiplication is Hilbert--Schmidt
on the harmonic complement: construct dyadic grids, use the true
continuous average tests, and apply the abstract summability theorem
proved from Bessel's inequality. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2GridHilbertSchmidt

open N30_2CompletedMultiplier N30_2CompletedTwiceCutoff N30_2CellAverage N30_2GridSelection
open N30_2PlanarSquare N30_2MeshGrid

/-- Hilbert--Schmidt bound for the actual Dirichlet multiplier, with
fixed compact gradient supports, an anchored containing square, and
a second cutoff identically one near the first gradient. -/
theorem cutoff_hilbertSchmidt_of_square {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {a c l : ℝ} (hl : 0 < l) (φ : TestOn U) (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l)
    (hφone : ∫ z, φ z = 1) {ψ θ : ℂ → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ)
    {B : Set ℂ} (hψB : tsupport ψ ⊆ B) (hθB : tsupport θ ⊆ B)
    {P Q L M : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hvalψ : ∀ z, |ψ z| ≤ P) (hvalθ : ∀ z, |θ z| ≤ Q)
    (hgradψ : ∀ z, ‖fderiv ℝ ψ z‖ ≤ L) (hgradθ : ∀ z, ‖fderiv ℝ θ z‖ ≤ M)
    {K J V : Set ℂ} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hKsquare : K ⊆ meshSquare a c l) (hJsquare : J ⊆ meshSquare a c l)
    (hsuppψ : ∀ z ∉ K, fderiv ℝ ψ z = 0) (hsuppθ : ∀ z ∉ J, fderiv ℝ θ z = 0)
    (hone : EqOn θ (fun _ => 1) V) :
    let H := (supportedEnergy U B)ᗮ
    let A := (mulGrad U ψ hψ).comp H.subtypeL
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (v : Fin m → H), Orthonormal ℝ v → ∑ i, ‖A (v i)‖^2 ≤ C := by
  classical
  let H := (supportedEnergy U B)ᗮ
  let A := (mulGrad U ψ hψ).comp H.subtypeL
  obtain ⟨ε,hε,hclear⟩ := hK.exists_thickening_subset_open hV hKV
  obtain ⟨N,hN⟩ := exists_nat_gt (max (0 : ℝ) (2*l/ε))
  have hNreal : 0 < (N : ℝ) := (le_max_left _ _).trans_lt hN
  let δ₀ := l/(N : ℝ)
  have hδ₀ : 0 < δ₀ := div_pos hl hNreal
  have hbase : 2*δ₀ < ε := by
    dsimp [δ₀]
    have h := (div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hN)
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hNreal).2 (by simpa only [mul_comm] using h)
  let size (n : ℕ) := N*2^n
  let r (n : ℕ) := (1/2 : ℝ)^n
  let δ (n : ℕ) := δ₀*r n
  have hr (n : ℕ) : 0 < r n := pow_pos (by norm_num) _
  have hr1 (n : ℕ) : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hδ (n : ℕ) : 0 < δ n := mul_pos hδ₀ (hr n)
  have hwidth (n : ℕ) : (size n : ℝ)*δ n = l := by
    dsimp [size,δ,δ₀,r]
    push_cast
    field_simp [hNreal.ne']
    rw [← mul_pow]
    norm_num
  let S (n : ℕ) := cellsMeeting a c (δ n) (size n) K
  let T (n : ℕ) := cellsMeeting a c (δ n) (size n) J
  have hsub (n : ℕ) (i : Fin (size n) × Fin (size n)) :
      cell a c (δ n) i ⊆ meshSquare a c l := by
    rw [← hwidth n]
    exact cell_subset_grid (hδ n) i
  have hcoverK (n : ℕ) : K ⊆ ⋃ i ∈ S n, cell a c (δ n) i := by
    apply support_subset_cellsMeeting (hδ n)
    rw [hwidth n]
    exact hKsquare
  have hcoverJ (n : ℕ) : J ⊆ ⋃ i ∈ T n, cell a c (δ n) i := by
    apply support_subset_cellsMeeting (hδ n)
    rw [hwidth n]
    exact hJsquare
  have hsmall (n : ℕ) : 2*δ n < ε := by
    have h := mul_le_mul_of_nonneg_left (hr1 n) hδ₀.le
    dsimp [δ]
    linarith
  have hnear (n : ℕ) : (⋃ i ∈ S n, cell a c (δ n) i) ⊆ V :=
    cellsMeeting_subset_neighborhood hclear (hsmall n)
  let m (n : ℕ) := Fintype.card (Fin (size n) × Fin (size n))
  let e (n : ℕ) := Fintype.equivFin (Fin (size n) × Fin (size n))
  let test (n : ℕ) (i : Fin (m n)) :=
    let j := (e n).symm i
    (cellIntegral U (a+(j.1 : ℕ)*δ n) (c+(j.2 : ℕ)*δ n) (δ n)).comp H.subtypeL
  have hcount (n : ℕ) : (m n : ℝ) ≤ (N : ℝ)^2/((1/2 : ℝ)^n)^2 := by
    simpa only [Finset.card_univ] using dyadic_cell_count (N := N) (n := n) Finset.univ
  let D := (N : ℝ)^2
  let C := 2*L*M*δ₀^2
  have hD : 0 ≤ D := sq_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (v : Fin m → H), Orthonormal ℝ v → ∑ i, ‖A (v i)‖^2 ≤ C
  apply N30_2FiniteTests.exists_uniform_sum_bound_of_tests A m test hD hC hcount
  intro n x hx
  have hz (i : Fin (size n) × Fin (size n)) :
      cellIntegral U (a+(i.1 : ℕ)*δ n) (c+(i.2 : ℕ)*δ n) (δ n) x.1 = 0 := by
    have h := hx (e n i)
    simpa only [test,Equiv.symm_apply_apply,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply] using h
  have h := completed_twice_cutoff_norm hU hl (hδ n) φ hφK hφone hψ hθ hψB hθB
    hP hQ hL hM hvalψ hvalθ hgradψ hgradθ (S n) (T n) (fun i _ => hsub n i)
    (fun z hz' => hsuppψ z (fun hk => hz' (hcoverK n hk)))
    (fun z hz' => hsuppθ z (fun hk => hz' (hcoverJ n hk)))
    (fun z hz' => by
      have hN : ∀ᶠ w in 𝓝 z, w ∈ V := hV.mem_nhds (hnear n hz')
      exact hN.mono (fun w hw => hone hw)) x.2 (fun i _ => hz i)
  change ‖mulGrad U ψ hψ x.1‖ ≤ C*((1/2 : ℝ)^n)^2*‖x.1‖
  refine h.trans_eq ?_
  dsimp [C,δ,r]
  ring

end IGBlueprint.Lib.N30_2GridHilbertSchmidt
