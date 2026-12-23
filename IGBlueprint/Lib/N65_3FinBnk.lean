import IGBlueprint.Lib.N65_3FinFot

/-!
# Node 65.3: the banks of two listed rays

`pair_banks`: at a common point of two listed rays which do not come together both rays have twins with known boundary values at all near times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath Twin)
open IGBlueprint.Lib.N62_8Fin (Banked)

theorem sameIn_symm {a b : Passage} {s t : ℝ} (h : a.sameIn b s t) : b.sameIn a t s := by
  obtain ⟨u, hu, v, hv, h1, h2, h3⟩ := h; exact ⟨v, hv, u, hu, h2, h1, h3.symm⟩

theorem ray_banks {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (B : Background) (k : ℝ) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ)
    (h : Ω → Fld B.U) (γ : Ω → ι → Ray) (hf : SameField B k P z θ h γ) :
    ∀ᵐ x ∂P, ∀ i j, let a := Passage.ray B.U (z i) (γ x i) k (θ i); let b := Passage.ray B.U (z j) (γ x j) k (θ j)
      IsPath a ∧ ∀ s ∈ a.I, ∀ t ∈ b.I, a.pos s = b.pos t → ¬ a.sameIn b s t → ∃ (A C : Passage) (s' t' : ℝ), Twin a A s s' ∧ Twin b C t t' ∧
        (∀ᶠ r in 𝓝 s', Banked k (h x) A r) ∧ ∀ᶠ r in 𝓝 t', Banked k (h x) C r := by
  have hk := hf.1
  obtain ⟨S, hS, -, -⟩ := N62_8Fin.rigidStep hk
  filter_upwards [N62_8Fin.pairStepE hk B P z θ h γ hf (N62_8Fin.testOf S) (N62_8Fin.testStep hk S hS)] with x hP
  intro i j a b
  obtain ⟨pa, pb, h1⟩ := hP i j
  obtain ⟨-, -, h2⟩ := hP j i
  refine ⟨pa, fun s hs t ht hst hn => ?_⟩
  obtain ⟨-, C, -, t', -, -, -, -, tC, -, -, -, bC, -⟩ := h1 s hs t ht hst hn
  obtain ⟨-, A, -, s', -, -, -, -, tA, -, -, -, bA, -⟩ := h2 t ht s hs hst.symm fun h => hn (sameIn_symm h)
  exact ⟨A, C, s', t', tA, tC, bA, bC⟩

/-- **The banks of two listed rays of the half-plane.** -/
theorem pair_banks {K : ℝ} {w : Word} (u : ℂ) (hK : narrow K) : ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
    ∀ (i : ℕ) (s : Side) (j : ℕ) (s' : Side), planeList i ∈ H → planeList j ∈ H →
      IsPath (lray d s i) ∧ ∀ τ ∈ (lray d s i).I, ∀ β ∈ (lray d s' j).I, (lray d s i).pos τ = (lray d s' j).pos β → ¬ (lray d s i).sameIn (lray d s' j) τ β →
        ∃ (A C : Passage) (τ' β' : ℝ), Twin (lray d s i) A τ τ' ∧ Twin (lray d s' j) C β β' ∧
          (∀ᶠ r in 𝓝 τ', Banked (dual K) (originalField d) A r) ∧ ∀ᶠ r in 𝓝 β', Banked (dual K) (originalField d) C r := by
  obtain ⟨n, hn, hn'⟩ := exists_list
  have hk := N47_2Fin.dual_flowing hK.1
  have hb := N47_2Fin.outerSteps_valid K w
  obtain ⟨-, h1, h2, h3, -⟩ := N43_4Fin.same_field (θ := 0) hk hb hn
  have hS : SameField (.proper hWin (w.outerSteps K).mean) (dual K) (w.outerSteps K).law (fun i : ℕ × Side => planeList (n i.1)) (fun i => i.2.θ) id
      fun h i => halfRay (dual K) i.2.θ (w.outerSteps K) (planeList (n i.1)) h :=
    ⟨hk, h1, h2, h3, fun i => (N43_4Fin.same_field (θ := i.2.θ) hk hb hn).2.2.2.2 i.1⟩
  have h4 := ray_banks _ _ _ _ _ _ _ hS
  rw [← N56_9Fin.out_law] at h4
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable h4] with g hg
  intro d i s j s' hi hj
  have h5 := hg (i, s) (j, s')
  simp only [hn' i hi, hn' j hj] at h5
  exact h5

end IGBlueprint.Lib.N65_3Fin
