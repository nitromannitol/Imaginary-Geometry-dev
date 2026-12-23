import IGBlueprint.Lib.N4_1DiffFam

/-! # Node 4.1, fact 5: the limit of the tested active means, side by side

`tendsto_side`: with the pieces and stops of `N4_1DiffFam`, the sum of the active means of the pushed
pieces of one side at their stops tends in measure to the tested mean at the final stop of that side.
`cmT_eq_active`: this active mean is read with the reworded word in the common coordinate. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N4_1Diff

open IGBlueprint IGBlueprint.Lib.N2_2Integrand IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Green
  IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ}

/-- The points of a guarded set are not swallowed at the guard. -/
theorem Guard.notMem {D : Set ℂ} {T : Ω → ℝ≥0} (h : Guard P F w X β D T) (hC : Ev q w P F X β)
    (hD : D ⊆ QuantumZipper.H) : ∀ᵐ ω ∂P, ∀ z ∈ D, z ∉ (X ω).toDrive.hull (T ω) := by
  obtain ⟨-, δ, R, M, -, h2⟩ := h
  filter_upwards [h2, (evol hC).2.2.2.2] with ω hω hP z hz
  exact InteractingSLE.Coupling.notMem_fwdHull_of_alive hP.2.2.2.1 hω.1 (hD hz) (hω.2.2.2 z hz).1

omit mΩ in
/-- A point with a nonzero Poisson factor is not swallowed. -/
theorem notMem_of_pkW {G : Set Ω} {u : ℝ} (hu : 0 ≤ u) {z : ℂ} {ω : Ω}
    (h : pkW (drvW X) (drvζ X) G u (z, ω) ≠ 0) : z ∉ (X ω).toDrive.hull u.toNNReal := by
  intro hz
  apply h
  unfold pkW
  split_ifs with hc
  · refine pk_eq_zero_of_le ?_
    have := hz.2
    rwa [Real.coe_toNNReal u hu, ← max_eq_left hu] at this
  · rfl

theorem cmT_eq_active {T : Ω → ℝ≥0} {ω : Ω} (hw : Reg (X ω)) {ψ : HTest}
    (hψ : ∀ z ∈ tsupport ψ, z ∉ (X ω).toDrive.hull (T ω)) :
    cmT q w X T ψ ω = ∫ z, activeMean q w (X ω) (T ω) z * ψ z := by
  unfold cmT
  congr 1
  funext z
  by_cases hz : z ∈ tsupport ψ
  · congr 1
    have h1 : QuantumZipper.fwdMap (X ω).toDrive.realDriver (T ω) z ∈ QuantumZipper.H :=
      im_centered_pos hw.W (ψ.tsupport_subset hz) (hψ z hz)
    show uExt q w X ω (T ω) (QuantumZipper.fwdMap (X ω).toDrive.realDriver (T ω) z) - _ =
      ((X ω).reword w (T ω)).mean q (QuantumZipper.fwdMap (X ω).toDrive.realDriver (T ω) z) - _
    rw [eqOn_uExt q w X ω (T ω) h1]
    rfl
  · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]

/-- **One side.** `Pu` is the push of the tests of the middle cap to the coordinate `g` of the side. -/
theorem tendsto_side {V : Window} (hq : 0 < q) (hX : Good q w P F X β) {σ : Ω → ℝ≥0}
    (hσ : Stops P F σ) {g : ℂ → ℂ} {Pu : Test V → HTest}
    (hP1 : ∀ φ, tsupport (Pu φ) ⊆ g '' tsupport φ)
    (hP2 : ∀ φ, ∀ z ∈ points V, Pu φ (g z) ≠ 0 → φ z ≠ 0) {χ : Test V}
    {ι : ℕ → Type} [∀ k, Fintype (ι k)] {χ' : ∀ k, ι k → Test V}
    (hP3 : ∀ k, (∀ y, ∑ i, Pu (χ' k i) y = Pu χ y) ∧ ∀ y, ∑ i, |Pu (χ' k i) y| = |Pu χ y|)
    {T : ∀ k, ι k → Ω → ℝ≥0} (hG : ∀ k i, Guard P F w X β (g '' tsupport (χ' k i)) (T k i))
    (hTσ : ∀ k i, ∀ᵐ ω ∂P, T k i ω ≤ σ ω)
    (hex : ∀ᵐ ω ∂P, ∀ y ∈ points V, ∀ u < σ ω, g y ∉ (X ω).toDrive.hull u →
      ∀ᶠ k in atTop, ∀ i, χ' k i y ≠ 0 → u < T k i ω)
    {m : Ω → ℝ} (hm : HasMean q w P X β σ (Pu χ) m) :
    TendstoInMeasure P (fun k ω => ∑ i, cmT q w X (T k i) (Pu (χ' k i)) ω) atTop m := by
  have hC := ev_of_good hX
  refine tendsto_sum_cmT hC hq hσ hm (fun k => (hP3 k).1) (fun k z => ((hP3 k).2 z).le)
    (fun k i => (hG k i).isProt hC (hP1 _)) hTσ ?_
  filter_upwards [hex] with ω hω u hu0 huσ z hz hpk
  obtain ⟨y, hy, rfl⟩ := hP1 χ (subset_tsupport _ hz)
  have hyV := χ.tsupport_subset hy
  have huσ' : u.toNNReal < σ ω := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u hu0.le]; exact huσ
  filter_upwards [hω y hyV _ huσ' (notMem_of_pkW hu0.le hpk)] with k hk i hi
  have := hk i (hP2 _ y hyV hi)
  rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal u hu0.le] at this

end IGBlueprint.Lib.N4_1Diff
