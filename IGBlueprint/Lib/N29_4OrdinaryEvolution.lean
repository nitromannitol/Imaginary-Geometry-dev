import IGBlueprint.Lib.N29_4OrdinaryThreshold
import IGBlueprint.Lib.N29_4AugmentedOrder

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.MartChar
open InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec2.T26Pv
open InteractingSLE.Restart.StoppedK2

/-- The stopped capacity driver of an ordinary legal word is an actual
integrated force evolution through its sampled terminal time. The
Brownian continuation uses an independent product factor. -/
theorem sampled_ordinary_evolution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal)
    {V : Ω → ℝ≥0 → ℝ} {t₀ : Ω → ℝ≥0}
    (hgeom : ∀ᵐ x ∂P, (X x).valid ∧ (X x).driven (V x) ∧
      ∀ t ≤ t₀ x, V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t))
    {W : ℝ≥0 → Ω → ℝ} {C : Ω → ℝ≥0}
    (hWc : ∀ x, Continuous (W · x)) (hW0 : ∀ x, W 0 x = 0)
    (hWstop : ∀ t x, W t x = W (min t (C x)) x) (hWa : StronglyAdapted G W)
    (hC : IsStoppingTime G (fun x => (C x : WithTop ℝ≥0)))
    (hM : IsLocalMartingaleBefore G P (fun x => (C x : WithTop ℝ≥0))
      (martProc (jointρ (augRho w .left 0) (augRho w .right 0)) W
        (jointV (geomLW W (fun _ => augX w .left)) (geomRW W (fun _ => augX w .right)))))
    (hM2 : IsLocalMartingaleBefore G P (fun x => (C x : WithTop ℝ≥0)) (fun t x =>
      martProc (jointρ (augRho w .left 0) (augRho w .right 0)) W
        (jointV (geomLW W (fun _ => augX w .left)) (geomRW W (fun _ => augX w .right))) t x^2-q*t))
    (hEq : ∀ᵐ x ∂P, C x = (X x).cap (t₀ x) ∧
      ∀ t ≤ t₀ x, W ((X x).cap t) x = V x t) :
    ∃ (P₀ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P₀)
      (𝓦 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → ℝ))) (B : ℝ≥0 → Ω × (ℕ → ℝ) → ℝ),
      IsRandomWordEvolutionUpTo q (P.prod P₀) ((G 0).comap Prod.fst) (Prod.fst ⁻¹' univ)
        (fun _ => augX w .left) (fun _ => augX w .right) (augRho w .left 0) (augRho w .right 0)
        (WholeField.prodFiltration G 𝓦) (fun t p => W t p.1)
        (fun i t p => geomLW W (fun _ => augX w .left) i t p.1)
        (fun j t p => geomRW W (fun _ => augX w .right) j t p.1)
        B (fun p => (C p.1 : ℝ≥0∞)) ∧
      (∀ p, Continuous (B · p)) ∧
      (∀ᵐ x ∂P, (C x : ℝ≥0∞) < thresholdTime (augRho w .left 0) (augRho w .right 0) (W · x)
        (fun i t => geomLW W (fun _ => augX w .left) i t x)
        (fun j t => geomRW W (fun _ => augX w .right) j t x)) := by
  have hthreshold : ∀ᵐ x ∂P, x ∈ (univ : Set Ω) → (C x : ℝ≥0∞) <
      thresholdTime (augRho w .left 0) (augRho w .right 0) (W · x)
        (fun i t => geomLW W (fun _ => augX w .left) i t x)
        (fun j t => geomRW W (fun _ => augX w .right) j t x) := by
    filter_upwards [hgeom,hEq] with x hx he _
    obtain ⟨c,hc,hVc⟩ := hx.2.1.2.1
    have hWv (u : ℝ≥0) : W u x = c (min u ((X x).cap (t₀ x))) := by
      rw [hWstop u x,he.1]
      obtain ⟨t,ht,htc⟩ := cap_range_Icc hx.1 (min_le_right u ((X x).cap (t₀ x)))
      rw [←htc,he.2 t ht,hVc]
      rfl
    rw [he.1]
    -- The unit-sample geometry and the actual sample geometry use identical drivers.
    exact actual_clamped_threshold hx.1 hw hx.2.1 hc hVc (t₀ x) (hWc x) (hW0 x) hWv hx.2.2
  obtain ⟨P₀,hP₀,𝓦,B,hEv,hBc,_⟩ :=
    isRandomWordEvolutionUpTo_prod_of_martProc hq (𝒢 := G 0) (le_refl _) (F := univ)
      MeasurableSet.univ (xL := fun _ => augX w .left) (xR := fun _ => augX w .right)
      measurable_const measurable_const (fun _ => (augX_ordered hw).2.1)
      (fun _ => (augX_ordered hw).2.2.2) (fun _ => (augX_ordered hw).1)
      (fun _ => (augX_ordered hw).2.2.1) hW0 hWc hWa hC hM hM2 (hthreshold.mono fun x hx h => (hx h).le)
  exact ⟨P₀,hP₀,𝓦,B,hEv,hBc,hthreshold.mono fun x hx => hx (mem_univ x)⟩

end IGBlueprint.Lib.N29_4
