import IGBlueprint.Lib.N3_2GeneratedPath
import InteractingSLE.Spec.ZhanGT4.A2Part3IDCoinc

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE Coupling.MartMeans

/-- Duplicating a right root in a positive full-lifetime evolution
preserves the integrated evolution, including its cluster threshold. -/
theorem duplicate_right_root_evolution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {k a b c : ℝ} {W B : ℝ≥0 → Ω → ℝ}
    {VL VR : Fin 1 → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (h : IsIntegratedSLEEvolution k (fun _=>0) (fun _=>0) (fun _=>a) (fun _=>b+c) P 𝓕 W VL VR B ζ)
    (hTop : ∀ᵐ ω ∂P,ζ ω=⊤) :
    IsIntegratedSLEEvolution k (fun _ : Fin 1=>0) (fun _ : Fin 2=>0) (fun _=>a) ![b,c]
      P 𝓕 W VL (fun _=>VR 0) B ζ := by
  refine ⟨h.1,h.2.1,h.2.2.1,fun _=>h.2.2.2.1 0,?_⟩
  filter_upwards [h.2.2.2.2,hTop] with ω hω htop
  obtain ⟨h0,hL0,hR0,hWc,hLc,hRc,hLa,hLw,hRw,hRa,hLi,hRi,hWe,hLe,hRe,hLn,hRn,hth,hth0,hthT⟩ := hω
  refine ⟨h0,hL0,fun _=>hR0 0,hWc,hLc,fun _=>hRc 0,hLa,hLw,fun t ht _=>hRw t ht 0,
    fun t ht i j hij=>le_rfl,hLi,fun t ht _=>hRi t ht 0,?_,hLe,fun t ht _=>hRe t ht 0,hLn,fun _=>hRn 0,?_,?_,?_⟩
  · intro t ht
    have H := hWe t ht
    simp only [Fin.sum_univ_one,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at H ⊢
    rw [H]
    have hI := hRi t ht 0
    simp_rw [add_div]
    rw [intervalIntegral.integral_add (by simpa [div_eq_mul_inv] using hI.const_mul b)
      (by simpa [div_eq_mul_inv] using hI.const_mul c)]
  · intro t ht
    have H := hth t ht
    unfold ForceWord.ThresholdCondition at H ⊢
    simp only [Finset.sum_filter,Fin.sum_univ_one,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at H ⊢
    by_cases he : VR 0 t ω = W t ω <;> simpa only [he,if_true,if_false,add_zero] using H
  · rw [htop]; simp
  · intro T hT hT'
    rw [htop] at hT'
    exact (ENNReal.coe_ne_top hT').elim

/-- A left duplicate at the same root uses the native monotone
surjection splitting of the actual integrated evolution. -/
theorem duplicate_left_root_evolution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {k a b c : ℝ} {W B : ℝ≥0 → Ω → ℝ}
    {VL VR : Fin 1 → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (h : IsIntegratedSLEEvolution k (fun _=>0) (fun _=>0) (fun _=>a+b) (fun _=>c) P 𝓕 W VL VR B ζ) :
    IsIntegratedSLEEvolution k (fun _ : Fin 2=>0) (fun _ : Fin 1=>0) ![a,b] (fun _=>c)
      P 𝓕 W (fun _=>VL 0) VR B ζ := by
  apply ZhanGT4.A2P3ID.IsIntegratedSLEEvolution.splitAlong (π:=fun _ : Fin 2=>(0:Fin 1))
    (fun _ _ _=>le_rfl) (fun i=>⟨0,Subsingleton.elim _ _⟩) _ h
  intro i
  fin_cases i
  simp [Fin.sum_univ_two]

/-- The actual stopped boundary data, and its jump set, are invariant
under splitting the right root weight into two coincident marks. -/
theorem duplicate_right_root_data (k a b c l r : ℝ) :
    forceBoundaryData k (fun _ : Fin 1=>a) (![b,c]:Fin 2 → ℝ) (fun _=>l) (fun _=>r)=
      forceBoundaryData k (fun _ : Fin 1=>a) (fun _ : Fin 1=>b+c) (fun _=>l) (fun _=>r) ∧
    forceJumpSet (fun _ : Fin 1=>l) (fun _ : Fin 2=>r)=forceJumpSet (fun _ : Fin 1=>l) (fun _ : Fin 1=>r) := by
  constructor
  · funext x
    simp only [forceBoundaryData,Finset.sum_filter,Fin.sum_univ_one,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    by_cases hx : x<0 <;> by_cases hr : r≤x <;> simp [hx,hr]
  · ext x
    simp [forceJumpSet,Set.range_const]

theorem duplicate_left_root_data (k a b c l r : ℝ) :
    forceBoundaryData k (![a,b]:Fin 2 → ℝ) (fun _ : Fin 1=>c) (fun _=>l) (fun _=>r)=
      forceBoundaryData k (fun _ : Fin 1=>a+b) (fun _ : Fin 1=>c) (fun _=>l) (fun _=>r) ∧
    forceJumpSet (fun _ : Fin 2=>l) (fun _ : Fin 1=>r)=forceJumpSet (fun _ : Fin 1=>l) (fun _ : Fin 1=>r) := by
  constructor
  · funext x
    simp only [forceBoundaryData,Finset.sum_filter,Fin.sum_univ_one,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    by_cases hx : x<0 <;> by_cases hl : x<l <;> simp [hx,hl]
  · ext x
    simp [forceJumpSet,Set.range_const]

/-- The actual optional characteristic law is unchanged by a duplicate
right root, since its harmonic boundary input is literally identical. -/
theorem duplicate_right_root_charFun {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {k a b c : ℝ} {W : ℝ≥0 → Ω → ℝ}
    {VL VR : Fin 1 → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {H : Ω → HField}
    (h : IsCouplingCharFun k (fun _=>a) (fun _=>b+c) P 𝓕 W VL VR ζ H) :
    IsCouplingCharFun k (fun _=>a) (![b,c]:Fin 2 → ℝ) P 𝓕 W VL (fun _=>VR 0) ζ H := by
  intro τ hτ hτζ u hu φ
  apply h τ hτ hτζ u _ φ
  intro ω
  have h' := hu ω
  have hL : (fun i : Fin 1=>VL i ((τ ω).untopD 0) ω-W ((τ ω).untopD 0) ω)=
      fun _=>VL 0 ((τ ω).untopD 0) ω-W ((τ ω).untopD 0) ω := by funext i; fin_cases i; rfl
  have hR : (fun i : Fin 1=>VR i ((τ ω).untopD 0) ω-W ((τ ω).untopD 0) ω)=
      fun _=>VR 0 ((τ ω).untopD 0) ω-W ((τ ω).untopD 0) ω := by funext i; fin_cases i; rfl
  rw [hL,hR]
  rw [hL] at h'
  obtain ⟨hD,hJ⟩ := duplicate_right_root_data k a b c (VL 0 ((τ ω).untopD 0) ω-W ((τ ω).untopD 0) ω)
    (VR 0 ((τ ω).untopD 0) ω-W ((τ ω).untopD 0) ω)
  rw [hD,hJ] at h'
  exact h'

/-- Symmetric left-root duplication of the actual optional characteristic law. -/
theorem duplicate_left_root_charFun {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {k a b c : ℝ} {W : ℝ≥0 → Ω → ℝ}
    {VL VR : Fin 1 → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {H : Ω → HField}
    (h : IsCouplingCharFun k (fun _=>a+b) (fun _=>c) P 𝓕 W VL VR ζ H) :
    IsCouplingCharFun k (![a,b]:Fin 2 → ℝ) (fun _=>c) P 𝓕 W (fun _=>VL 0) VR ζ H := by
  intro τ hτ hτζ u hu φ
  apply h τ hτ hτζ u _ φ
  intro ω
  have h' := hu ω
  have hL : (fun i : Fin 1=>VL i ((τ ω).untopD 0) ω-W ((τ ω).untopD 0) ω)=
      fun _=>VL 0 ((τ ω).untopD 0) ω-W ((τ ω).untopD 0) ω := by funext i; fin_cases i; rfl
  have hR : (fun i : Fin 1=>VR i ((τ ω).untopD 0) ω-W ((τ ω).untopD 0) ω)=
      fun _=>VR 0 ((τ ω).untopD 0) ω-W ((τ ω).untopD 0) ω := by funext i; fin_cases i; rfl
  rw [hL,hR]
  rw [hR] at h'
  obtain ⟨hD,hJ⟩ := duplicate_left_root_data k a b c (VL 0 ((τ ω).untopD 0) ω-W ((τ ω).untopD 0) ω)
    (VR 0 ((τ ω).untopD 0) ω-W ((τ ω).untopD 0) ω)
  rw [hD,hJ] at h'
  exact h'

end IGBlueprint.Lib.N3_2
