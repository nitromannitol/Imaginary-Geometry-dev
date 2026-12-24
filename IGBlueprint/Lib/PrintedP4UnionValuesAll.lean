import IGBlueprint.Lib.PrintedP4UnionValuesMany

/-!
# The mean of the field given two stopped flow lines: its values on every side chart

It is `union_values` without the conditions that the point of one line be off the other line and off
the real line. A side chart whose half disk lies in the complement of the two lines is enough.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV

/-- **Values of the mean, on every side chart.** At every point of either stopped line, the mean has that line's flow
line values on each side where a half disk fits into the complement of the two lines. The point may lie on the other
line too (an arc shared after a merge, or a point which the other line touches from the far side), and it may lie on
the real line (a line touching it, seen from the side away from it). On the real line off both lines the mean has the
boundary data of `h`. -/
theorem union_values_all {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hGm : G ≤ mΩ)
    (k x φ θ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ)
    (X : Ω → Curve) (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, X ω = completedTrace (η ω) (ζ ω))
    (σ : Ω → ℝ≥0∞) (τ : Ω → ℝ) (hσ : AEMeasurable σ P) (hτ : AEMeasurable τ P)
    (hσζ : ∀ᵐ ω ∂P, σ ω ≤ ζ ω)
    (hrec : AEMeasurable (unionRec η ζ z γ k θ σ τ) P)
    (hG : readSigma P (unionRec η ζ z γ k θ σ τ) ≤ G)
    (M : Ω → HField)
    (hharm : ∀ᵐ ω ∂P, HarmonicDist (M ω) (unionRest η z γ k θ σ τ ω))
    (hmean : GreenGiven P G h M (unionRest η z γ k θ σ τ)) :
    ∀ᵐ ω ∂P,
      let A := Passage.ray hWin z (γ ω) k θ
      let B := boundaryPassage k φ (X ω)
      let V := unionRest η z γ k θ σ τ ω
      let E := closure (η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ ω})
      let F := closure (A.pos '' (A.I ∩ Iic (τ ω)))
      (∀ r ∈ A.I, r < τ ω → BankedIn k (M ω) A V r) ∧
      (∀ r ∈ B.I, B.pos r ∈ η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ ω} →
        BankedIn k (M ω) B V r) ∧
      (∀ y : ℝ, (y : ℂ) ∉ E → (y : ℂ) ∉ F → y ∉ b.changes →
        Tendsto (hvalue (M ω)) (𝓝[V] (y : ℂ)) (𝓝 (b.value y))) := by
  -- one boundary line and one interior line, each stopped once
  set η' : Fin 1 → Ω → ℝ≥0 → ℂ := fun _ => η
  set ζ' : Fin 1 → Ω → ℝ≥0∞ := fun _ => ζ
  set γ' : Fin 1 → Ω → Ray := fun _ => γ
  set ξ : Fin 2 → Fin 1 ⊕ Fin 1 := ![.inl 0, .inr 0]
  set R := fun (ω : Ω) (j : Fin 2) => stopRec η' ζ' (fun _ => z) γ' k (fun _ => θ) ξ (fun _ => σ) (fun _ => τ) j ω
    with hR
  set D : (ℝ≥0∞ × ℝ) × (ℝ≥0∞ × (ℚ≥0 → ℂ)) × (ℚ → ℂ) →
      Fin 2 → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) :=
    fun u => ![.inl (u.1.1, u.2.1), .inr (u.1.2, u.2.2)] with hD
  have hDm : Measurable D := by
    refine Measurable.of_eval fun j => ?_
    fin_cases j
    · exact measurable_inl.comp (measurable_fst.fst.prodMk measurable_snd.fst)
    · exact measurable_inr.comp (measurable_fst.snd.prodMk measurable_snd.snd)
  have hRD : R = D ∘ unionRec η ζ z γ k θ σ τ := by
    funext ω j
    fin_cases j <;> rfl
  have hRm : AEMeasurable R P := hRD ▸ hDm.comp_aemeasurable hrec
  have hRG : readSigma P R ≤ G := by
    refine le_trans (MeasurableSpace.generateFrom_le fun S hS => ?_) hG
    obtain ⟨hSm, T, ⟨U, hU, hUT⟩, hST⟩ := hS
    refine MeasurableSpace.measurableSet_generateFrom ⟨hSm, T, ⟨D ⁻¹' U, hDm hU, ?_⟩, hST⟩
    rw [← hUT, hRD]
    rfl
  have hV : manyRest η' (fun _ => z) γ' k (fun _ => θ) ξ (fun _ => σ) (fun _ => τ) =
      unionRest η z γ k θ σ τ := by
    funext ω
    refine congrArg (H \ ·) (Set.ext fun w => ?_)
    rw [mem_iUnion, Fin.exists_fin_two]
    rfl
  have key := union_values_many (p := 1) (q := 1) (N := 2) G P hGm k hk b hb h hh hlaw (fun _ => x) (fun _ => φ)
    (fun _ => z) (fun _ => θ) η' ζ' γ' (fun _ => hη) (fun _ => hγ) (fun _ => X) (fun _ => hXm) (fun _ => hX)
    ξ (fun _ => σ) (fun _ => τ) (fun _ => hσ) (fun _ => hτ) (fun _ _ _ => hσζ) hRm hRG M
    (by rw [hV]; exact hharm) (by rw [hV]; exact hmean)
  filter_upwards [key] with ω hω
  rw [hV] at hω
  obtain ⟨h1, h2, h3⟩ := hω
  refine ⟨h1 1 0 rfl, h2 0 0 rfl, fun y hyE hyF hy => h3 y ?_ hy⟩
  rw [Fin.forall_fin_two]
  exact ⟨hyE, hyF⟩

end IGBlueprint.PrintedIV
