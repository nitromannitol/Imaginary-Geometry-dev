import IGBlueprint.Lib.PrintedP4UnionMany

/-!
# The law of the union of a boundary flow line and an interior flow line: proof

`union_law_joint_proof` has the hypotheses and the conclusion of `union_law_joint` in
`PrintedP4UnionLaw`. It is the case of two lines and two stops of `union_law_many`: the two records
are measurable functions of each other, so they carry the same information.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV

open IGBlueprint

variable {Ω : Type} [MeasurableSpace Ω]

/-- What is known from a function of an observation is known from the observation. -/
private theorem known_comp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω}
    {F : Ω → X} {g : X → Y} (hg : Measurable g) {A : Set Ω}
    (h : Known P (observed (fun ω => g (F ω))) A) : Known P (observed F) A := by
  obtain ⟨B, hB, he⟩ := h
  refine ⟨B, ?_, he⟩
  obtain ⟨C, hC, rfl⟩ := hB
  exact ⟨g ⁻¹' C, hg hC, rfl⟩

private theorem readSigma_comp_le {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (P : Measure Ω)
    (F : Ω → X) {g : X → Y} (hg : Measurable g) :
    readSigma P (fun ω => g (F ω)) ≤ readSigma P F :=
  MeasurableSpace.generateFrom_mono fun _ hA => ⟨hA.1, known_comp hg hA.2⟩

/-- The two-stop case of `union_law_many`, in the words of `union_law_joint`. The stop `a` is the
stop of the boundary line, the stop `c` that of the interior line. -/
private theorem union_joint_of_many (P : Measure Ω) [IsProbabilityMeasure P]
    (k x φ θ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ)
    (σ : Ω → ℝ≥0∞) (τ : Ω → ℝ) (hσ : AEMeasurable σ P) (hτ : AEMeasurable τ P)
    (hσζ : ∀ᵐ ω ∂P, σ ω ≤ ζ ω)
    (ξ : Fin 2 → Fin 1 ⊕ Fin 1) (a c : Fin 2) (hac : a ≠ c) (ha : ξ a = .inl 0)
    (hc : ξ c = .inr 0)
    (had : AdaptedStops P (fun _ => η) (fun _ => ζ) (fun _ => z) (fun _ => γ) k (fun _ => θ) ξ
      (fun _ => σ) (fun _ => τ)) :
    AEMeasurable (unionRec η ζ z γ k θ σ τ) P ∧
      ∃ M : Ω → HField, AEMeasurable M P ∧
        (∀ᵐ ω ∂P, HarmonicDist (M ω) (unionRest η z γ k θ σ τ ω)) ∧
        GreenGiven P (readSigma P (fun ω => (unionRec η ζ z γ k θ σ τ ω, M ω))) h M
          (unionRest η z γ k θ σ τ) := by
  have hcases : ∀ j : Fin 2, j = a ∨ j = c := by
    intro j
    omega
  obtain ⟨hAE, M, hM, hharm, hgreen⟩ := union_law_many P k hk b hb h hh hlaw
    (fun _ : Fin 1 => x) (fun _ => φ) (fun _ : Fin 1 => z) (fun _ => θ) (fun _ => η)
    (fun _ => ζ) (fun _ => γ) (fun _ => hη) (fun _ => hγ) ξ (fun _ => σ) (fun _ => τ)
    (fun _ => hσ) (fun _ => hτ) (fun _ _ _ => hσζ) had
  set many : Ω → Fin 2 → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun ω j =>
    stopRec (fun _ : Fin 1 => η) (fun _ => ζ) (fun _ : Fin 1 => z) (fun _ => γ) k (fun _ => θ) ξ
      (fun _ => σ) (fun _ => τ) j ω with hmany
  set left : (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) → ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ)) :=
    Sum.elim id (fun _ => (0, 0, fun _ => 0)) with hleft
  set right : (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) → ℝ × (ℚ → ℂ) :=
    Sum.elim (fun _ => (0, fun _ => 0)) id with hright
  have hlm : Measurable left := measurable_fun_sum measurable_id measurable_const
  have hrm : Measurable right := measurable_fun_sum measurable_const measurable_id
  set F : (Fin 2 → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) →
      (ℝ≥0∞ × ℝ) × (ℝ≥0∞ × (ℚ≥0 → ℂ)) × (ℚ → ℂ) := fun m =>
    (((left (m a)).1, (right (m c)).1), (left (m a)).2, (right (m c)).2) with hFdef
  have hF : Measurable F := by
    have h1 : Measurable fun m : Fin 2 → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) =>
        left (m a) := hlm.comp (measurable_pi_apply a)
    have h2 : Measurable fun m : Fin 2 → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) =>
        right (m c) := hrm.comp (measurable_pi_apply c)
    exact (h1.fst.prodMk h2.fst).prodMk (h1.snd.prodMk h2.snd)
  set G : (ℝ≥0∞ × ℝ) × (ℝ≥0∞ × (ℚ≥0 → ℂ)) × (ℚ → ℂ) →
      Fin 2 → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun u j =>
    if j = a then .inl (u.1.1, u.2.1) else .inr (u.1.2, u.2.2) with hGdef
  have hG : Measurable G := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j = a
    · simp only [hGdef, if_pos hj]
      exact measurable_inl.comp (measurable_fst.fst.prodMk measurable_snd.fst)
    · simp only [hGdef, if_neg hj]
      exact measurable_inr.comp (measurable_fst.snd.prodMk measurable_snd.snd)
  have hma : ∀ ω, many ω a = .inl (σ ω, linePast η ζ (σ ω) ω) := fun ω => by
    simp [hmany, stopRec, ha]
  have hmc : ∀ ω, many ω c = .inr (τ ω, rayPast z γ k θ (τ ω) ω) := fun ω => by
    simp [hmany, stopRec, hc]
  have hFm : ∀ ω, F (many ω) = unionRec η ζ z γ k θ σ τ ω := fun ω => by
    simp only [hFdef, hma, hmc]
    rfl
  have hGu : ∀ ω, G (unionRec η ζ z γ k θ σ τ ω) = many ω := by
    intro ω
    funext j
    rcases hcases j with rfl | rfl
    · rw [hma]
      simp only [hGdef, if_pos]
      rfl
    · rw [hmc]
      simp only [hGdef, if_neg hac.symm]
      rfl
  have hrest : ∀ ω, manyRest (fun _ : Fin 1 => η) (fun _ : Fin 1 => z) (fun _ => γ) k
      (fun _ => θ) ξ (fun _ => σ) (fun _ => τ) ω = unionRest η z γ k θ σ τ ω := by
    intro ω
    set T : Fin 2 → Set ℂ := fun j => stopTrace (fun _ : Fin 1 => η) (fun _ : Fin 1 => z)
      (fun _ => γ) k (fun _ => θ) ξ (fun _ => σ) (fun _ => τ) j ω with hT
    have hTa : T a = closure (η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ ω}) := by
      simp [hT, stopTrace, ha]
    have hTc : T c = closure ((Passage.ray hWin z (γ ω) k θ).pos ''
        ((Passage.ray hWin z (γ ω) k θ).I ∩ Iic (τ ω))) := by
      simp [hT, stopTrace, hc]
    have hU : ⋃ j, T j = T a ∪ T c := by
      refine Subset.antisymm (iUnion_subset fun j => ?_)
        (union_subset (subset_iUnion T a) (subset_iUnion T c))
      rcases hcases j with rfl | rfl
      · exact subset_union_left
      · exact subset_union_right
    show H \ ⋃ j, T j = _
    rw [hU, hTa, hTc]
    rfl
  have hrec : AEMeasurable (unionRec η ζ z γ k θ σ τ) P :=
    (hF.comp_aemeasurable hAE).congr (Eventually.of_forall hFm)
  have hsig : readSigma P (fun ω => (many ω, M ω)) =
      readSigma P (fun ω => (unionRec η ζ z γ k θ σ τ ω, M ω)) := by
    refine le_antisymm ?_ ?_
    · have h1 := readSigma_comp_le P (fun ω => (unionRec η ζ z γ k θ σ τ ω, M ω))
        (hG.prodMap (measurable_id (α := HField)))
      simpa only [Prod.map, hGu, id_eq] using h1
    · have h1 := readSigma_comp_le P (fun ω => (many ω, M ω))
        (hF.prodMap (measurable_id (α := HField)))
      simpa only [Prod.map, hFm, id_eq] using h1
  refine ⟨hrec, M, hM, hharm.mono fun ω h1 => ?_, ?_⟩
  · rwa [hrest] at h1
  · rw [hsig] at hgreen
    rwa [show manyRest (fun _ : Fin 1 => η) (fun _ : Fin 1 => z) (fun _ => γ) k
      (fun _ => θ) ξ (fun _ => σ) (fun _ => τ) = unionRest η z γ k θ σ τ from funext hrest]
      at hgreen

/-- **The law of the union given the record and the mean**, with the hypotheses and the conclusion
of `union_law_joint`. -/
theorem union_law_joint_proof (P : Measure Ω) [IsProbabilityMeasure P]
    (k x φ θ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ)
    (σ : Ω → ℝ≥0∞) (τ : Ω → ℝ) (hσ : AEMeasurable σ P) (hτ : AEMeasurable τ P)
    (hσζ : ∀ᵐ ω ∂P, σ ω ≤ ζ ω)
    (hord : LineThenRay P η ζ z γ k θ σ τ ∨ RayThenLine P η ζ z γ k θ σ τ) :
    AEMeasurable (unionRec η ζ z γ k θ σ τ) P ∧
      ∃ M : Ω → HField, AEMeasurable M P ∧
        (∀ᵐ ω ∂P, HarmonicDist (M ω) (unionRest η z γ k θ σ τ ω)) ∧
        GreenGiven P (readSigma P (fun ω => (unionRec η ζ z γ k θ σ τ ω, M ω))) h M
          (unionRest η z γ k θ σ τ) := by
  rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- the boundary line first
    refine union_joint_of_many P k x φ θ z hk b hb h hh hlaw γ hγ η ζ hη σ τ hσ hτ hσζ
      ![.inl 0, .inr 0] 0 1 zero_ne_one rfl rfl ⟨fun j i hj t => ?_, fun j i hj t => ?_⟩
    · obtain rfl : j = 0 := by
        fin_cases j
        · rfl
        · simp at hj
      exact known_comp measurable_snd (h1 t)
    · obtain rfl : j = 1 := by
        fin_cases j
        · simp at hj
        · rfl
      refine known_comp (g := fun v : ({l : Fin 2 // l < (1 : Fin 2)} →
            (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) × (ℚ → ℂ) =>
          ((Sum.elim id (fun _ => (0, 0, fun _ => 0)) (v.1 ⟨0, Fin.zero_lt_one⟩) :
              ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))).1,
            (Sum.elim id (fun _ => (0, 0, fun _ => 0)) (v.1 ⟨0, Fin.zero_lt_one⟩) :
              ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))).2, v.2)) ?_ (h2 t)
      have hm : Measurable fun v : ({l : Fin 2 // l < (1 : Fin 2)} →
          (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) × (ℚ → ℂ) =>
          (Sum.elim id (fun _ => (0, 0, fun _ => 0)) (v.1 ⟨0, Fin.zero_lt_one⟩) :
            ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) :=
        (Measurable.sumElim measurable_id measurable_const).comp
          ((measurable_pi_apply _).comp measurable_fst)
      exact hm.fst.prodMk (hm.snd.prodMk measurable_snd)
  · -- the interior line first
    refine union_joint_of_many P k x φ θ z hk b hb h hh hlaw γ hγ η ζ hη σ τ hσ hτ hσζ
      ![.inr 0, .inl 0] 1 0 zero_ne_one.symm rfl rfl ⟨fun j i hj t => ?_, fun j i hj t => ?_⟩
    · obtain rfl : j = 1 := by
        fin_cases j
        · simp at hj
        · rfl
      refine known_comp (g := fun v : ({l : Fin 2 // l < (1 : Fin 2)} →
            (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) × (ℝ≥0∞ × (ℚ≥0 → ℂ)) =>
          ((Sum.elim (fun _ => (0, fun _ => 0)) id (v.1 ⟨0, Fin.zero_lt_one⟩) :
              ℝ × (ℚ → ℂ)).1,
            (Sum.elim (fun _ => (0, fun _ => 0)) id (v.1 ⟨0, Fin.zero_lt_one⟩) :
              ℝ × (ℚ → ℂ)).2, v.2)) ?_ (h2 t)
      have hm : Measurable fun v : ({l : Fin 2 // l < (1 : Fin 2)} →
          (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) × (ℝ≥0∞ × (ℚ≥0 → ℂ)) =>
          (Sum.elim (fun _ => (0, fun _ => 0)) id (v.1 ⟨0, Fin.zero_lt_one⟩) :
            ℝ × (ℚ → ℂ)) :=
        (Measurable.sumElim measurable_const measurable_id).comp
          ((measurable_pi_apply _).comp measurable_fst)
      exact hm.fst.prodMk (hm.snd.prodMk measurable_snd)
    · obtain rfl : j = 0 := by
        fin_cases j
        · rfl
        · simp at hj
      exact known_comp measurable_snd (h1 t)

end IGBlueprint.PrintedIV
