import IGBlueprint.Lib.PrintedP4Full3Defs
import IGBlueprint.Lib.PrintedP4UMFAny

/-!
# The record with stops in `[-∞, ∞]` is read from the field and the stops

No property of the stops is used: the pieces are measurable functions of the field and the time.
-/

set_option autoImplicit false
-- the hypotheses keep the names they have in the theorems
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV

open InteractingSLE InteractingSLE.Restart

variable {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ}

/-- The record is a measurable function of the field and the values of the stops. -/
theorem full2_read (P : Measure Ω) [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k) {b : Steps}
    (hb : b.valid) {h : Ω → HField} (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law) {x φ : Fin p → ℝ} {z : Fin q → ℂ} {θ : Fin q → ℝ}
    {η : Fin p → Ω → ℝ≥0 → ℂ} {ζ : Fin p → Ω → ℝ≥0∞} {γ : Fin q → Ω → Ray}
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (ξ : Fin N → Fin p ⊕ Fin q) :
    ∃ A : HField × (Fin N → ℝ≥0∞) × (Fin N → EReal) → Rec2 N, Measurable A ∧
      ∀ᵐ ω ∂P, ∀ (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → EReal),
        rec2 η ζ z γ k θ ξ σ ρ ω = A (h ω, (fun j => σ j ω), fun j => ρ j ω) := by
  have hu := IGBlueprint.Lib.N42_1WordField.steps_mean_spec hb
  set X : HField → HField := InteractingSLE.WholeField.centredField id b.mean with hX
  have hXm : Measurable X := LQGMetric.measurable_distOn_iff.2 fun ψ => by
    simp only [hX, InteractingSLE.WholeField.centredField]
    exact (LQGMetric.measurable_distOn_apply ψ).sub measurable_const
  have hbot : ((⊥ : TopologicalSpace.Opens ℂ) : Set ℂ) ⊆ QuantumZipper.H := by simp
  have hbot' : closure ((⊥ : TopologicalSpace.Opens ℂ) : Set ℂ) = ∅ := by simp
  obtain ⟨G, hGm, hGd⟩ := InteractingSLE.GFF.exists_markovMap_upperHalfPlane hbot
  have hXG : Measurable fun f => InteractingSLE.LocalSets.markovCompl G (X f) :=
    (InteractingSLE.LocalSets.measurable_markovCompl hGm).comp hXm
  have hz : LQGMetric.IsZeroBoundaryGFF InteractingSLE.upperHalfPlaneOpens
      (InteractingSLE.WholeField.centredField h b.mean) P :=
    InteractingSLE.Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hh hu
  have lineL : ∀ i, ∃ L : HField × ℝ≥0∞ → ℝ≥0∞ × (ℚ≥0 → ℂ), Measurable L ∧
      ∀ᵐ ω ∂P, ∀ s, linePast (η i) (ζ i) s ω = L (h ω, s) := by
    intro i
    obtain ⟨T, R, -, hR, Hl⟩ := line_read P k (x i) (φ i) hk b hb h hh (η i) (ζ i) (hη i)
      b.mean hu ⊥ hbot G hGm (hGd hz)
    refine ⟨fun a => R (InteractingSLE.LocalSets.markovCompl G (X a.1), a.2),
      hR.comp ((hXG.comp measurable_fst).prodMk measurable_snd), ?_⟩
    filter_upwards [Hl] with ω hf s
    refine (hf.2 s ?_).symm
    refine le_of_le_of_eq le_top (hf.1.trans ?_).symm
    simp [InteractingSLE.Sec6.firstEntrance]
  have rayQ : ∀ i, ∃ Q : HField × ℝ → (ℚ → ℂ), Measurable Q ∧
      ∀ᵐ ω ∂P, ∀ t, rayPast (z i) (γ i) k (θ i) t ω = Q (h ω, t) := by
    intro i
    obtain ⟨T, R, -, hR, Hl⟩ := ray_past_read P k (θ i) hk b hb h hlaw b.mean (z i) (γ i)
      (hγ i) ⊥ (hγ i).1 (by rw [hbot']; exact notMem_empty _) G (hGd hz)
    refine ⟨fun a => R (InteractingSLE.LocalSets.markovCompl G (X a.1), a.2),
      hR.comp ((hXG.comp measurable_fst).prodMk measurable_snd), ?_⟩
    filter_upwards [Hl] with ω hf t
    exact (hf t fun s _ _ => by rw [hbot']; exact notMem_empty _).1.symm
  choose L hLm hL using lineL
  choose Q hQm hQ using rayQ
  have wholeW : ∀ i, ∃ W : HField → (ℚ → ℂ), Measurable W ∧
      ∀ᵐ ω ∂P, rayWhole (z i) (γ i) k (θ i) ω = W (h ω) := by
    intro i
    have hcont : ∀ i, ∀ᵐ ω ∂P, ContinuousOn (η i ω) {t | (t : ℝ≥0∞) ≤ ζ i ω} := by
      intro i
      obtain ⟨_, _, W, _, _, _, _, _, htr⟩ := hη i
      filter_upwards [htr] with ω hω
      have h1 := hω.2.1.add (continuousOn_const (c := (x i : ℂ)))
      exact h1.congr fun t _ => by simp
    have hray : ∀ i, ∀ᵐ ω ∂P, RayFacts (around hWin (z i)) (z i) (γ i ω) := fun i =>
      ae_rayFacts P k (θ i) hk b hb h (z i) (γ i) (hγ i)
    obtain ⟨Φ, B, hΦ, -, Hr⟩ := full_records_read (N := 1) P k hk b hb h hh hlaw x φ z θ η ζ
      γ hη hγ (fun _ => .inr i) (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => nofun) (fun _ => true) (fun _ _ => nofun) (fun _ _ _ => nofun) hcont hray ⊥
      (by rw [hbot']; exact isCompact_empty) (by rw [hbot']; exact empty_subset _) G hGm (hGd hz)
      1 le_rfl
    refine ⟨fun f => Sum.elim (fun _ _ => 0) Prod.snd
        (Φ (InteractingSLE.LocalSets.markovCompl G (X f)) 0),
      (measurable_const.sumElim measurable_snd).comp
        ((measurable_pi_apply 0).comp (hΦ.comp hXG)), ?_⟩
    filter_upwards [Hr] with ω hf
    have hB := hf.1.1 fun j _ => by rw [hbot']; exact disjoint_empty _
    have e := hf.2 hB 0 Nat.one_pos
    have e' : Φ (InteractingSLE.LocalSets.markovCompl G (X (h ω))) 0
        = .inr (0, rayWhole (z i) (γ i) k (θ i) ω) := e.trans (by simp [fullRec])
    simp only [e', Sum.elim_inr]
  choose W hWm hW using wholeW
  refine ⟨fun a j => Sum.elim (fun i => .inl (a.2.1 j, L i (a.1, a.2.1 j)))
    (fun i => .inr (a.2.2 j, if a.2.2 j = ⊤ then W i a.1
      else if a.2.2 j = ⊥ then 0 else Q i (a.1, (a.2.2 j).toReal))) (ξ j), ?_, ?_⟩
  · refine measurable_pi_iff.2 fun j => ?_
    have hs : Measurable fun a : HField × (Fin N → ℝ≥0∞) × (Fin N → EReal) => a.2.1 j :=
      (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
    have hr : Measurable fun a : HField × (Fin N → ℝ≥0∞) × (Fin N → EReal) => a.2.2 j :=
      (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
    rcases ξ j with i | i
    · exact measurable_inl.comp (hs.prodMk ((hLm i).comp (measurable_fst.prodMk hs)))
    · refine measurable_inr.comp (hr.prodMk ?_)
      refine Measurable.ite (hr (measurableSet_singleton _)) ((hWm i).comp measurable_fst) ?_
      exact Measurable.ite (hr (measurableSet_singleton _)) measurable_const
        ((hQm i).comp (measurable_fst.prodMk (measurable_ereal_toReal.comp hr)))
  · filter_upwards [ae_all_iff.2 hL, ae_all_iff.2 hQ, ae_all_iff.2 hW] with ω hLω hQω hWω σ ρ
    funext j
    unfold rec2
    rcases ξ j with i | i
    · simp only [Sum.elim_inl]
      rw [hLω i]
    · simp only [Sum.elim_inr]
      rw [hWω i, hQω i]

/-- The record is measurable. -/
theorem full2_aemeasurable (P : Measure Ω) [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k)
    {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law) {x φ : Fin p → ℝ} {z : Fin q → ℂ} {θ : Fin q → ℝ}
    {η : Fin p → Ω → ℝ≥0 → ℂ} {ζ : Fin p → Ω → ℝ≥0∞} {γ : Fin q → Ω → Ray}
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    {ξ : Fin N → Fin p ⊕ Fin q} {σ : Fin N → Ω → ℝ≥0∞} {ρ : Fin N → Ω → EReal}
    (hσ : ∀ j, AEMeasurable (σ j) P) (hρ : ∀ j, AEMeasurable (ρ j) P) :
    AEMeasurable (rec2 η ζ z γ k θ ξ σ ρ) P := by
  obtain ⟨A, hA, hAe⟩ := full2_read P hk hb hh hlaw hη hγ ξ
  refine (hA.comp_aemeasurable (hlaw.1.prodMk ((show AEMeasurable (fun ω j => σ j ω) P from aemeasurable_pi_lambda hσ).prodMk
    (show AEMeasurable (fun ω j => ρ j ω) P from aemeasurable_pi_lambda hρ)))).congr ?_
  filter_upwards [hAe] with ω h1
  exact (h1 σ ρ).symm

end IGBlueprint.PrintedIV
