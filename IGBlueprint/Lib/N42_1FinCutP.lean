import IGBlueprint.Lib.N42_1FinCutL
import IGBlueprint.Lib.N42_1FinProj
import IGBlueprint.Lib.N4_1Transfer

/-!
# Node 42.1: the record is read from the remainder on the safe event

Let `v` be orthonormal Dirichlet directions. On the event that all their supports lie in the free set of
the stage, the record of the stage is a function of the remainder of the field after the projection on `v`
(`Inv.remainder`). The events of the record inside the safe event are known by the remainder
(`known_remainder`), so the pair (safe, observation) is almost surely constant given the remainder.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint

section Const

variable {Ω T D : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace T]
  [StandardBorelSpace T] [MeasurableSpace D] [StandardBorelSpace D] {P : Measure Ω} [IsProbabilityMeasure P]

/-- An observation known by `R` is constant in the fibers of `R`. -/
theorem const_of_known {R : Ω → T} (hR : Measurable R) {q : Ω → D} (hq : Measurable q)
    (hk : ∀ S : Set D, MeasurableSet S → Known P (observed R) (q ⁻¹' S)) :
    ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P (observed R) ω₀, q ω = q ω₀ := by
  have h1 : Measurable[readSigma P R] q := fun S hS => mem_readSigma.2 ⟨hq hS, hk S hS⟩
  have he := measurableEmbedding_embeddingReal D
  have h2 : Measurable[readSigma P R] fun ω => embeddingReal D (q ω) := he.measurable.comp h1
  obtain ⟨g, -, hge⟩ := exists_factor hR h2.stronglyMeasurable.aestronglyMeasurable
  filter_upwards [InteractingSLE.Exist.Staged.ae_ae_eq_of_comap (P := P) hR,
    CondKernelAe.ae_ae_condExpKernel (m := observed R) hge, hge] with ω₀ a1 a2 a3
  filter_upwards [a1, a2] with ω e1 e2
  refine he.injective ?_
  rw [e2, a3, e1]

end Const

variable {P : Measure HField} [IsProbabilityMeasure P] {k : ℝ} {b : Steps} {u : BoundaryPlan}
  {c : HField → Outward} {n : ℕ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {d : HField → C}
  {Φ : C → Skel} {γ : WordLog → C}

/-- The safe event of a family of directions. -/
def safeSet {j : ℕ} (v : Fin j → HTest) (c : HField → Outward) : Set HField :=
  {ω | ∀ i, tsupport (v i : ℂ → ℝ) ⊆ offC (c ω).state.past}

theorem measurable_safeQ {j : ℕ} (v : Fin j → HTest) :
    MeasurableSet {q : Curve | ∀ i, tsupport (v i : ℂ → ℝ) ⊆ offC q} := by
  have h1 : {q : Curve | ∀ i, tsupport (v i : ℂ → ℝ) ⊆ offC q} =
      ⋂ i, {q : Curve | Disjoint q.trace (pt '' tsupport (v i : ℂ → ℝ))} := by
    ext q
    simp only [mem_iInter]
    refine forall_congr' fun i => ⟨fun h => ?_, fun h z hz => ⟨(v i).tsupport_subset hz, fun h' => ?_⟩⟩
    · refine disjoint_left.2 ?_
      rintro _ h1 ⟨z, hz, rfl⟩
      exact (h hz).2 h1
    · exact disjoint_left.1 h h' ⟨z, hz, rfl⟩
  rw [h1]
  exact MeasurableSet.iInter fun i => N4_1.measurableSet_disjoint_trace
    ((v i).hasCompactSupport.isCompact.image N4_1.continuous_pt)

theorem Inv.safe_known (h : Inv P k b u c n d Φ γ) {j : ℕ} (v : Fin j → HTest) :
    NullMeasurableSet (safeSet v c) P ∧ Known P (observed d) (safeSet v c) := by
  have h1 : NullMeasurableSet (safeSet v c) P := h.mo.past.nullMeasurableSet_preimage (measurable_safeQ v)
  refine ⟨h1, known_of_const h1 ?_⟩
  filter_upwards [h.fibers, h.same] with ω₀ a1 a2
  filter_upwards [a1.2.1] with ω e1
  have e2 : (c ω).state.past = (c ω₀).state.past := e1.q.trans a2.q.symm
  show (∀ i, _ ⊆ offC (c ω).state.past) ↔ ∀ i, _ ⊆ offC (c ω₀).state.past
  rw [e2]

/-- **On the safe event the record is a function of the remainder.** -/
theorem Inv.remainder {m : ℂ → ℝ} (hP : gffLaw hWin m = P) (hm : LocallyIntegrableOn m (points hWin))
    (hmh : InteractingSLE.IsHarmonicDistOn (regular hWin m) IGBlueprint.H)
    (h : Inv P k b u c n d Φ γ) (hZ : AEMeasurable (Outward.info ∘ c) P) {j : ℕ} (v : Fin j → HTest)
    (hv : OrthonormalTests v) :
    Recovers P (IGBlueprint.remainder v m)
      (fun ω => if ω ∈ safeSet v c then some ((Outward.info ∘ c) ω) else none) := by
  have hR : Measurable (IGBlueprint.remainder v m) := N4_1.measurable_remainder v m
  refine ⟨hR.aemeasurable, ?_⟩
  obtain ⟨M, hG, -, hMh⟩ := h.green hP hm hmh
  have hcis : ∀ φ : HTest, (fun ω : HField => Complex.exp (Complex.I * (id ω φ : ℂ))) =
      fun ω : HField => cis (id ω φ) := fun φ => funext fun ω => (cis_eq _).symm
  have h1 : ProjectionTest P (observed d) id m (fun ω => offC (c ω).state.past) :=
    N2_2Integrand.projectionTest_of h.md.comap_le measurable_id hmh
      (hMh.mono fun ω e => ⟨offC_open _, offC_sub _, e⟩) fun φ => by
        rw [hcis]
        exact hG.2.2 φ
  have h0 : ProjectionTest P ⊥ id m (fun _ => IGBlueprint.H) :=
    N2_2Integrand.projectionTest_of (M := fun _ => regular hWin m) bot_le measurable_id hmh
      (Eventually.of_forall fun ω => ⟨QuantumZipper.isOpen_H, subset_rfl, hmh⟩) fun φ => by
        rw [hcis, condExp_bot]
        refine Eventually.of_forall fun ω => ?_
        have h2 := char_gff hm φ 1
        simp only [one_mul, one_pow, hP] at h2
        rw [N25_2.regular_apply hm]
        exact h2
  obtain ⟨-, E, hE, hEe⟩ := h.safe_known v
  have hEm : MeasurableSet E := h.md.comap_le _ hE
  have key : ∀ F : Set HField, MeasurableSet[observed d] F → F ⊆ E →
      Known P (observed (IGBlueprint.remainder v m)) F := fun F hF hFE =>
    known_remainder hmh hv h.md h0 h1 hF (hEe.mono fun ω e hω => e.2 (hFE hω))
  have hC : Nonempty C := ⟨d 0⟩
  let q : HField → ℕ × C := fun ω => if ω ∈ E then (1, d ω) else (0, d 0)
  have hq : Measurable q := Measurable.ite hEm (measurable_const.prodMk h.md) measurable_const
  have hqk : ∀ S : Set (ℕ × C), MeasurableSet S → Known P (observed (IGBlueprint.remainder v m)) (q ⁻¹' S) := by
    intro S hS
    have hS1 : MeasurableSet {x : C | ((1 : ℕ), x) ∈ S} := (measurable_const.prodMk measurable_id) hS
    have hF1 : MeasurableSet[observed d] (E ∩ d ⁻¹' {x : C | ((1 : ℕ), x) ∈ S}) :=
      MeasurableSet.inter hE ⟨_, hS1, rfl⟩
    obtain ⟨B1, hB1, e1⟩ := key _ hF1 inter_subset_left
    obtain ⟨B0, hB0, e0⟩ := key E hE subset_rfl
    refine ⟨B1 ∪ (B0ᶜ ∩ {_ω | ((0 : ℕ), d 0) ∈ S}), hB1.union (hB0.compl.inter (MeasurableSet.const _)), ?_⟩
    filter_upwards [e1, e0] with ω a1 a0
    by_cases hω : ω ∈ E
    · have h3 : q ω = (1, d ω) := ite_eq_left hω
      have h4 : ω ∈ B0 := a0.1 hω
      rw [mem_preimage, h3]
      constructor
      · exact fun h5 => Or.inl (a1.1 ⟨hω, h5⟩)
      · rintro (h5 | h5)
        · exact (a1.2 h5).2
        · exact absurd h4 h5.1
    · have h3 : q ω = (0, d 0) := ite_eq_right hω
      have h4 : ω ∉ B0 := fun h5 => hω (a0.2 h5)
      rw [mem_preimage, h3]
      constructor
      · exact fun h5 => Or.inr ⟨h4, h5⟩
      · rintro (h5 | h5)
        · exact absurd (a1.2 h5).1 hω
        · exact h5.2
  have hconst := const_of_known hR hq hqk
  have hW : AEMeasurable (fun ω => if ω ∈ E then some ((Outward.info ∘ c) ω) else none) P := by
    refine ⟨fun ω => if ω ∈ E then some (hZ.mk _ ω) else none,
      Measurable.ite hEm (N21_3.measurable_some_comp hZ.measurable_mk) measurable_const, ?_⟩
    filter_upwards [hZ.ae_eq_mk] with ω e
    rw [e]
  obtain ⟨f, hf, hfe⟩ := factor hR hq hW
    (Ψ := fun p => if p.1 = 1 then some ((Φ p.2).out 0).info else none) (by
      filter_upwards [h.same] with ω a1
      by_cases hω : ω ∈ E
      · have h3 : q ω = (1, d ω) := ite_eq_left hω
        have h4 : (Outward.info ∘ c) ω = ((Φ (d ω)).out 0).info := a1.info
        rw [h3, h4]
        exact ite_eq_left hω
      · have h3 : q ω = (0, d 0) := ite_eq_right hω
        rw [h3]
        exact (ite_eq_right hω).trans (ite_eq_right zero_ne_one).symm) hconst
  refine ⟨f, hf, ?_⟩
  filter_upwards [hfe, hEe] with ω a1 a2
  rw [a1]
  by_cases hω : ω ∈ E
  · exact (ite_eq_left hω).trans (ite_eq_left (a2.2 hω)).symm
  · exact (ite_eq_right hω).trans (ite_eq_right fun h5 => hω (a2.1 h5)).symm

end IGBlueprint.Lib.N42_1Fin
