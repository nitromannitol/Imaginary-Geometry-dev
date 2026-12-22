import IGBlueprint.Lib.N42_1FinCutP
import IGBlueprint.Lib.N42_1FinSampler
import IGBlueprint.Lib.N42_1FinWorks

/-!
# Node 42.1: the outward boundary program

**`n42_1_of`** proves the frozen statement of node 42.1, with no open input. The deterministic part is
`works_of`. The law part is the invariant `Inv` of `N42_1FinLaw`, which holds at every stage (`inv_all`)
and gives the four clauses of the law at a stage (`cutLaw_of`). The final state is the state at the stage
`bound b u`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint

section Congr

variable {P : Measure HField} {k : ℝ} {b : Steps} {u : BoundaryPlan} {c c' : HField → Outward} {n : ℕ}
  {C : Type} [MeasurableSpace C] {d : HField → C} {Φ : C → Skel} {γ : WordLog → C}

/-- The invariant only depends on the stage up to null sets. -/
theorem Inv.congr (h : Inv P k b u c n d Φ γ) (he : c =ᵐ[P] c') : Inv P k b u c' n d Φ γ := by
  refine ⟨h.md, h.mγ, h.int, ?_, h.sst, ?_, ?_, fun φ => ?_, fun φ => ?_, h.mo.congr he⟩
  · filter_upwards [h.same, he] with ω a1 a2
    rwa [← a2]
  · filter_upwards [h.read, he] with ω a1 a2
    rwa [← a2]
  · filter_upwards [h.len, he] with ω a1 a2
    rwa [← a2]
  · filter_upwards [h.gauss φ, he] with ω a1 a2
    rwa [← a2]
  · have h1 : P[fun ω => cis (shift (gfld (c ω)) ((c ω).state.last * chi k) φ) | observed d] =ᵐ[P]
        P[fun ω => cis (shift (gfld (c' ω)) ((c' ω).state.last * chi k) φ) | observed d] :=
      condExp_congr_ae (he.mono fun ω e => by
        show cis (shift (gfld (c ω)) ((c ω).state.last * chi k) φ) = _
        rw [e])
    filter_upwards [h.field φ, he, h1] with ω a1 a2 a3 a4
    rw [← a3]
    rw [← a2] at a4 ⊢
    exact a1 a4

end Congr

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {c : HField → Outward} {n : ℕ}
  {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {d : HField → C} {Φ : C → Skel} {γ : WordLog → C}

/-- **The law at a stage.** -/
theorem cutLaw_of (hk : flowing k) (hb : b.valid) (h : Inv b.law k b u c n d Φ γ)
    (hc : ∀ᵐ ω ∂b.law, ContinuousOn (c ω).state.chart (closure half)) : Outward.cutLaw k b c := by
  have := prob_law hk hb
  have hZ := aem_info h.mo hc
  have hharm : Harmonic IGBlueprint.H b.mean := (N25_6Fin.mean_spec hb).1
  have hm : LocallyIntegrableOn b.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn (fun z hz => (hharm z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have hmh : InteractingSLE.IsHarmonicDistOn (regular hWin b.mean) IGBlueprint.H :=
    ⟨b.mean, hharm, fun φ _ => N25_2.regular_apply hm φ⟩
  obtain ⟨M, -, h1, h2⟩ := Inv.green (P := b.law) rfl hm hmh h
  refine ⟨⟨aemeasurable_id, hZ.mk _, hZ.measurable_mk, hZ.ae_eq_mk.mono fun _ e => e.symm⟩, h.given hZ,
    ⟨M, h1, h2⟩, fun j v hv => ?_⟩
  obtain ⟨r1, f, hf, hfe⟩ := Inv.remainder (P := b.law) rfl hm hmh h hZ v hv
  exact ⟨r1, f, hf, hfe.mono fun ω e => e.trans (if_congr Iff.rfl rfl rfl)⟩

/-- **Node 42.1**, with no open input. -/
theorem n42_1_of (k : ℝ) (b : Steps) (u : BoundaryPlan)
    (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) :
    Sampler sampleStage ∧ (∀ᵐ h ∂b.law, Outward.works k b u h) ∧
    Outward.cutLaw k b (Outward.result k b u) ∧
    ∀ n, Outward.cutLaw k b (fun h => Outward.atStage k b u h n) := by
  have hp := ae_path hk hb hu ha
  refine ⟨sampler, hp.mono fun h e => works_of hk hb hu e, ?_, fun n => ?_⟩
  · obtain ⟨C, m1, m2, d, Φ, γ, h⟩ := inv_all hk hb hu ha (bound b u)
    have he : (fun h => Outward.atStage k b u h (bound b u)) =ᵐ[b.law] Outward.result k b u :=
      hp.mono fun h e => (result_eq hk hu.2.2 e).symm
    refine cutLaw_of hk hb (h.congr he) ?_
    filter_upwards [hp, he] with ω a1 a2
    rw [← a2]
    exact cont_chart a1 _
  · obtain ⟨C, m1, m2, d, Φ, γ, h⟩ := inv_all hk hb hu ha n
    exact cutLaw_of hk hb h (hp.mono fun ω a1 => cont_chart a1 n)

end IGBlueprint.Lib.N42_1Fin
