import IGBlueprint.Lib.N63_5FinRdm
import IGBlueprint.Lib.N61_3FinShp
import IGBlueprint.Lib.N57_2FinMst
import IGBlueprint.Lib.N56_9FinDefs

/-!
# Node 63.5: the banks at a random target

`shape_prod`: let the target have a finite law on the half-plane and let the field of the word be independent of it. If for each fixed target the banks exist almost surely, then
they exist almost surely at the random target, and they are one measurable function of the target and of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Rgd)

variable {K : ℝ} {w : Word}

theorem null_pre {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {f : A → B} (hf : AEMeasurable f μ) {S : Set B}
    (hS : NullMeasurableSet S (μ.map f)) : NullMeasurableSet (f ⁻¹' S) μ := by
  obtain ⟨T, hT, e⟩ := hS
  refine (hf.nullMeasurableSet_preimage hT).congr ?_
  exact (ae_of_ae_map hf e).mono fun x hx => hx.symm

/-- The lift of a complete path, and the pairs of banks. -/
theorem shape_iff {v : ℂ} {g : HField} (hv : v ∈ H) (h : Rgd v (RTw K w (v, g))) :
    N56_9Fin.fullLift K w v g = N57_2Fin.liftC (RTw K w (v, g)) ∧
      ((∃ Z, N56_9Fin.properShape K w v g Z) ↔ (N56_9Fin.fullLift K w v g).rep ∈ Bkd) := by
  rw [RTw_eq hv] at h ⊢
  have hX : N56_9Fin.fullLift K w v g = N57_2Fin.liftC (N33_1Rep.radialTarget K w v g) := N57_2Fin.trace_eq h.whole h.gen v h.start
  obtain ⟨l1, l2, l3, -, -⟩ := N57_2Fin.lift_ok h.whole h.gen v h.start
  refine ⟨hX, ?_⟩
  have tr : ∀ {a b : ℂ} {Z : BankPair} {X : Curve}, Z.occupiedAt a X → Z.occupiedAt b X := fun {a b Z X} h =>
    N61_3Fin.occ_turn (δ := 2 * b.arg - 2 * a.arg) (by rw [← N36_2Fin.Rad.cis_add]; congr 1; ring) h
  constructor
  · rintro ⟨Z, -, h2, -, -, h5⟩
    exact ⟨Z, rel_of (tr h5) h2⟩
  · rintro ⟨Z, hZ⟩
    refine ⟨Z, ?_, ?_, ?_, fun Y hY => ?_, tr (occ_of hZ)⟩
    · show (N56_9Fin.fullLift K w v g).liftsFrom _ _
      rw [hX]; exact l1
    · show (N56_9Fin.fullLift K w v g).finish = _
      rw [hX]; exact l2
    · show (N56_9Fin.fullLift K w v g).times _ = _
      rw [hX]; exact l3
    · show N56_9Fin.fullLift K w v g = Y
      rw [hX]; exact (N57_2Fin.lift_unique h.whole h.gen v h.start hY).symm

/-- **The banks at a random target.** -/
theorem shape_prod (h35 : N51_1Fin.Open35_3) (hK : narrow K) (hw : w.branching K) (hZ : ∀ u ∈ H, ∀ᵐ g ∂w.field K, ∃ Z, N56_9Fin.properShape K w u g Z)
    {ν : Measure ℂ} [IsFiniteMeasure ν] (hν : ∀ᵐ v ∂ν, v ∈ H) :
    AEMeasurable (fun p : ℂ × HField => N56_9Fin.geometricBanks K w p.1 p.2) (ν.prod (w.field K)) ∧
      ∀ᵐ p ∂ν.prod (w.field K), p.1 ∈ H ∧ N56_9Fin.properShape K w p.1 p.2 (N56_9Fin.geometricBanks K w p.1 p.2) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hg := rgd_prod h35 hK hw hν
  have hX : AEMeasurable (fun p : ℂ × HField => N56_9Fin.fullLift K w p.1 p.2) (ν.prod (w.field K)) := by
    have h1 := N57_2Fin.lift_meas (P := ν.prod (w.field K)) (R := RTw K w) (meas_RTw hK0 w) (hg.mono fun p h => ⟨h.2.whole, h.2.gen⟩)
    exact h1.congr (hg.mono fun p h => (shape_iff h.1 h.2).1.symm)
  have hXr : AEMeasurable (fun p : ℂ × HField => (N56_9Fin.fullLift K w p.1 p.2).rep) (ν.prod (w.field K)) :=
    CurveRepMeasurable.measurable_rep.comp_aemeasurable hX
  have hN : NullMeasurableSet {p : ℂ × HField | (N56_9Fin.fullLift K w p.1 p.2).rep ∈ Bkd} (ν.prod (w.field K)) := null_pre hXr (bkd_null _)
  have h2 : ∀ᵐ p ∂ν.prod (w.field K), (N56_9Fin.fullLift K w p.1 p.2).rep ∈ Bkd := by
    refine ae_prod_null (p := fun p : ℂ × HField => (N56_9Fin.fullLift K w p.1 p.2).rep ∈ Bkd) hN ?_
    filter_upwards [hν, Measure.ae_ae_of_ae_prod hg] with v hv hv'
    filter_upwards [hZ v hv, hv'] with g h3 h4
    exact (shape_iff h4.1 h4.2).2.1 h3
  have h3 : ∀ᵐ p ∂ν.prod (w.field K), p.1 ∈ H ∧ N56_9Fin.properShape K w p.1 p.2 (N56_9Fin.geometricBanks K w p.1 p.2) := by
    filter_upwards [hg, h2] with p a b
    exact ⟨a.1, Classical.epsilon_spec (p := N56_9Fin.properShape K w p.1 p.2) ((shape_iff a.1 a.2).2.2 b)⟩
  refine ⟨?_, h3⟩
  obtain ⟨Φ, hΦ, hΦ'⟩ := N50_2Fin.exists_banks
  exact (hΦ.comp_aemeasurable hXr).congr (h3.mono fun p h => hΦ' _ _ (N50_2Fin.pairs_of h.2.2.2.2.2.1))

end IGBlueprint.Lib.N63_5Fin
