import IGBlueprint.Lib.N27_4_HeldFiber
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4PosCutActual
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N4_5ZT
import IGBlueprint.Lib.N5_3MarkedPasted
import IGBlueprint.Lib.N5_3PassivePolarity

/-! The two reference curves are pasted along each other (Node 27.4, card 151). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem pasted_paths {k d : ℝ} (hk : flowing k) (hd : 0 < d) :
    let P := (refWordL k d).field k
    let a := fun h => N62_4.uniformStageGraph ((k, refWordL k d), h)
    let b := fun h => N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
    ∀ᵐ h ∂P, Pasted (a h).path (b h).path .right ∧ Pasted (b h).path (a h).path .left := by
  intro P a b
  obtain ⟨hP, -, -, hL, hR⟩ := refPair_couplings hk hd
  haveI : IsProbabilityMeasure P := hP
  have hord : ordinary k := ⟨hk.1, hk.2.le⟩
  have legL := refWordL_legal hk hd
  have legR := refWordR_legal hk hd
  have hlaw : ∀ (w : Word) (F : HField → HField) (c : HField → Curve), w.legal →
      PathOf k w P F c → P.map c = chordal k w := by
    intro w F c hw hc
    rw [← N4_5ZT.paired_fst hk.1 hw.1, ← hc.2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hc.1]
    rfl
  have main : ∀ (A B : HField → Curve) (F : HField → HField) (s : Side) (v w : Word), v.legal →
      P.map A = chordal k v →
      Conditional P A (fun h => (B h, F h)) (ReadsSecond k s w (d / lam k - 2)) →
      ∀ᵐ h ∂P, Pasted (A h) (B h) s := by
    rintro A B F s v w hv hA ⟨K, hG, hS⟩
    obtain ⟨κ, hκ, hK, hcomp⟩ := N1_1.map_pair_eq_compProd hG
    haveI := hκ
    let D : Set (Curve × (Curve × HField)) := (fun p => (p.1, p.2.1)) ⁻¹'
      {z : Curve × Curve | (z.1.Simple ∧ halfChord z.1) ∧ N5_3.SideThin s z.1 ∧ Pasted z.1 z.2 s}
    have hD : MeasurableSet D := (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      (N5_3.measurable_ordinary_pasted s)
    have hthin : ∀ᵐ c ∂P.map A, (c.Simple ∧ halfChord c) ∧ N5_3.SideThin s c := by
      rw [hA]
      exact N5_3.ae_ordinary_holder hord hv s
    have h0 : ((P.map A) ⊗ₘ κ) Dᶜ = 0 := by
      rw [Measure.compProd_apply hD.compl,
        lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hD.compl)]
      filter_upwards [hthin, hK, hS] with c h1 h2 h3
      have h4 : ∀ᵐ y ∂(κ c).map Prod.fst, Pasted c y s := by
        rw [h2]
        exact h3.1.2.1
      have h5 : ∀ᵐ q ∂κ c, (c, q) ∈ D :=
        (ae_of_ae_map measurable_fst.aemeasurable h4).mono fun q hq => ⟨h1.1, h1.2, hq⟩
      exact ae_iff.1 h5
    have h6 : ∀ᵐ q ∂P.map (fun h => (A h, (B h, F h))), q ∈ D := by
      rw [hcomp]
      exact ae_iff.2 h0
    exact (ae_of_ae_map (hG.1.prodMk hG.2.1) h6).mono fun h hh => hh.2.2
  have h1 := main (graphPath k (refWordL k d))
    (fun h => graphPath k (refWordR k d) (shift h (-d))) (fun h => shift h (-d)) .right
    (refWordL k d) (refWordR k d) legL (hlaw _ _ _ legL hL) (held_conditional hk hd .right)
  have h2 := main (fun h => graphPath k (refWordR k d) (shift h (-d)))
    (graphPath k (refWordL k d)) (fun h => h) .left
    (refWordR k d) (refWordL k d) legR (hlaw _ _ _ legR hR) (held_conditional hk hd .left)
  obtain ⟨e1, e2, -⟩ := refPair_ae_facts hk hd
  filter_upwards [h1, h2, e1, e2] with h q1 q2 q3 q4
  have q3' : (a h).path = graphPath k (refWordL k d) h := q3
  have q4' : (b h).path = graphPath k (refWordR k d) (shift h (-d)) := q4
  rw [q3', q4']
  exact ⟨q1, q2⟩

end IGBlueprint.Lib.N27_4
