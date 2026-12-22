import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Algebra
import IGBlueprint.Lib.N9_3_AppendPiece
import IGBlueprint.Lib.N9_3_LaunchPiece
import IGBlueprint.Lib.N9_3_StraightPiece

set_option autoImplicit false

/-! 9.3/40. The first arc is a concatenation of boundedly many cells. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base

theorem ArcCells {p : Pass} (hk : ordinary p.k) (hp : p.good)
    (hf : ∀ n : ℕ, N7_3Geometry.CursorGeom p.k p.side p.data p.field (p.cursor n) ∧
      ((p.cursor n).done = false → N7_3Base.sepSiteCount p.side (p.cursor n).w + n ≤ p.data.steps.length) ∧
      ((p.cursor n).done = false → (p.cursor n).w.ready →
        let a := sampleStage (p.k,(p.cursor n).w,(p.cursor n).h)
        a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
        Disjoint a.path.trace p.side.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole))) :
    ∃ (m : ℕ) (τ : Fin (m + 1) → ℝ), m ≤ p.data.steps.length+1 ∧
      StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last m) = 1 ∧
      ∀ i : Fin m, ((∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), ¬ ∀ᶠ r in 𝓝 t, p.arc.run r ∈ p.side.physicalRay) ∨
       (∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), p.arc.run t ∈ p.side.physicalRay ∧
         ∃ v ≤ 0, ∀ t' ∈ Ioo (τ i.castSucc) (τ i.succ), p.data.val |(value (p.arc.run t')).re| = v)) := by
  have hdone : (p.cursor (p.data.steps.length + 1)).done = true := by
    by_contra h
    have h' := (hf (p.data.steps.length + 1)).2.1 (by simpa using h)
    omega
  have hlen : p.length ≤ p.data.steps.length + 1 := Nat.sInf_le hdone
  have key : ∀ j : ℕ, (p.cursor j).past ≠ Curve.const (pt 0) →
      ∃ (m : ℕ) (τ : Fin (m + 1) → ℝ), m ≤ j ∧
        StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last m) = 1 ∧
        ∀ i : Fin m, ((∀ t ∈ Ioo (τ i.castSucc) (τ i.succ),
            ¬ ∀ᶠ r in 𝓝 t, (p.cursor j).past.run r ∈ p.side.physicalRay) ∨
          (∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), (p.cursor j).past.run t ∈ p.side.physicalRay ∧
            ∃ v ≤ 0, ∀ t' ∈ Ioo (τ i.castSucc) (τ i.succ),
              p.data.val |(value ((p.cursor j).past.run t')).re| = v)) := by
    intro j
    induction j with
    | zero => intro h; exact absurd rfl h
    | succ j ih =>
      have hsucc : p.cursor (j+1) = (p.cursor j).step p.k p.side :=
        Function.iterate_succ_apply' (fun c : Cursor => c.step p.k p.side) j _
      rw [hsucc]
      unfold Cursor.step
      split_ifs with hd hw
      · intro h
        obtain ⟨m, τ, hm, hrest⟩ := ih h
        exact ⟨m, τ, hm.trans (Nat.le_succ j), hrest⟩
      · intro _
        have hd' : (p.cursor j).done = false := by simpa using hd
        have hg := (hf j).1
        obtain ⟨B, hpast, hBs, hfin, htr, hB⟩ :=
          LaunchPiece hk hg hd' hw ((hf j).2.2 hd' hw)
        rw [hpast]
        exact AppendPiece hg.piece.simple hBs hfin htr ih hB
      · intro _
        have hd' : (p.cursor j).done = false := by simpa using hd
        have hg := (hf j).1
        obtain ⟨B, hpast, hBs, hfin, htr, hB⟩ := StraightPiece hk hg hd' hw
        rw [hpast]
        exact AppendPiece hg.piece.simple hBs hfin htr ih hB
  have harc : p.arc ≠ Curve.const (pt 0) := by
    intro h
    have h2 := hp.2.1
    rw [h] at h2
    have h0 : (Curve.const (pt 0)).start = pt 0 :=
      N4_3Rep.start_ofFun (f := fun _ => pt 0) continuousOn_const
    have h1 : (Curve.const (pt 0)).finish = pt 0 := by
      unfold Curve.const
      rw [N1_2.ofFun_eq_ofRaw (q := ContinuousMap.const unitInterval (pt 0)) (fun _ => rfl),
        N4_3Rep.finish_ofRaw]
      rfl
    exact absurd (h1.symm.trans h2.2.1) (OnePoint.coe_ne_infty _)
  obtain ⟨m, τ, hm, hrest⟩ := key p.length harc
  exact ⟨m, τ, hm.trans hlen, hrest⟩

end IGBlueprint.Lib.N9_3
