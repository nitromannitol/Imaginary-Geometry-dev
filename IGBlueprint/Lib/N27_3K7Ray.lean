import IGBlueprint.Lib.N27_3K7Own
import IGBlueprint.Lib.N27_3K7Stop
import IGBlueprint.Lib.N27_3K7Null
import IGBlueprint.Lib.N27_3K1One

/-!
# Node 27.3, piece K7: one ray of the family at a cut time

`ray_cut`: the cut time of `Cuts` is an exit stop; almost surely every fresh point is a new tip, and the code of the
ray after the cut is one measurable function of the record and of the field in the reading region.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K7

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N22_1Fin (Good Adm)
open IGBlueprint.Lib.N27_3K1 (sample_law laws_around)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {U : Window} {m : ℂ → ℝ} {z : ℂ} {θ : ℝ}
  {h : Ω → Fld U} {γ : Ω → Ray}

/-- The cut time as a function of the ray. -/
def cT (U : Window) (z : ℂ) (n : ℕ) (b : ℚ × ℚ × ℚ) (q : ℚ) : PlaneRay → ℝ := cutT (lev U z n) z b q

theorem ray_cut (hk : flowing k) (hU : properData U m) (hs : RaySample (.proper U m) (.flow k 0 0) P z θ h γ)
    (n : ℕ) {b : ℚ × ℚ × ℚ} (hb : ∀ w, w + z ∈ rb b → w ∈ points (lev U z n)) (q : ℚ) :
    exitStop (exhauster (around U z) n)
      (P.map fun x => (γ x n, moveField (around U z) z (θ * chi k) (h x))) (cT U z n b q) ∧
    (∀ᵐ x ∂P, Adm (.flow k 0 0) (lev U z n) (γ x n) ∧ cT U z n b q (γ x n) ≤ (γ x n).exitTime (lev U z n) ∧
      ∀ σ ≤ (γ x n).exitTime (lev U z n), (∀ u < σ, (γ x n).η u ≠ (γ x n).η σ) → New (γ x n) σ) ∧
    ∀ D' D : Set ℂ, IsOpen D' → IsOpen D → D ⊆ points (around U z) →
      ∃ Φ : (ℝ × PlaneRay) × (Ix → ℝ) → Cd, Measurable Φ ∧ ∀ᵐ x ∂P,
        Ready (lev U z n) (Seed.flow k 0 0).ρ D' D (γ x n) (cT U z n b q (γ x n)) →
        cod (γ x n).η (cT U z n b q (γ x n)) D' = Φ (rcdAt (cT U z n b q) (γ x n),
          readF (around U z) D ((γ x n).trace (cT U z n b q (γ x n))) (moveField (around U z) z (θ * chi k) (h x))) ∧
        Reads k (lev U z n) (around U z) (γ x n) (cT U z n b q (γ x n)) D' D
          (fun s => Φ (rcdAt (cT U z n b q) (γ x n), s)) := by
  have hD : N27_3K1.Dom U m := ⟨hU.1, hU.2.1, hU.2.2.2.1, hU.2.2.2.2⟩
  have hE := laws_around hk hD hs.1 (θ * chi k)
  have hlaw := sample_law hU.2.2.2.1 hs
  set V := around U z with hVd
  set W := exhauster V n
  set Ψ : Ω → ExitPair V := fun x => (γ x n, moveField V z (θ * chi k) (h x)) with hΨ
  set m' : ℂ → ℝ := fun w => m (w + z) + θ * chi k with hm'
  have h1 : HasLawOn P Ψ (exitJoint (.flow k 0 0) m' W V) := by
    have h2 := hE.max.2.2 n
    have h3 := hlaw.2
    change P.map (fun x => (γ x, moveField V z (θ * chi k) (h x))) = maximal _ V m' at h3
    have h4 : AEMeasurable (fun x => (γ x, moveField V z (θ * chi k) (h x))) P := hlaw.1
    rw [← h3] at h2
    refine ⟨h2.1.comp_aemeasurable h4, ?_⟩
    rw [← h2.2, AEMeasurable.map_map_of_aemeasurable h2.1 h4]
    rfl
  have hW : exitWindow W V := (hE.ex.1 n).1
  have pres : ExitPrescription (.flow k 0 0) m' W (exitJoint (.flow k 0 0) m' W V) := hE.pres W hW
  have hpr : IsProbabilityMeasure (exitJoint (.flow k 0 0) m' W V) := pres.1.1
  have hadm := N22_1Fin.ae_adm pres
  have hstop : exitStop W (exitJoint (.flow k 0 0) m' W V) (cT U z n b q) := cut_stop (U := V) hadm hb q
  have key : ∀ {p : ExitPair V → Prop}, (∀ᵐ y ∂exitJoint (.flow k 0 0) m' W V, p y) → ∀ᵐ x ∂P, p (Ψ x) := fun h2 => by
    rw [← h1.2] at h2; exact ae_of_ae_map h1.1 h2
  refine ⟨by rw [h1.2]; exact hstop, ?_, fun D' D hD' hDo hDU => ?_⟩
  · filter_upwards [key hadm, key hstop.2, key (ae_new_all hk hE.data hW)] with x a b c
    exact ⟨a, b, c⟩
  · obtain ⟨Φ, hΦ, h2⟩ := reader_stop hk hE.data hW (subset_closure.trans hW.2.2.2) hstop hD' hDo hDU
    exact ⟨Φ, hΦ, key h2⟩

end IGBlueprint.Lib.N27_3K7
